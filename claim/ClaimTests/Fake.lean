import Claims.System
import Claims.Store
import ClaimTests.Harness
import ClaimTests.Text

/-! A world for in-process tests: the real ledger store in the test's dir, a clock, readings, a process table and the
machine's offer to a job (no systemd scope, no ionice unless the test says) that the test sets, the jobs' argvs, and stdout
and stderr kept as text. Commands and jobs run for real in the test's dir, with its `bin` first on PATH,
its `.state` as XDG_STATE_HOME and its `.config` as XDG_CONFIG_HOME, where the settings file is; a job's output joins
the world's. -/

namespace Claims.Tests

/-- An idle 8-core, 16G machine. -/
def IDLE : Sample := { ncpu := 8, busy := 0, total_kb := 16777216, avail_kb := 16777216 }

structure World where
  /-- the ledger's directory -/
  dir : String
  /-- the test's dir -/
  home : String
  now : IO.Ref Int
  sample : IO.Ref Sample
  /-- how many readings fail before the next one succeeds -/
  fails : IO.Ref Nat
  /-- the running processes: pid and start time -/
  live : IO.Ref (List (Nat × String))
  caps : IO.Ref Wrap.Caps
  /-- the argv of every job spawned, in order -/
  spawned : IO.Ref (List (List String))
  /-- every signal sent to a process group, in order: the signal and the group -/
  signalled : IO.Ref (List (String × Nat))
  out : IO.Ref String
  err : IO.Ref String
  /-- the built `claim`, next to claim-tests -/
  bin : String

/-- A world in `t`'s dir (its ledger under `.state/<name>`) at `now`, on `IDLE`, where this process runs with its real
start time, so a `claim` the test runs finds this process's claims alive too. -/
def World.new (t : T) (name := "claim") (now : Int := 1000000) : IO World := do
  let pid := (← IO.Process.getPID).toNat
  let start := ((← System.procs [pid]).bind (·.lookup pid)).getD "self"
  return { dir := s!"{t.d}/.state/{name}", home := t.d, now := ← IO.mkRef now, sample := ← IO.mkRef IDLE,
           fails := ← IO.mkRef 0, live := ← IO.mkRef [(pid, start)],
           caps := ← IO.mkRef { systemdRun := false, ionice := false },
           spawned := ← IO.mkRef [], signalled := ← IO.mkRef [], out := ← IO.mkRef "", err := ← IO.mkRef "",
           bin := ← Tests.bin }

/-- The same world with its own stdout and stderr. -/
def World.fresh (w : World) : IO World := return { w with out := ← IO.mkRef "", err := ← IO.mkRef "" }

/-- Variables a job must not get from claim; a world's processes start without them, so the test's own cannot leak in. -/
def jobVars : List String :=
  ["MAKEFLAGS", "CARGO_BUILD_JOBS", "NIX_BUILD_CORES", "NIX_CONFIG"]

def World.env (w : World) : IO (List (String × Option String)) := do
  return (← envIn w.home) ++ jobVars.map (·, none)

/-- The world's processes as the jobs' records see them: the table the test keeps, a group living while a process of its id does. -/
def World.procs (w : World) : Jobs.Procs :=
  ⟨fun pids => do return some ((← w.live.get).filter fun (p, _) => pids.contains p),
   fun g => do return (← w.live.get).any (·.1 == g)⟩

def World.host (w : World) : Host IO where
  run argv := do
    let some cmd := argv.head? | return none
    try
      let child ← IO.Process.spawn { cmd, args := argv.tail.toArray, env := (← w.env).toArray, cwd := some w.home,
                                     stdin := .null, stdout := .piped, stderr := .piped }
      let errT ← IO.asTask child.stderr.readToEnd .dedicated
      let out ← child.stdout.readToEnd
      w.err.modify (· ++ ((← IO.wait errT).toOption.getD ""))
      return some ((← child.wait).toNat, out)
    catch _ => return none
  sleep ms := IO.sleep ms.toUInt32
  err s := w.err.modify (· ++ s ++ "\n")
  out s := w.out.modify (· ++ s ++ "\n")
  now := w.now.get
  sample := do
    let n ← w.fails.get
    if n > 0 then
      w.fails.set (n - 1)
      return .error "the fake reading failed"
    return .ok (← w.sample.get)
  procs := w.procs
  pgids pids := do return some ((← w.live.get).filterMap fun (p, _) => if pids.contains p then some (p, p) else none)
  signalGroup sig g := do w.signalled.modify (· ++ [(sig, g)]); return true
  store := System.fileStore w.dir w.procs
  config := some (w.home ++ "/.config/claim/config.toml")
  caps := w.caps.get
  peak _ := pure none
  cpu _ := pure none
  found cmd := do return (← System.whichIn (← pathIn w.home) cmd).isSome
  plugins := do System.pluginsIn (← pathIn w.home)
  exec := System.execFile
  spawn j := do
    w.spawned.modify (· ++ [j.argv])
    let some cmd := j.argv.head? | return 127
    try
      let child ← IO.Process.spawn { cmd, args := j.argv.tail.toArray, env := (← w.env).toArray,
                                     cwd := some (j.cwd.getD w.home), stdin := .null, stdout := .piped, stderr := .piped }
      let pid := child.pid.toNat
      if let some st := (← System.procs [pid]).bind (·.lookup pid) then w.live.modify (· ++ [(pid, st)])
      j.started pid
      let errT ← IO.asTask child.stderr.readToEnd .dedicated
      let o ← child.stdout.readToEnd
      w.out.modify (· ++ o)
      w.err.modify (· ++ (← IO.ofExcept (← IO.wait errT)))
      let rc ← child.wait
      w.live.modify (·.filter (·.1 != pid))
      return rc
    catch e =>
      w.err.modify (· ++ s!"claim: {e}\n")
      return 127
  ancestors := System.ancestors
  detach argv cwd := do
    let some cmd := argv.head? | return none
    try
      let c ← IO.Process.spawn { cmd, args := argv.tail.toArray, env := (← w.env).toArray, cwd := some cwd, setsid := true,
                                 stdin := .null, stdout := .null, stderr := .null }
      let pid := c.pid.toNat
      if let some st := (← System.procs [pid]).bind (·.lookup pid) then w.live.modify (· ++ [(pid, st)])
      return some pid
    catch _ => return none
  stream argv emit line := do
    let some cmd := argv.head? | return none
    try
      let c ← IO.Process.spawn { cmd, args := argv.tail.toArray, env := (← w.env).toArray, cwd := some w.home,
                                 stdin := .null, stdout := .piped, stderr := .piped }
      let errT ← IO.asTask c.stderr.readToEnd .dedicated
      repeat
        let b ← c.stdout.read 65536
        if b.isEmpty then break
        emit b
      for l in splitlines ((← IO.wait errT).toOption.getD "") do line l
      return some (← c.wait).toNat
    catch _ => return none
  write b := w.out.modify (· ++ (String.fromUTF8? b).getD "")
  self := [w.bin]
  dir := w.dir
  cwd := pure w.home

/-- A ledger op's reply as a test reads it: its exit code, its answer as text (`outText`), and its error. -/
structure Said where
  code : UInt32
  out : String
  err : String

/-- A ledger op here, as another process would make it. -/
def op (w : World) (args : List String) : IO Said := do
  let r ← runArgs w.host args
  return { code := r.code, out := outText r.out, err := r.err }

/-- The `ls` lines of a kind (`c` or `q`). -/
def rows (w : World) (tag : String) : IO (List String) :=
  return (splitlines (← op w ["ls"]).out).filter (·.startsWith (tag ++ " "))

/-- The ledger in the file at `path` in the tests' notation (`ledgerNotation`): "" without a file, its text as it is when it
does not read. -/
def ledgerFile (path : String) : IO String := do
  let some s ← slurp path | return ""
  return match Ledger.parse s with | .ok l => ledgerNotation l | .error _ => s

/-- `ledgerFile` of the path of `parts`. -/
def ledgerAt (parts : List String) : IO String := ledgerFile ("/".intercalate parts)

/-- The world's ledger in the tests' notation, "" before there is one. -/
def ledgerText (w : World) : IO String := ledgerFile (w.dir ++ "/ledger")

end Claims.Tests
