import Claims.Host

/-! The records of detached jobs: `<state>/jobs/<job>/` holds `claim` (the claim it runs under), `cores` and `mem` (that
claim's cores and memory, KiB), `cmd` (the command), `log` (its output), `pid` (its supervisor's `pid start`), `peak` and
`cpu` (its peak memory, KiB, and its CPU use, `Wrap.Cpu.parse`, once it has ended where it ran in a systemd scope), `rc`
(its exit code, once it has ended), `drained` (once its machine's drain stopped it) and `lost` (once it was found lost). A
job's id is its claim's id and a number: `<claim>.<n>`. -/

namespace Claims.Jobs

/-- How long (s) a record of a job that has ended is kept: a week. -/
def KEEP : Int := 7 * 86400

def dir (state id : String) : String := s!"{state}/jobs/{id}"

/-- A new job's record under `claim` of `cores` and `memKib` for the command `cmd`: the first free `<claim>.<n>`, its
directory made (creating it is what takes the name), with its claim, the claim's cores and memory, its command and an empty
log. Its id. -/
def create (state claim : String) (cores memKib : Int) (cmd : List String) : IO String := do
  IO.FS.createDirAll (state ++ "/jobs")
  let mut n := 1
  repeat
    let d := dir state s!"{claim}.{n}"
    try
      IO.FS.createDir d
      break
    catch _ =>
      if ← System.FilePath.pathExists d then n := n + 1 else throw (IO.userError s!"cannot create {d}")
  let id := s!"{claim}.{n}"
  let d := dir state id
  IO.FS.writeFile (d ++ "/claim") (claim ++ "\n")
  IO.FS.writeFile (d ++ "/cores") s!"{cores}\n"
  IO.FS.writeFile (d ++ "/mem") s!"{memKib}\n"
  IO.FS.writeFile (d ++ "/cmd") (" ".intercalate cmd ++ "\n")
  IO.FS.writeFile (d ++ "/log") ""
  return id

/-- Removes job `id`'s record. -/
def remove (state id : String) : IO Unit := do
  try IO.FS.removeDirAll (dir state id) catch _ => pure ()

/-- An integer file's number, none when it is missing or not one. -/
def readInt (p : String) : IO (Option Int) := do
  try return parseInt (← IO.FS.readFile p) catch _ => return none

/-- Job `id`'s claimed memory and its peak memory (KiB), each none when it is not written down. -/
def memory (state id : String) : IO (Option Int × Option Int) := do
  return (← readInt (dir state id ++ "/mem"), ← readInt (dir state id ++ "/peak"))

/-- A CPU use file's `Wrap.Cpu`, none when it is missing or does not read. -/
def readCpu (p : String) : IO (Option Wrap.Cpu) := do
  try return Wrap.Cpu.parse (← IO.FS.readFile p) catch _ => return none

/-- Job `id`'s claimed cores and its CPU use, each none when it is not written down. -/
def cpu (state id : String) : IO (Option Int × Option Wrap.Cpu) := do
  return (← readInt (dir state id ++ "/cores"), ← readCpu (dir state id ++ "/cpu"))

/-- Writes `text` to `p` whole: a temporary file renamed over it. -/
def writeWhole (p text : String) : IO Unit := do
  IO.FS.writeFile (p ++ ".tmp") text
  IO.FS.rename (p ++ ".tmp") p

/-- Writes job `id`'s supervisor down: its pid and start time. -/
def supervised (state id : String) (pid : Nat) (start : String) : IO Unit :=
  writeWhole (dir state id ++ "/pid") s!"{pid} {start}\n"

/-- A line at the end of job `id`'s log. -/
def note (state id line : String) : IO Unit := do
  let f ← IO.FS.Handle.mk (dir state id ++ "/log") .append
  f.putStrLn line

/-- Writes job `id`'s end: its exit code `rc`, and with `drained` that its machine's drain stopped it (written first, so
the code is never read without it). -/
def finish (state id : String) (rc : Nat) (drained : Bool) : IO Unit := do
  if drained then IO.FS.writeFile (dir state id ++ "/drained") ""
  writeWhole (dir state id ++ "/rc") s!"{rc}\n"

/-- Where a job stands. `drained`: its machine's drain stopped it, which `wait` says as exit code 75 whatever its own code was.
`lost`: its supervisor and its process group run no more, and it left no exit code. -/
inductive State
  | none
  | running
  | exited (rc : Int)
  | drained
  | lost
  deriving BEq, Repr

/-- The processes as a job's record asks about them. -/
abbrev Procs := Claims.Procs IO

/-- Where job `id` stands. A record whose supervisor is not yet written down is running. A supervisor that is gone leaves
the job running while its process group (the supervisor's pid, as it leads its own session) has a process; a job found lost
stays lost. -/
def state (ps : Procs) (st id : String) : IO State := do
  let d := dir st id
  unless ← System.FilePath.pathExists d do return .none
  let drained ← System.FilePath.pathExists (d ++ "/drained")
  let done (rc : Int) : State := if drained then .drained else .exited rc
  if let some rc ← readInt (d ++ "/rc") then return done rc
  if ← System.FilePath.pathExists (d ++ "/lost") then return .lost
  let sup ← try some <$> IO.FS.readFile (d ++ "/pid") catch _ => pure none
  let some sup := sup | return .running
  let (pid, alive) ← match words sup with
    | [p, s] => match p.toNat? with
      | some n => do
        match ← ps.table [n] with
        | some live => pure (some n, live.contains (n, s))
        | none => pure (some n, true)
      | none => pure (none, false)
    | _ => pure (none, false)
  if alive then return .running
  if let some rc ← readInt (d ++ "/rc") then return done rc
  if let some n := pid then
    if ← ps.group n then return .running
  if drained then return .drained
  try IO.FS.writeFile (d ++ "/lost") "" catch _ => pure ()
  return .lost

/-- Removes the records of jobs that ended more than `KEEP` seconds before `now`: by their exit code's time, or for a lost
job its log's. -/
def prune (ps : Procs) (st : String) (now : Int) : IO Unit := do
  let root : System.FilePath := st ++ "/jobs"
  unless ← root.pathExists do return
  let old (p : String) : IO Bool := do
    try return (← System.FilePath.metadata p).modified.sec < now - KEEP catch _ => return false
  for e in ← root.readDir do
    let d := e.path.toString
    let gone ← match ← state ps st e.fileName with
      | .exited _ => old (d ++ "/rc")
      | .drained => old (d ++ "/drained")
      | .lost => old (d ++ "/log")
      | _ => pure false
    if gone then try IO.FS.removeDirAll d catch _ => pure ()

/-- Marks every job of the claims `ids` that has no exit code as drained. -/
def markDrained (st : String) (ids : List String) : IO Unit := do
  let root : System.FilePath := st ++ "/jobs"
  unless ← root.pathExists do return
  for e in ← root.readDir do
    let d := e.path.toString
    let claim ← try pure (strip (← IO.FS.readFile (d ++ "/claim"))) catch _ => pure ""
    if ids.contains claim && !(← System.FilePath.pathExists (d ++ "/rc")) then
      try IO.FS.writeFile (d ++ "/drained") "" catch _ => pure ()

/-- Writes job `id`'s log from byte `start` with `emit`; with `follow`, goes on as it grows until the job has ended
(`ended`), `pause` between looks. -/
def copyLog (st id : String) (start : Nat) (follow : Bool) (ended : IO Bool) (pause : IO Unit)
    (emit : ByteArray → IO Unit) : IO Unit := do
  let h ← IO.FS.Handle.mk (dir st id ++ "/log") .read
  let mut skip := start
  while skip > 0 do
    let b ← h.read (min skip 65536).toUSize
    if b.isEmpty then break
    skip := skip - b.size
  repeat
    let b ← h.read 65536
    if !b.isEmpty then
      emit b
      continue
    if !follow then break
    if ← ended then
      repeat
        let b ← h.read 65536
        if b.isEmpty then break
        emit b
      break
    pause

end Claims.Jobs
