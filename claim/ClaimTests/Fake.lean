import Claims.System
import ClaimTests.Harness

/-! A world for in-process tests: the real ledger store in the test's dir, a clock, readings and a process table the test
sets, and stdout and stderr kept as text. Commands run for real, with the test's `bin` first on PATH. -/

namespace Claims.Tests

/-- An idle 8-core, 16G machine. -/
def IDLE : Sample := { ncpu := 8, busy := 0, total_kb := 16777216, avail_kb := 16777216 }

structure World where
  /-- the ledger's directory -/
  dir : String
  bin : String
  now : IO.Ref Int
  sample : IO.Ref Sample
  /-- how many readings fail before the next one succeeds -/
  fails : IO.Ref Nat
  /-- the running processes: pid and start time -/
  live : IO.Ref (List (Nat × String))
  out : IO.Ref String
  err : IO.Ref String

/-- A world in `t`'s dir (its ledger under `.state/<name>`) at `now`, on `IDLE`, where this process runs. -/
def World.new (t : T) (name := "claim") (now : Int := 1000000) : IO World := do
  let pid := (← IO.Process.getPID).toNat
  return { dir := s!"{t.d}/.state/{name}", bin := t.d ++ "/bin", now := ← IO.mkRef now, sample := ← IO.mkRef IDLE,
           fails := ← IO.mkRef 0, live := ← IO.mkRef [(pid, "self")], out := ← IO.mkRef "", err := ← IO.mkRef "" }

/-- The same world with its own stdout and stderr. -/
def World.fresh (w : World) : IO World := return { w with out := ← IO.mkRef "", err := ← IO.mkRef "" }

def World.host (w : World) : Host IO where
  run argv := do
    let some cmd := argv.head? | return none
    let path := (← IO.getEnv "PATH").getD ""
    try
      let child ← IO.Process.spawn { cmd, args := argv.tail.toArray, env := #[("PATH", some (w.bin ++ ":" ++ path))],
                                     stdin := .null, stdout := .piped, stderr := .null }
      let out ← child.stdout.readToEnd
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
  procs pids := do return some ((← w.live.get).filter fun (p, _) => pids.contains p)
  store := System.fileStore w.dir

end Claims.Tests
