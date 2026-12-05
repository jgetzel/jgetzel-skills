import Tests.Cli.All

/-! swarm-tests: the CLI's test suite (run.lua's runner). `swarm-tests [pattern]` runs every test whose spec or name
contains the pattern, one worker process per test, SWARM_TEST_JOBS (8) at a time; a test running past
SWARM_TEST_TIMEOUT (60 s) is killed and reported as HUNG. cli_scale_spec's tests, which time commands, run last and
each alone, so the other workers' load is not in their numbers. `--list` prints the tests; `--one <spec> <test>` is a
worker; `--fake-launch` and `--sql` are the fakes the fixture writes as scripts; `--sqlite` is sqlite_spec's worker. -/

open SwarmLean SwarmLean.Tests.Cli

/-- Every test, as (spec, name, body). -/
def all : List (String × String × (T → IO Unit)) :=
  specs.flatMap fun (s, cs) => cs.map fun (n, f) => (s, n, f)

/-- A worker: runs one test on a fresh fixture. -/
def one (spec name : String) : IO UInt32 := do
  let some (_, _, f) := all.find? fun (s, n, _) => s == spec && n == name
    | IO.eprintln s!"no test {spec} {name}"; return 1
  let t ← T.new
  let err ← try f t; pure none catch e => pure (some (toString e))
  t.cleanup err.isNone
  match err with
  | none => return 0
  | some e => IO.eprintln s!"{e}\n  (fixture kept: {t.d})"; return 1

/-- A number from the environment, else the default. -/
def envNat (k : String) (d : Nat) : IO Nat := return ((← IO.getEnv k).bind String.toNat?).getD d

/-- A worker's env: every caller SWARM_*, HC_* and CLAUDE_CODE_* var unset, SWARM_HERE the tree under test (the launcher's
and `swarm run`'s would point at the installed copy), and the suite's own inputs SWARM_BIN and SWARM_DIR as resolved. -/
def workerEnv : IO (Array (String × Option String)) := do
  let bin ← swarmBin
  let dir ← swarmDir
  let caller := (← Shim.environ).filterMap fun kv =>
    let k := (kv.splitOn "=").headD ""
    if k.startsWith "SWARM_" || k.startsWith "HC_" || k.startsWith "CLAUDE_CODE_" then some (k, none) else none
  return caller ++ #[("SWARM_HERE", some dir), ("SWARM_BIN", some bin), ("SWARM_DIR", some dir)]

/-- The coordinator. -/
def coordinate (pat : Option String) : IO UInt32 := do
  let timeout ← envNat "SWARM_TEST_TIMEOUT" 60
  let jobsMax ← envNat "SWARM_TEST_JOBS" 8
  let jobs := all.filter fun (s, n, _) => match pat with
    | some p => subIn s p || subIn n p | none => true
  let alone (s : String) : Bool := s == "cli_scale_spec"
  let jobs := (jobs.filter (!alone ·.1) ++ jobs.filter (alone ·.1)).toArray
  let tmp := strip (← IO.Process.output { cmd := "mktemp", args := #["-d"] }).stdout
  let self ← selfBin
  let env ← workerEnv
  let mut running : Array (Nat × IO.Process.Child ⟨.null, .null, .null⟩ × Nat) := #[]
  let mut rcs : Array (Option UInt32) := Array.replicate jobs.size none
  let mut next := 0
  let mut done := 0
  while done < jobs.size do
    repeat
      if running.size ≥ jobsMax then break
      let some (s, n, _) := jobs[next]? | break
      if alone s && !running.isEmpty then break
      let args := #["-c", "exec \"$0\" --one \"$1\" \"$2\" >\"$3\" 2>&1", self, s, n, s!"{tmp}/{next}.out"]
      -- its own process group: a kill takes the watchds and fakes it started with it
      let c ← IO.Process.spawn { cmd := "sh", args, env, setsid := true, stdin := .null, stdout := .null, stderr := .null }
      running := running.push (next, c, (← IO.monoMsNow))
      next := next + 1
    let mut still := #[]
    for (i, c, t0) in running do
      match ← c.tryWait with
      | some rc =>
        -- whatever of its group outlived it (its group id is not reused while any member lives)
        try c.kill catch _ => pure ()
        rcs := rcs.set! i (some rc); done := done + 1
      | none =>
        if (← IO.monoMsNow) - t0 > timeout * 1000 then
          try c.kill catch _ => pure ()
          discard c.wait
          rcs := rcs.set! i (some 137); done := done + 1
        else still := still.push (i, c, t0)
    running := still
    IO.sleep 50
  let mut failed := 0
  for h : i in [0:jobs.size] do
    let (s, n, _) := jobs[i]
    let rc := (rcs[i]?.bind id).getD 1
    if rc == 0 then IO.println s!"ok    {s} {n}"
    else
      failed := failed + 1
      let out := (← slurp s!"{tmp}/{i}.out").getD ""
      let out := if rc == 137 then s!"HUNG: killed after {timeout}s with no result\n{out}" else out
      IO.println s!"FAIL  {s} {n}\n{out}"
  discard <| IO.Process.output { cmd := "rm", args := #["-rf", tmp] }
  IO.println s!"{jobs.size} run, {failed} failed"
  return if failed == 0 && jobs.size > 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  -- the swarm an agent running the tests acts on is not the tests' (the store reads "" as unset)
  SwarmLean.Shim.setenv "SWARM" ""
  match args with
  | "--fake-launch" :: d :: argv => T.fakeLaunch d argv
  | "--sqlite" :: role :: rest => SwarmLean.Tests.Spec.Sqlite.worker role rest
  | ["--sql", db, stmt] => discard <| (← SwarmLean.Sqlite.Conn.open db false).exec stmt; return 0
  | ["--one", s, n] => one s n
  | ["--list"] => for (s, n, _) in all do IO.println s!"{s} {n}"
                  return 0
  | [p] => coordinate (some p)
  | [] => coordinate none
  | _ => IO.eprintln "usage: swarm-tests [pattern] | --list"; return 2
