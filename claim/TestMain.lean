import ClaimTests.Cli
import ClaimTests.Config
import ClaimTests.Ledger
import ClaimTests.Spec
import ClaimTests.Store
import ClaimTests.Json
import ClaimTests.Wrap
import ClaimTests.Job
import ClaimTests.Drain
import ClaimTests.Plugin
import ClaimTests.Shapes
import ClaimTests.Skill

/-! claim-tests: `claim-tests [pattern]` runs every test whose spec or name contains the pattern, one after another, each
in a fresh scratch dir; `--list` prints `spec name` per test; `--hold-lock FILE` holds FILE's lock for an hour (the lock
test's other process). A test run ends on HUP, INT or TERM, as 129, 130 or 143: the real host's job leaves the three caught. -/

open Claims Claims.Tests

/-- Every test: the spec (a group), the name and the body. -/
def all : List (String × String × (T → IO Unit)) :=
  [("store_spec", Store.tests), ("cli_spec", Cli.tests), ("claims_spec", Spec.tests), ("config_spec", Config.tests), ("json_spec", Claims.Tests.Json.tests), ("wrap_spec", Claims.Tests.Wrap.tests), ("job_spec", Claims.Tests.Job.tests), ("drain_spec", Claims.Tests.Drain.tests), ("plugin_spec", Claims.Tests.Plugin.tests), ("shapes_spec", Claims.Tests.Shapes.tests), ("skill_spec", Claims.Tests.Skill.tests)].flatMap fun (s, cs) => cs.map fun (n, f) => (s, n, f)

#all_tests_in all

def main (args : List String) : IO UInt32 := do
  if let ["--hold-lock", f] := args then
    let h ← IO.FS.Handle.mk f .append
    h.lock
    IO.println "held"
    (← IO.getStdout).flush
    IO.sleep 3600000
    h.unlock
    return 0
  if args == ["--list"] then
    for (s, n, _) in all do IO.println s!"{s} {n}"
    return 0
  for (s, rc) in [(Std.Async.Signal.sighup, (129 : UInt8)), (.sigint, 130), (.sigterm, 143)] do
    let w ← Std.Async.Signal.Waiter.mk s true
    discard <| IO.mapTask (t := ← w.wait) fun _ => (IO.Process.exit rc : IO Unit)
  let pat := args.head?
  let mut failed := 0
  let mut ran := 0
  for (s, n, f) in all do
    if pat.all fun p => subIn s p || subIn n p then
      ran := ran + 1
      let t ← T.new
      let err ← try f t; pure none catch e => pure (some (toString e))
      t.cleanup err.isNone
      match err with
      | none => IO.println s!"ok    {s} {n}"
      | some e => failed := failed + 1; IO.println s!"FAIL  {s} {n}\n{e}\n  (fixture kept: {t.d})"
  IO.println s!"{ran - failed} of {ran} passed"
  return if failed == 0 then 0 else 1
