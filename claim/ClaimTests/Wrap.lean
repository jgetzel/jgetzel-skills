import ClaimTests.Harness
import Claims.Wrap

/-! The `wrap_spec` group: placeholders, the wrapper argv, the reading of a job's end, and a live memory kill. -/

namespace Claims.Tests.Wrap
open Claims Claims.Wrap Claims.Tests

def g : Grant := { cores := 4, memKib := 2 * 1048576 + 1023, id := "c-7" }

def sub (w : String) : IO String := pure (subst g w)

def test_each_placeholder (_ : T) : IO Unit := do
  eq (← sub "{cores}") "4"
  eq (← sub "{mem}") "2048"
  eq (← sub "{claim}") "c-7"

def test_several_in_a_word (_ : T) : IO Unit := do
  eq (← sub "-Xmx{mem}m") "-Xmx2048m"
  eq (← sub "-j{cores}:{cores}/{claim}") "-j4:4/c-7"
  eq (← sub "{cores}{mem}{claim}") "42048c-7"
  eq (substArgv g ["a b", "{cores}", "{mem} {claim}"]) ["a b", "4", "2048 c-7"]

def test_doubled_braces_are_literal (_ : T) : IO Unit := do
  eq (← sub "{{cores}}") "{cores}"
  eq (← sub "{{") "{"
  eq (← sub "}}") "}"
  eq (← sub "{{{cores}}}") "{4}"
  eq (← sub "{{core}}") "{core}"

def test_other_braces_untouched (_ : T) : IO Unit := do
  for w in ["${HOME}", "{print}", "{}", "{1,2}", "{", "}", "a{b", "{ cores }", "{cores", "cores}", "awk '{print}'", "{a,b}/c", "{{}", "${HOME}/{cores}x"] do
    let want := if w == "{{}" then "{}" else if w == "${HOME}/{cores}x" then "${HOME}/4x" else w
    eq (← sub w) want
  eq (← sub "}{") "}{"

def test_unknown_names_are_left_alone (_ : T) : IO Unit := do
  for w in ["{core}", "{Cores}", "{memory}", "{clam}", "ab{core}", "{mme}"] do
    eq (← sub w) w

def test_mem_rounds_down (_ : T) : IO Unit := do
  let m := fun k => subst { g with memKib := k } "{mem}"
  eq (m 1023) "0"
  eq (m 1024) "1"
  eq (m 2047) "1"
  eq (m 1048576) "1024"

def settings (nice limit : Bool) : Config.Settings := { Config.resolve none {} none with nice, limit }

def full : Caps := { systemdRun := true, ionice := true, os := .linux }

def mem : String := toString ((2 * 1048576 + 1023) * 1024)

def scope : List String :=
  ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=" ++ mem, "-p", "MemorySwapMax=0", "--unit=claim-c-7.scope", "--"]

def job : List String := ["make", "-j4"]

def test_wrap_everything (_ : T) : IO Unit := do
  eq (wrap full (settings true true) g job)
    { argv := scope ++ ["ionice", "-c3", "nice", "-n", "19"] ++ job, unit := some "claim-c-7.scope", enforced := true }

/-- Where systemd-run reads `$` in the job's words unless told not to, it is told not to. -/
def test_wrap_keeps_dollars_from_systemd (_ : T) : IO Unit := do
  eq (wrap { full with noExpand := true } (settings true true) g job).argv
    (["systemd-run", "--user", "--scope", "--quiet", "--expand-environment=no"] ++ scope.drop 4 ++ ["ionice", "-c3", "nice", "-n", "19"] ++ job)

def test_wrap_without_ionice (_ : T) : IO Unit := do
  eq (wrap { full with ionice := false } (settings true true) g job)
    { argv := scope ++ ["nice", "-n", "19"] ++ job, unit := some "claim-c-7.scope", enforced := true }

def test_wrap_limit_only (_ : T) : IO Unit := do
  eq (wrap full (settings false true) g job) { argv := scope ++ job, unit := some "claim-c-7.scope", enforced := true }

def test_wrap_nice_only (_ : T) : IO Unit := do
  eq (wrap full (settings true false) g job) { argv := ["ionice", "-c3", "nice", "-n", "19"] ++ job, unit := none, enforced := true }
  eq (wrap { full with ionice := false } (settings true false) g job) { argv := ["nice", "-n", "19"] ++ job, unit := none, enforced := true }

def test_wrap_nothing (_ : T) : IO Unit := do
  eq (wrap full (settings false false) g job) { argv := job, unit := none, enforced := true }

def test_wrap_no_systemd (_ : T) : IO Unit := do
  let mac : Caps := { systemdRun := false, ionice := false, os := .darwin }
  eq (wrap mac (settings true true) g job) { argv := ["nice", "-n", "19"] ++ job, unit := none, enforced := false }
  eq (wrap mac (settings false true) g job) { argv := job, unit := none, enforced := false }
  eq (wrap { mac with os := .linux, ionice := true } (settings true true) g job)
    { argv := ["ionice", "-c3", "nice", "-n", "19"] ++ job, unit := none, enforced := false }
  eq (wrap mac (settings true false) g job).enforced true

def test_unit_name (_ : T) : IO Unit := do
  eq (unitName "c-7") "claim-c-7.scope"
  eq (unitName "a b/c\\d é$") "claim-a_b_c_d___.scope"
  eq (unitName "x:y.z_w-1") "claim-x:y.z_w-1.scope"
  eq (unitName "") "claim-.scope"

def wrapped : Wrapped := wrap full (settings true true) g job

def test_finish_exit (_ : T) : IO Unit := do
  eq (finish wrapped g 0 (some "success")) { code := 0, message := none, resetFailed := none }
  eq (finish wrapped g 3 (some "exit-code")) { code := 3, message := none, resetFailed := some "claim-c-7.scope" }
  eq (finish wrapped g 0 none) { code := 0, message := none, resetFailed := some "claim-c-7.scope" }
  eq (finish (wrap full (settings true false) g job) g 3 none) { code := 3, message := none, resetFailed := none }

def test_finish_signal_without_oom (_ : T) : IO Unit := do
  eq (finish wrapped g 137 (some "signal")) { code := 137, message := none, resetFailed := some "claim-c-7.scope" }
  eq (finish wrapped g 143 (some "exit-code")) { code := 143, message := none, resetFailed := some "claim-c-7.scope" }

def test_finish_oom (_ : T) : IO Unit := do
  eq (finish wrapped g 137 (some "oom-kill"))
    { code := 137, message := some "claim: the job used more than its 2.0G claim and was stopped; claim more with --mem", resetFailed := some "claim-c-7.scope" }

def systemdWorks : IO Bool := do
  try
    let o ← IO.Process.output { cmd := "systemd-run", args := #["--user", "--scope", "--quiet", "true"], stdin := .null }
    return o.exitCode == 0
  catch _ => return false

def test_live_oom_kill (_ : T) : IO Unit := do
  unless (← systemdWorks) do IO.println "skipped: systemd-run --user --scope is not usable here"; return
  let id := s!"livetest-{← IO.monoNanosNow}"
  let lim : Grant := { cores := 1, memKib := 65536, id }
  let w := wrap { full with ionice := false } (settings false true) lim ["sh", "-c", "head -c 300M /dev/zero | tail"]
  let some u := w.unit | fail "no unit"
  let some cmd := w.argv.head? | fail "no argv"
  let r ← IO.Process.output { cmd, args := w.argv.tail.toArray, stdin := .null }
  let shown ← IO.Process.output { cmd := "systemctl", args := #["--user", "show", "-p", "Result", "--value", u], stdin := .null }
  let res := (Claims.strip shown.stdout)
  let out := finish w lim r.exitCode.toNat (some res)
  if let some ru := out.resetFailed then
    discard <| IO.Process.output { cmd := "systemctl", args := #["--user", "reset-failed", ru], stdin := .null }
  if res == "success" then IO.println "skipped: the user manager does not enforce MemoryMax here"; return
  eq res "oom-kill"
  unless out.code ≥ 128 do fail s!"exit {out.code}, wanted a signal death"
  has (out.message.getD "") "0.1G claim"

def tests : List Case := [
  ("test_each_placeholder", test_each_placeholder),
  ("test_several_in_a_word", test_several_in_a_word),
  ("test_doubled_braces_are_literal", test_doubled_braces_are_literal),
  ("test_other_braces_untouched", test_other_braces_untouched),
  ("test_unknown_names_are_left_alone", test_unknown_names_are_left_alone),
  ("test_mem_rounds_down", test_mem_rounds_down),
  ("test_wrap_everything", test_wrap_everything),
  ("test_wrap_keeps_dollars_from_systemd", test_wrap_keeps_dollars_from_systemd),
  ("test_wrap_without_ionice", test_wrap_without_ionice),
  ("test_wrap_limit_only", test_wrap_limit_only),
  ("test_wrap_nice_only", test_wrap_nice_only),
  ("test_wrap_nothing", test_wrap_nothing),
  ("test_wrap_no_systemd", test_wrap_no_systemd),
  ("test_unit_name", test_unit_name),
  ("test_finish_exit", test_finish_exit),
  ("test_finish_signal_without_oom", test_finish_signal_without_oom),
  ("test_finish_oom", test_finish_oom),
  ("test_live_oom_kill", test_live_oom_kill)]

end Claims.Tests.Wrap
