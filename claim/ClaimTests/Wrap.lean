import ClaimTests.Harness
import Claims.Wrap

/-! The `wrap_spec` group: placeholders, the wrapper argv, the reading of a job's end and its peak memory, and live runs of
the built `claim` in a systemd scope where one works here. -/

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

def full : Caps := { systemdRun := true, ionice := true }

def mem : String := toString ((2 * 1048576 + 1023) * 1024)

def scope : List String :=
  ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=" ++ mem, "-p", "MemorySwapMax=0", "--unit=claim-c-7.scope", "--"]

def job : List String := ["make", "-j4"]

/-- What runs a job inside its scope and writes down the scope's peak. -/
def pk : List String := ["claim", "peak", "--id", "c-7", "--to", "/s/claim-c-7.scope.peak", "--"]

def test_wrap_everything (_ : T) : IO Unit := do
  eq (wrap full (settings true true) g pk job)
    { argv := scope ++ pk ++ ["ionice", "-c3", "nice", "-n", "19"] ++ job, unit := some "claim-c-7.scope" }

/-- Where systemd-run reads `$` in the job's words unless told not to, it is told not to. -/
def test_wrap_keeps_dollars_from_systemd (_ : T) : IO Unit := do
  eq (wrap { full with noExpand := true } (settings true true) g pk job).argv
    (["systemd-run", "--user", "--scope", "--quiet", "--expand-environment=no"] ++ scope.drop 4 ++ pk ++
      ["ionice", "-c3", "nice", "-n", "19"] ++ job)

def test_wrap_without_ionice (_ : T) : IO Unit := do
  eq (wrap { full with ionice := false } (settings true true) g pk job)
    { argv := scope ++ pk ++ ["nice", "-n", "19"] ++ job, unit := some "claim-c-7.scope" }

def test_wrap_limit_only (_ : T) : IO Unit := do
  eq (wrap full (settings false true) g pk job) { argv := scope ++ pk ++ job, unit := some "claim-c-7.scope" }

/-- Without a scope there is no peak to write down: the job runs under nice and ionice alone. -/
def test_wrap_nice_only (_ : T) : IO Unit := do
  eq (wrap full (settings true false) g pk job) { argv := ["ionice", "-c3", "nice", "-n", "19"] ++ job, unit := none }
  eq (wrap { full with ionice := false } (settings true false) g pk job) { argv := ["nice", "-n", "19"] ++ job, unit := none }

def test_wrap_nothing (_ : T) : IO Unit := do
  eq (wrap full (settings false false) g pk job) { argv := job, unit := none }

def test_wrap_no_systemd (_ : T) : IO Unit := do
  let mac : Caps := { systemdRun := false, ionice := false }
  eq (wrap mac (settings true true) g pk job) { argv := ["nice", "-n", "19"] ++ job, unit := none }
  eq (wrap mac (settings false true) g pk job) { argv := job, unit := none }
  eq (wrap { mac with ionice := true } (settings true true) g pk job)
    { argv := ["ionice", "-c3", "nice", "-n", "19"] ++ job, unit := none }
def test_unit_name (_ : T) : IO Unit := do
  eq (unitName "c-7") "claim-c-7.scope"
  eq (unitName "a b/c\\d é$") "claim-a_b_c_d___.scope"
  eq (unitName "x:y.z_w-1") "claim-x:y.z_w-1.scope"
  eq (unitName "") "claim-.scope"

def wrapped : Wrapped := wrap full (settings true true) g pk job

def test_finish_exit (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "success") none) { message := none, peak := none, resetFailed := none }
  eq (finish wrapped.unit g (some "exit-code") none) { message := none, peak := none, resetFailed := some "claim-c-7.scope" }
  eq (finish wrapped.unit g none none) { message := none, peak := none, resetFailed := some "claim-c-7.scope" }
  eq (finish (wrap full (settings true false) g pk job).unit g none none) { message := none, peak := none, resetFailed := none }

def test_finish_signal_without_oom (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "signal") none) { message := none, peak := none, resetFailed := some "claim-c-7.scope" }
  eq (finish wrapped.unit g (some "exit-code") none) { message := none, peak := none, resetFailed := some "claim-c-7.scope" }

def test_finish_oom (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "oom-kill") none)
    { message := some "claim: the job used more than its 2.0G claim and was stopped; claim more with --mem", peak := none,
      resetFailed := some "claim-c-7.scope" }
  eq (finish wrapped.unit g (some "oom-kill") (some 2097152))
    { message := some "claim: the job used more than its 2.0G claim (peak 2.0G) and was stopped; claim more with --mem",
      peak := none, resetFailed := some "claim-c-7.scope" }

/-- A job's peak is said against its claim, whatever its exit, where it ran in a scope; without a scope there is none. -/
def test_finish_peak (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "success") (some 308224))
    { message := none, peak := some "claim: peak 301M of the 2.0G claim", resetFailed := none }
  eq (finish wrapped.unit g (some "exit-code") (some 3250586))
    { message := none, peak := some "claim: peak 3.1G of the 2.0G claim", resetFailed := some "claim-c-7.scope" }
  eq (finish none g none (some 308224)) { message := none, peak := none, resetFailed := none }
  eq (peakText 1047552 none) "peak 1023M"
  eq (peakText 1048064 (some 8388608)) "peak 1.0G of the 8.0G claim"
  eq (memText 0) "0M"; eq (memText 1023) "1M"; eq (memText 1048576) "1.0G"

/-- A fake of what `endScope` runs: `systemctl show` answered from a list, each command, sleep and line kept in order. -/
abbrev Fake := StateM (List String × List String)

def fakeRun (argv : List String) : Fake (Option (Int × String)) := modifyGet fun (left, log) =>
  let shows := argv.contains "show"
  (some (0, if shows then left.headD "" else ""), (if shows then left.drop 1 else left, log ++ [" ".intercalate argv]))

def note (s : String) : Fake Unit := modify fun (left, log) => (left, log ++ [s])

/-- What `endScope` of the scope `u.scope` under `g` does with `systemctl show` answering `answers`: the peak, and each
command, sleep and line in order. -/
def ends (answers : List String) (rc : UInt32) (peak : Option Int) : Option Int × List String :=
  let (p, (_, log)) := Id.run ((endScope fakeRun (fun ms => note s!"sleep {ms}") (fun s => note ("say " ++ s))
    (fun s => note ("peak " ++ s)) "u.scope" g rc peak).run (answers, []))
  (p, log)

/-- A job killed by a signal before systemd has read an out-of-memory kill is asked about again until systemd has; the peak
is the one it keeps of the failed scope when none was written down. A job that exited with a code, or ended with its scope
settled, is asked about once. -/
def test_end_scope_waits_for_systemd_to_settle (_ : T) : IO Unit := do
  let asked := "systemctl --user show -p Result -p MemoryPeak -p ActiveState u.scope"
  let (peak, log) := ends ["Result=success\nActiveState=active\n", "Result=success\nActiveState=deactivating\n",
    "Result=oom-kill\nActiveState=deactivating\nMemoryPeak=214745088\n"] 137 none
  eq peak (some 209712)
  eq log [asked, "sleep 50", asked, "sleep 50", asked,
    "say claim: the job used more than its 2.0G claim (peak 205M) and was stopped; claim more with --mem",
    "systemctl --user reset-failed u.scope"]
  let (peak, log) := ends ["Result=success\nActiveState=inactive\nMemoryPeak=[not set]\n"] 3 (some 308224)
  eq peak (some 308224)
  eq log [asked, "peak claim: peak 301M of the 2.0G claim"]
  let (peak, log) := ends [] 0 (some 308224)
  eq peak (some 308224); eq log ["peak claim: peak 301M of the 2.0G claim"]
  let busy := List.replicate 200 "Result=success\nActiveState=active\n"
  eq ((ends busy 143 none).2.filter (· == asked)).length SETTLE_TRIES
  eq (ends busy 1 none).2 [asked]
  eq (ends [""] 1 none).2 [asked, "systemctl --user reset-failed u.scope"]

/-- Why the built `claim` cannot run a job in a systemd scope here and read the scope's peak memory, or none when it can. -/
def noScope (t : T) : IO (Option String) := do
  put (t.d ++ "/probe") "cat \"/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)/memory.peak\"\n"
  try
    let o ← IO.Process.output { cmd := "systemd-run", args := #["--user", "--scope", "--quiet", "sh", t.d ++ "/probe"], stdin := .null }
    if o.exitCode != 0 then return some "systemd-run --user --scope is not usable here"
    if (parseInt o.stdout).isNone then return some "a scope here has no memory.peak"
    return none
  catch _ => return some "systemd-run --user --scope is not usable here"

/-- The KiB of a `peak <size> ` in `s`, none without one. -/
def peakIn (s : String) : Option Int := do
  let w ← ((s.splitOn "peak ").drop 1).head?
  let n := String.ofList ((w.toList.takeWhile fun c => c.isDigit || c == '.'))
  let x ← parseFloat n
  match w.toList.drop n.length with
  | 'M' :: _ => some (x * 1024).toUInt64.toNat
  | 'G' :: _ => some (x * 1048576).toUInt64.toNat
  | _ => none

/-- A job in a scope that holds 100M says a peak of at least that much, against its claim, after its own output; its exit code
is its own. -/
def test_live_peak (t : T) : IO Unit := do
  if let some why ← noScope t then IO.println s!"skipped: {why}"; return
  let r ← t.exec [← bin, "run", "--cores", "1", "--mem", "1", "--", "sh", "-c", "head -c 100M /dev/zero | tail | wc -c; exit 3"]
  eq r.code 3; eq r.stdout "104857600\n"
  let [line] := splitlines r.stderr | fail s!"stderr: {r.stderr}"
  has line "claim: peak "; has line "M of the 1.0G claim"
  let some kb := peakIn line | fail s!"no peak in {line}"
  unless 102400 ≤ kb && kb < 1048576 do fail s!"peak {kb} KiB for a job that held 100M"

/-- A job in a scope that uses more than its claim is stopped, with a line naming the claim and the peak. -/
def test_live_oom_kill (t : T) : IO Unit := do
  if let some why ← noScope t then IO.println s!"skipped: {why}"; return
  let r ← t.exec [← bin, "run", "--cores", "1", "--mem", "64M", "--", "sh", "-c", "head -c 300M /dev/zero | tail"]
  if r.code == 0 then IO.println "skipped: the user manager does not enforce MemoryMax here"; return
  unless r.code ≥ 128 do fail s!"exit {r.code}, wanted a signal death"
  has r.stderr "claim: the job used more than its 0.1G claim (peak 64M) and was stopped; claim more with --mem\n"
  hasnt r.stderr "claim: peak"

/-- `claim peak` runs its words as they are and exits with their code, here or in a scope. -/
def test_peak_runs_the_words_as_they_are (t : T) : IO Unit := do
  let r ← t.exec [← bin, "peak", "--id", "x", "--to", t.d ++ "/pk", "--", "sh", "-c", "printf '%s|' \"$@\"; exit 3", "sh", "a b", "$HOME", "{cores}", "*"]
  eq r.code 3; eq r.stdout "a b|$HOME|{cores}|*|"; eq r.stderr ""
  let r ← t.exec [← bin, "peak", "--id", "x", "--to", t.d ++ "/pk", "--", "no-such-command-claim"]
  eq r.code 127; has r.stderr "no-such-command-claim: command not found"

def tests : List Case := tests%

end Claims.Tests.Wrap
