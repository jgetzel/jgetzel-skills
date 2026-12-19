import ClaimTests.Harness
import Claims.System

/-! The `wrap_spec` group: placeholders, the wrapper argv, the reading of a job's end, its peak memory and its CPU use, and
live runs of the built `claim` in a systemd scope where one works here. -/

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

/-- What runs a job inside its scope and writes down the scope's peak and CPU use. -/
def pk : List String := ["claim", "peak", "--id", "c-7", "--to", "/s/claim-c-7.scope.peak", "--cpu", "/s/claim-c-7.scope.cpu", "--"]

def prio : List String := ["ionice", "-c3", "nice", "-n", "19"]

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

/-- Where the user manager has the cpu controller, the scope holds the job to its claimed cores' CPU time and, under nice, at
the lowest CPU weight (idle where systemd takes it, else 1). Without the controller, a scope or the limit there is no CPU
property, and a grant of no cores has no quota. -/
def test_wrap_cpu (_ : T) : IO Unit := do
  let cpu : Caps := { full with cpu := true, idle := true }
  let (head, tail) := (scope.take 8, scope.drop 8)
  eq (wrap cpu (settings true true) g pk job)
    { argv := head ++ ["-p", "CPUQuota=400%", "-p", "CPUWeight=idle"] ++ tail ++ pk ++ prio ++ job, unit := some "claim-c-7.scope" }
  eq (wrap { cpu with idle := false } (settings true true) g pk job).argv
    (head ++ ["-p", "CPUQuota=400%", "-p", "CPUWeight=1"] ++ tail ++ pk ++ prio ++ job)
  eq (wrap cpu (settings false true) g pk job).argv (head ++ ["-p", "CPUQuota=400%"] ++ tail ++ pk ++ job)
  eq (wrap cpu (settings true true) { g with cores := 1 } pk job).argv
    (head ++ ["-p", "CPUQuota=100%", "-p", "CPUWeight=idle"] ++ tail ++ pk ++ prio ++ job)
  eq (wrap { cpu with noExpand := true } (settings true true) g pk job).argv
    (["systemd-run", "--user", "--scope", "--quiet", "--expand-environment=no"] ++ head.drop 4 ++
      ["-p", "CPUQuota=400%", "-p", "CPUWeight=idle"] ++ tail ++ pk ++ prio ++ job)
  eq (wrap full (settings true true) g pk job).argv (scope ++ pk ++ prio ++ job)
  eq (wrap cpu (settings true false) g pk job) { argv := prio ++ job, unit := none }
  eq (wrap cpu (settings false false) g pk job) { argv := job, unit := none }
  eq (wrap { cpu with systemdRun := false } (settings true true) g pk job) { argv := prio ++ job, unit := none }
  eq (cpuProps cpu true 0) ["-p", "CPUWeight=idle"]
  eq (cpuProps cpu false 0) []
def test_unit_name (_ : T) : IO Unit := do
  eq (unitName "c-7") "claim-c-7.scope"
  eq (unitName "a b/c\\d é$") "claim-a_b_c_d___.scope"
  eq (unitName "x:y.z_w-1") "claim-x:y.z_w-1.scope"
  eq (unitName "") "claim-.scope"

def wrapped : Wrapped := wrap full (settings true true) g pk job

def test_finish_exit (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "success") none none) { message := none, peak := none, resetFailed := none }
  eq (finish wrapped.unit g (some "exit-code") none none) { message := none, peak := none, resetFailed := some "claim-c-7.scope" }
  eq (finish wrapped.unit g none none none) { message := none, peak := none, resetFailed := some "claim-c-7.scope" }
  eq (finish (wrap full (settings true false) g pk job).unit g none none none) { message := none, peak := none, resetFailed := none }

def test_finish_signal_without_oom (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "signal") none none) { message := none, peak := none, resetFailed := some "claim-c-7.scope" }
  eq (finish wrapped.unit g (some "exit-code") none none) { message := none, peak := none, resetFailed := some "claim-c-7.scope" }

/-- A CPU use: 11.7s of CPU in 3s, throttled in 12 of 30 periods. -/
def used : Cpu := { usec := 11700000, wallUsec := 3000000, periods := 30, throttled := 12, throttledUsec := 900000 }

def test_finish_oom (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "oom-kill") none none)
    { message := some "claim: the job used more than its 2.0G claim and was stopped; claim more with --mem", peak := none,
      resetFailed := some "claim-c-7.scope" }
  eq (finish wrapped.unit g (some "oom-kill") (some 2097152) (some used))
    { message := some "claim: the job used more than its 2.0G claim (peak 2.0G) and was stopped; claim more with --mem",
      peak := none, resetFailed := some "claim-c-7.scope" }

/-- A job's peak is said against its claim, whatever its exit, where it ran in a scope; without a scope there is none. -/
def test_finish_peak (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "success") (some 308224) none)
    { message := none, peak := some "claim: peak 301M of the 2.0G claim", resetFailed := none }
  eq (finish wrapped.unit g (some "exit-code") (some 3250586) none)
    { message := none, peak := some "claim: peak 3.1G of the 2.0G claim", resetFailed := some "claim-c-7.scope" }
  eq (finish none g none (some 308224) (some used)) { message := none, peak := none, resetFailed := none }
  eq (peakText 1047552 none) "peak 1023M"
  eq (peakText 1048064 (some 8388608)) "peak 1.0G of the 8.0G claim"
  eq (memText 0) "0M"; eq (memText 1023) "1M"; eq (memText 1048576) "1.0G"

/-- The CPU a job used is said in the same line as its peak, against its claim's cores: the average over its wall time, and
the share of the limit's periods it was throttled in, where it was. -/
def test_finish_cpu (_ : T) : IO Unit := do
  eq (finish wrapped.unit g (some "success") (some 308224) (some used))
    { message := none, peak := some "claim: peak 301M of the 2.0G claim; 3.9 of 4 cores on average, throttled 40% of the time",
      resetFailed := none }
  eq (finish wrapped.unit g (some "exit-code") none (some { used with throttled := 0 }))
    { message := none, peak := some "claim: 3.9 of 4 cores on average", resetFailed := some "claim-c-7.scope" }
  eq (cpuText { usec := 1000000, wallUsec := 1000000 } (some 1)) (some "1.0 of 1 core on average")
  eq (cpuText used none) (some "3.9 cores on average, throttled 40% of the time")
  eq (cpuText { used with periods := 1000, throttled := 1 } (some 4)) (some "3.9 of 4 cores on average, throttled 1% of the time")
  eq (cpuText { used with periods := 0 } (some 4)) (some "3.9 of 4 cores on average")
  eq (cpuText { used with wallUsec := 0 } (some 4)) none
  eq (cpuText { usec := 2800, wallUsec := 999999 } (some 1)) none
  eq (usageText none none none none) none
  eq (usageText (some 308224) none (some used) none) (some "peak 301M; 3.9 cores on average, throttled 40% of the time")

/-- The CPU use `claim peak` writes down: the job's wall time and the scope's `cpu.stat` as this kernel writes it, the
throttling only where there was a limit; none without the CPU time or the wall time. -/
def test_cpu_parse (_ : T) : IO Unit := do
  eq (Cpu.parse ("wall_usec 3069012\nusage_usec 3100463\nuser_usec 3065681\nsystem_usec 34782\nnice_usec 0\n" ++
      "core_sched.force_idle_usec 0\nnr_periods 31\nnr_throttled 31\nthrottled_usec 9076935\nnr_bursts 0\nburst_usec 0\n"))
    (some { usec := 3100463, wallUsec := 3069012, periods := 31, throttled := 31, throttledUsec := 9076935 })
  eq (Cpu.parse "wall_usec 5\nusage_usec 7\nuser_usec 7\nsystem_usec 0\n") (some { usec := 7, wallUsec := 5 })
  eq (Cpu.parse "usage_usec 7\n") none
  eq (Cpu.parse "wall_usec 5\n") none
  eq (Cpu.parse "") none

/-- A fake of what `endScope` runs: `systemctl show` answered from a list, each command, sleep and line kept in order. -/
abbrev Fake := StateM (List String × List String)

def fakeRun (argv : List String) : Fake (Option (Int × String)) := modifyGet fun (left, log) =>
  let shows := argv.contains "show"
  (some (0, if shows then left.headD "" else ""), (if shows then left.drop 1 else left, log ++ [" ".intercalate argv]))

def note (s : String) : Fake Unit := modify fun (left, log) => (left, log ++ [s])

/-- What `endScope` of the scope `u.scope` under `g` does with `systemctl show` answering `answers`: the peak, and each
command, sleep and line in order. -/
def ends (answers : List String) (rc : UInt32) (peak : Option Int) (cpu : Option Cpu := none) : Option Int × List String :=
  let (p, (_, log)) := Id.run ((endScope fakeRun (fun ms => note s!"sleep {ms}") (fun s => note ("say " ++ s))
    (fun s => note ("peak " ++ s)) "u.scope" g rc peak cpu).run (answers, []))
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
  let (peak, log) := ends [] 0 (some 308224) (some used)
  eq peak (some 308224); eq log ["peak claim: peak 301M of the 2.0G claim; 3.9 of 4 cores on average, throttled 40% of the time"]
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

/-- Why the built `claim` cannot hold a job in a systemd scope here to its claimed cores, or none when it can: a scope, the
user manager's cpu controller, and the 4 CPUs the test keeps busy. -/
def noCpuLimit (t : T) : IO (Option String) := do
  if let some why ← noScope t then return some why
  unless ← System.cpuControllerLinux do return some "the user manager has no cpu controller here"
  let n := (parseInt (← IO.Process.output { cmd := "nproc", stdin := .null }).stdout).getD 0
  if n < 4 then return some s!"{n} CPUs here, fewer than the 4 threads the test keeps busy"
  return none

/-- A job that keeps 4 threads busy for 3s, then prints the cores it used on average as it measures them itself: its
children's CPU time over its wall time. -/
def busy4 : List String :=
  ["sh", "-c", "s=$(date +%s%N); for i in 1 2 3 4; do timeout 3 sh -c 'while :; do :; done' & done; wait; " ++
    "e=$(date +%s%N); set -- $(cut -d' ' -f16,17 /proc/$$/stat) $(getconf CLK_TCK); " ++
    "echo \"$(( ($1 + $2) * 1000000000 / $3 * 10 / (e - s) ))\""]

/-- The cores `busy4` says it used. -/
def selfCores (out : String) : Float := Float.ofInt ((parseInt out).getD 0) / 10

/-- The average cores in an end line's `; <avg> of`. -/
def avgIn (s : String) : Option Float :=
  ((s.splitOn "; ").drop 1).head? >>= fun w => parseFloat (String.ofList (w.toList.takeWhile fun c => c.isDigit || c == '.'))

/-- A job that keeps 4 threads busy under a claim of 1 core uses about 1 core and says it was throttled; under --no-limit it
uses about 4, with no line. Both without nice, so the machine's other work does not starve it of the core it claimed. -/
def test_live_cpu_limit (t : T) : IO Unit := do
  if let some why ← noCpuLimit t then IO.println s!"skipped: {why}"; return
  let r ← t.exec ([← bin, "run", "--cores", "1", "--mem", "1", "--no-nice", "--"] ++ busy4)
  eq r.code 0
  let [line] := splitlines r.stderr | fail s!"stderr: {r.stderr}"
  has line " of 1 core on average, throttled "; has line "% of the time"
  let some avg := avgIn line | fail s!"no average in {line}"
  unless 0.6 ≤ avg && avg ≤ 1.2 do fail s!"{avg} cores on average under a claim of 1: {line}"
  unless selfCores r.stdout ≤ 1.3 do fail s!"the job measured {selfCores r.stdout} cores under a claim of 1"
  let r ← t.exec ([← bin, "run", "--cores", "1", "--mem", "1", "--no-nice", "--no-limit", "--"] ++ busy4)
  eq r.code 0; eq r.stderr ""
  unless selfCores r.stdout ≥ 2.0 do fail s!"the job measured {selfCores r.stdout} cores under --no-limit"

/-- `claim peak` runs its words as they are and exits with their code, here or in a scope. -/
def test_peak_runs_the_words_as_they_are (t : T) : IO Unit := do
  let r ← t.exec [← bin, "peak", "--id", "x", "--to", t.d ++ "/pk", "--", "sh", "-c", "printf '%s|' \"$@\"; exit 3", "sh", "a b", "$HOME", "{cores}", "*"]
  eq r.code 3; eq r.stdout "a b|$HOME|{cores}|*|"; eq r.stderr ""
  let r ← t.exec [← bin, "peak", "--id", "x", "--to", t.d ++ "/pk", "--", "no-such-command-claim"]
  eq r.code 127; has r.stderr "no-such-command-claim: command not found"

def tests : List Case := tests%

end Claims.Tests.Wrap
