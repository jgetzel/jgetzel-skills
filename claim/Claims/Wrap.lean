import Claims.Config
import Claims.Text

/-! How a granted claim and a command become the process claim starts: placeholder substitution, the wrapper argv, and the
reading of how the job ended, the memory it peaked at and the CPU it used. All pure but `endScope`, which runs `systemctl`
through the `run` it is given. -/

namespace Claims.Wrap
open Claims

/-- What the job is told about its claim: granted cores, granted memory in KiB, the claim id. -/
structure Grant where
  cores : Int
  memKib : Int
  id : String
  deriving BEq, Repr

/-- The placeholders, in the order they are offered. -/
def names : List String := ["cores", "mem", "claim"]

/-- The value of a placeholder. -/
def Grant.value (g : Grant) : String → Option String
  | "cores" => some (toString g.cores)
  | "mem" => some (toString (g.memKib / 1024))
  | "claim" => some g.id
  | _ => none

def substGo (g : Grant) : Nat → List Char → List Char → String
  | 0, _, acc => String.ofList acc.reverse
  | _, [], acc => String.ofList acc.reverse
  | n + 1, '{' :: '{' :: r, acc => substGo g n r ('{' :: acc)
  | n + 1, '}' :: '}' :: r, acc => substGo g n r ('}' :: acc)
  | n + 1, '{' :: r, acc =>
    let name := r.takeWhile Char.isAlpha
    match r.drop name.length, g.value (String.ofList name) with
    | '}' :: rest, some v => substGo g n rest (v.toList.reverse ++ acc)
    | _, _ => substGo g n r ('{' :: acc)
  | n + 1, c :: r, acc => substGo g n r (c :: acc)

/-- The word with `{cores}`, `{mem}` (whole MiB) and `{claim}` replaced and `{{`, `}}` made literal; every other brace
stays as written. -/
def subst (g : Grant) (w : String) : String :=
  substGo g (w.length + 1) w.toList []

/-- Each word of the argv, substituted. -/
def substArgv (g : Grant) (argv : List String) : List String :=
  argv.map (subst g)

/-- What the machine offers: systemd-run on a reachable user manager, `ionice`; `noExpand`: systemd-run takes
`--expand-environment=no`, without which it reads `$` in the job's words; `cpu`: the user manager has the cpu controller,
without which a scope's CPUQuota and CPUWeight do nothing; `idle`: systemd-run takes `CPUWeight=idle`. -/
structure Caps where
  systemdRun : Bool
  ionice : Bool
  noExpand : Bool := false
  cpu : Bool := false
  idle : Bool := false
  deriving BEq, Repr

/-- The argv to spawn. `unit` is the scope's name when there is one. -/
structure Wrapped where
  argv : List String
  unit : Option String
  deriving BEq, Repr

/-- The claim id as systemd unit-name characters (ASCII letters, digits, `:-_.`), the rest as `_`. -/
def unitName (id : String) : String :=
  let ok := fun c : Char => (c.isAlphanum && c.toNat < 128) || c == ':' || c == '-' || c == '_' || c == '.'
  "claim-" ++ String.ofList (id.toList.map fun c => if ok c then c else '_') ++ ".scope"

/-- The scope's CPU properties where the user manager has the cpu controller: CPUQuota, the granted cores' CPU time; with
`nice`, the lowest CPU weight too (`idle` where systemd takes it, else 1), since once a scope has a CPU property every scope
beside it is a CPU group of its own and nice counts only inside one. -/
def cpuProps (caps : Caps) (nice : Bool) (cores : Int) : List String :=
  if !caps.cpu then [] else
  (if cores > 0 then ["-p", s!"CPUQuota={cores * 100}%"] else []) ++
    (if nice then ["-p", if caps.idle then "CPUWeight=idle" else "CPUWeight=1"] else [])

/-- The job under the settings' priority and limits: systemd-run outermost, with the claimed memory and cores, then, where
there is a scope, `peak` (the argv that runs the rest inside the scope and writes down the scope's peak memory and CPU use
once it ends), then nice and ionice. -/
def wrap (caps : Caps) (s : Config.Settings) (g : Grant) (peak : List String) (job : List String) : Wrapped :=
  let prio := if !s.nice then [] else (if caps.ionice then ["ionice", "-c3"] else []) ++ ["nice", "-n", "19"]
  if s.limit && caps.systemdRun then
    let u := unitName g.id
    { argv := ["systemd-run", "--user", "--scope", "--quiet"] ++ (if caps.noExpand then ["--expand-environment=no"] else []) ++
        ["-p", s!"MemoryMax={g.memKib * 1024}", "-p", "MemorySwapMax=0"] ++ cpuProps caps s.nice g.cores ++
        [s!"--unit={u}", "--"] ++ peak ++ prio ++ job
      unit := some u }
  else { argv := prio ++ job, unit := none }

/-- A job's peak memory `kb` (KiB), against its claim's `claimKib` when known: `peak 3.1G of the 8.0G claim`. -/
def peakText (kb : Int) (claimKib : Option Int) : String :=
  s!"peak {memText kb}" ++ claimKib.elim "" fun c => s!" of the {gi c}G claim"

/-- The CPU a job used, from its scope's `cpu.stat` once it ended: its CPU time and wall time (µs); where its cores were
limited, the periods of the limit it ran in, those it ran out of CPU time in, and how long its threads waited for more
(µs, summed over CPUs). -/
structure Cpu where
  usec : Int
  wallUsec : Int
  periods : Int := 0
  throttled : Int := 0
  throttledUsec : Int := 0
  deriving BEq, Repr

/-- A `Cpu` from `key value` lines: `cpu.stat`'s `usage_usec`, `nr_periods`, `nr_throttled` and `throttled_usec`, and
`wall_usec`; none without the CPU time or the wall time. -/
def Cpu.parse (s : String) : Option Cpu := do
  let get (k : String) : Option Int := (splitlines s).findSome? fun l => match words l with
    | [k', v] => if k' == k then parseInt v else none
    | _ => none
  return { usec := ← get "usage_usec", wallUsec := ← get "wall_usec", periods := (get "nr_periods").getD 0,
           throttled := (get "nr_throttled").getD 0, throttledUsec := (get "throttled_usec").getD 0 }

/-- The shortest wall time (µs) over which a job's average cores are said: within a period of its limit (100ms) a job may
use all of the period's CPU time at once, and the wrapper's own start counts too. -/
def CPU_MIN_WALL : Int := 1000000

/-- The CPU a job used, against its claim's `cores` when known: `3.9 of 4 cores on average, throttled 41% of the time`,
the throttling (the share of the limit's periods it ran out of CPU time in) only when it was; none for a job that ran less
than `CPU_MIN_WALL`. -/
def cpuText (c : Cpu) (cores : Option Int) : Option String :=
  if c.wallUsec < CPU_MIN_WALL then none else
  let avg := fixed (Float.ofInt c.usec / Float.ofInt c.wallUsec) 1
  let of := cores.elim " cores" fun n => s!" of {n} {if n == 1 then "core" else "cores"}"
  let thr := if c.throttled > 0 && c.periods > 0 then
      s!", throttled {max 1 ((c.throttled * 100 + c.periods / 2) / c.periods)}% of the time" else ""
  some s!"{avg}{of} on average{thr}"

/-- What a job used of its claim, for the line claim says when it ends: `peakText` of its peak against the claim's memory
`mem`, then `cpuText` of its CPU against the claim's `cores`, either alone; none with neither. -/
def usageText (peak : Option Int) (mem : Option Int) (cpu : Option Cpu) (cores : Option Int) : Option String :=
  match (peak.map (peakText · mem)).toList ++ (cpu.bind (cpuText · cores)).toList with
  | [] => none
  | ps => some ("; ".intercalate ps)

/-- What claim reports of a finished job: the message for a job its scope stopped for memory, else the line with its peak
and CPU use; the failed scope to reset. -/
structure Outcome where
  message : Option String
  peak : Option String
  resetFailed : Option String
  deriving BEq, Repr

/-- What claim reports of a job run in the scope `unit` (none: no scope) under grant `g`, from the scope's `Result` (read
when there was a scope), its peak memory in KiB and its CPU use (each none: not written down): for an out-of-memory kill,
the message naming the claim and the peak; else the peak and the CPU use against the claim (`usageText`). A failed scope is
to be reset. -/
def finish (unit : Option String) (g : Grant) (result : Option String) (peak : Option Int) (cpu : Option Cpu) : Outcome :=
  let reset := match unit with
    | some u => if result == some "success" then none else some u
    | none => none
  let oom := unit.isSome && result == some "oom-kill"
  let message :=
    if oom then
      some (s!"claim: the job used more than its {gi g.memKib}G claim" ++ peak.elim "" (s!" (peak {memText ·})") ++
        " and was stopped; claim more with --mem")
    else none
  let line := if oom || unit.isNone then none else
    (usageText peak (some g.memKib) cpu (some g.cores)).map (s!"claim: {·}")
  { message, peak := line, resetFailed := reset }

/-- The value of property `key` in `systemctl show`'s `key=value` lines. -/
def prop (shown key : String) : Option String :=
  (splitlines shown).findSome? fun l => if l.startsWith (key ++ "=") then some (l.drop (key.length + 1)).toString else none

/-- How many times, and how many ms apart, the scope of a job killed by a signal is asked about until systemd has settled it. -/
def SETTLE_TRIES : Nat := 40
def SETTLE_MS : Nat := 50

/-- `systemctl show` of the scope `unit`'s `Result`, `MemoryPeak` and `ActiveState` through `run`, asked `tries` times at
most, `SETTLE_MS` apart through `sleep`, until systemd has settled it: a result other than success read, or the scope no
longer active. -/
def settled {m : Type → Type} [Monad m] (run : List String → m (Option (Int × String))) (sleep : Nat → m Unit)
    (unit : String) (tries : Nat) : m String := do
  let mut shown := ""
  for i in [0:tries] do
    if i > 0 then sleep SETTLE_MS
    shown := ((← run ["systemctl", "--user", "show", "-p", "Result", "-p", "MemoryPeak", "-p", "ActiveState", unit]).map
      (·.2)).getD ""
    let active := ["active", "activating", "deactivating", "reloading"].contains ((prop shown "ActiveState").getD "")
    if prop shown "Result" != some "success" || !active then break
  return shown

/-- Ends the scope `unit` of a job under grant `g` that exited `rc`, `peak` its peak memory and `cpu` its CPU use as written
down inside the scope: when it failed, the scope's `Result` is read, with the `MemoryPeak` systemd keeps of a failed scope
(for a scope whose processes were all killed before one wrote the peak down), an out-of-memory kill said through `say` and a
failed scope reset; else the peak and the CPU use are said through `sayPeak`. The peak, from either. A job killed by a
signal can end before systemd has read an out-of-memory kill, its scope still active with a result of success: its scope is
asked about until systemd has settled it (`settled`, `SETTLE_TRIES`); any other is asked about once. -/
def endScope {m : Type → Type} [Monad m] (run : List String → m (Option (Int × String))) (sleep : Nat → m Unit)
    (say sayPeak : String → m Unit) (unit : String) (g : Grant) (rc : UInt32) (peak : Option Int) (cpu : Option Cpu) :
    m (Option Int) := do
  let (result, kept) ← if rc == 0 then pure (some "success", none) else do
    let shown ← settled run sleep unit (if rc ≥ 128 then SETTLE_TRIES else 1)
    pure (prop shown "Result", ((prop shown "MemoryPeak").bind parseInt).map fun b => (b + 1023) / 1024)
  let peak := peak <|> kept
  let o := finish (some unit) g result peak cpu
  if let some msg := o.message then say msg
  if let some l := o.peak then sayPeak l
  if let some ru := o.resetFailed then discard <| run ["systemctl", "--user", "reset-failed", ru]
  return peak

end Claims.Wrap
