import Claims.Config
import Claims.Text

/-! How a granted claim and a command become the process claim starts: placeholder substitution, the wrapper argv, and the
reading of how the job ended and the memory it peaked at. All pure but `endScope`, which runs `systemctl` through the `run`
it is given. -/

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
`--expand-environment=no`, without which it reads `$` in the job's words. -/
structure Caps where
  systemdRun : Bool
  ionice : Bool
  noExpand : Bool := false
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

/-- The job under the settings' priority and memory limit: systemd-run outermost, then, where there is a scope, `peak` (the
argv that runs the rest inside the scope and writes down the scope's peak memory once it ends), then nice and ionice. -/
def wrap (caps : Caps) (s : Config.Settings) (g : Grant) (peak : List String) (job : List String) : Wrapped :=
  let prio := if !s.nice then [] else (if caps.ionice then ["ionice", "-c3"] else []) ++ ["nice", "-n", "19"]
  if s.limit && caps.systemdRun then
    let u := unitName g.id
    { argv := ["systemd-run", "--user", "--scope", "--quiet"] ++ (if caps.noExpand then ["--expand-environment=no"] else []) ++
        ["-p", s!"MemoryMax={g.memKib * 1024}", "-p", "MemorySwapMax=0", s!"--unit={u}", "--"] ++ peak ++ prio ++ job
      unit := some u }
  else { argv := prio ++ job, unit := none }

/-- A job's peak memory `kb` (KiB), against its claim's `claimKib` when known: `peak 3.1G of the 8.0G claim`. -/
def peakText (kb : Int) (claimKib : Option Int) : String :=
  s!"peak {memText kb}" ++ claimKib.elim "" fun c => s!" of the {gi c}G claim"

/-- What claim reports of a finished job: the message for a job its scope stopped for memory, else the line with its peak;
the failed scope to reset. -/
structure Outcome where
  message : Option String
  peak : Option String
  resetFailed : Option String
  deriving BEq, Repr

/-- What claim reports of a job run in the scope `unit` (none: no scope) under grant `g`, from the scope's `Result` (read
when there was a scope) and its peak memory in KiB (none: not written down): for an out-of-memory kill, the message naming
the claim and the peak; else the peak against the claim. A failed scope is to be reset. -/
def finish (unit : Option String) (g : Grant) (result : Option String) (peak : Option Int) : Outcome :=
  let reset := match unit with
    | some u => if result == some "success" then none else some u
    | none => none
  let oom := unit.isSome && result == some "oom-kill"
  let message :=
    if oom then
      some (s!"claim: the job used more than its {gi g.memKib}G claim" ++ peak.elim "" (s!" (peak {memText ·})") ++
        " and was stopped; claim more with --mem")
    else none
  let line := if oom || unit.isNone then none else peak.map fun p => s!"claim: {peakText p (some g.memKib)}"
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

/-- Ends the scope `unit` of a job under grant `g` that exited `rc`, `peak` its peak memory as written down inside the
scope: when it failed, the scope's `Result` is read, with the `MemoryPeak` systemd keeps of a failed scope (for a scope whose
processes were all killed before one wrote the peak down), an out-of-memory kill said through `say` and a failed scope
reset; else the peak is said through `sayPeak`. The peak, from either. A job killed by a signal can end before systemd has
read an out-of-memory kill, its scope still active with a result of success: its scope is asked about until systemd has
settled it (`settled`, `SETTLE_TRIES`); any other is asked about once. -/
def endScope {m : Type → Type} [Monad m] (run : List String → m (Option (Int × String))) (sleep : Nat → m Unit)
    (say sayPeak : String → m Unit) (unit : String) (g : Grant) (rc : UInt32) (peak : Option Int) : m (Option Int) := do
  let (result, kept) ← if rc == 0 then pure (some "success", none) else do
    let shown ← settled run sleep unit (if rc ≥ 128 then SETTLE_TRIES else 1)
    pure (prop shown "Result", ((prop shown "MemoryPeak").bind parseInt).map fun b => (b + 1023) / 1024)
  let peak := peak <|> kept
  let o := finish (some unit) g result peak
  if let some msg := o.message then say msg
  if let some l := o.peak then sayPeak l
  if let some ru := o.resetFailed then discard <| run ["systemctl", "--user", "reset-failed", ru]
  return peak

end Claims.Wrap
