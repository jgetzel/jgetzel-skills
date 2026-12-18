import Claims.Config
import Claims.Text

/-! How a granted claim and a command become the process claim starts: placeholder substitution, the wrapper argv, and the
reading of how the job ended. All pure but `endScope`, which runs `systemctl` through the `run` it is given. -/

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

/-- The job under the settings' priority and memory limit, with systemd-run outermost, then nice and ionice. -/
def wrap (caps : Caps) (s : Config.Settings) (g : Grant) (job : List String) : Wrapped :=
  let prio := if !s.nice then [] else (if caps.ionice then ["ionice", "-c3"] else []) ++ ["nice", "-n", "19"]
  if s.limit && caps.systemdRun then
    let u := unitName g.id
    { argv := ["systemd-run", "--user", "--scope", "--quiet"] ++ (if caps.noExpand then ["--expand-environment=no"] else []) ++
        ["-p", s!"MemoryMax={g.memKib * 1024}", "-p", "MemorySwapMax=0", s!"--unit={u}", "--"] ++ prio ++ job
      unit := some u }
  else { argv := prio ++ job, unit := none }

/-- What claim reports of a finished job. -/
structure Outcome where
  message : Option String
  resetFailed : Option String
  deriving BEq, Repr

/-- What claim reports of a job run in the scope `unit` (none: no scope) under grant `g`, from the scope's `Result` (read
when there was a scope): for an out-of-memory kill, the message naming the claim. A failed scope is to be reset. -/
def finish (unit : Option String) (g : Grant) (result : Option String) : Outcome :=
  let reset := match unit with
    | some u => if result == some "success" then none else some u
    | none => none
  let message :=
    if unit.isSome && result == some "oom-kill" then
      some s!"claim: the job used more than its {gi g.memKib}G claim and was stopped; claim more with --mem"
    else none
  { message, resetFailed := reset }

/-- Ends the scope `unit` of a job under grant `g` that exited `rc`: when it failed, the scope's `Result` is read through
`run`, an out-of-memory kill said through `say`, and a failed scope reset. -/
def endScope {m : Type → Type} [Monad m] (run : List String → m (Option (Int × String))) (say : String → m Unit)
    (unit : String) (g : Grant) (rc : UInt32) : m Unit := do
  if rc != 0 then
    let result := (← run ["systemctl", "--user", "show", "-p", "Result", "--value", unit]).map (strip ·.2)
    let o := finish (some unit) g result
    if let some msg := o.message then say msg
    if let some ru := o.resetFailed then discard <| run ["systemctl", "--user", "reset-failed", ru]

end Claims.Wrap
