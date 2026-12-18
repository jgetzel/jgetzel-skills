import Claims.Config
import Claims.Text

/-! How a granted claim and a command become the process claim starts: placeholder substitution, the wrapper argv, and the
reading of how the job ended. All pure. -/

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

inductive Os where
  | linux | darwin | other
  deriving BEq, Repr

/-- What the machine offers: systemd-run on a reachable user manager, `ionice`, the OS; `noExpand`: systemd-run takes
`--expand-environment=no`, without which it reads `$` in the job's words. -/
structure Caps where
  systemdRun : Bool
  ionice : Bool
  os : Os
  noExpand : Bool := false
  deriving BEq, Repr

/-- The argv to spawn. `unit` is the scope's name when there is one; `enforced` is false when the limit is on but cannot be
applied here. -/
structure Wrapped where
  argv : List String
  unit : Option String
  enforced : Bool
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
      unit := some u, enforced := true }
  else { argv := prio ++ job, unit := none, enforced := !s.limit }

/-- What claim reports of a finished job. -/
structure Outcome where
  code : Int
  message : Option String
  resetFailed : Option String
  deriving BEq, Repr

/-- The job's exit status and the scope's `Result` (read when there was a scope) as what claim reports: the status itself, and
for an out-of-memory kill the message naming the claim. A failed scope is to be reset. -/
def finish (w : Wrapped) (g : Grant) (status : Int) (result : Option String) : Outcome :=
  let reset := match w.unit with
    | some u => if result == some "success" then none else some u
    | none => none
  let message :=
    if w.unit.isSome && result == some "oom-kill" then
      some s!"claim: the job used more than its {gi g.memKib}G claim and was stopped; claim more with --mem"
    else none
  { code := status, message, resetFailed := reset }

end Claims.Wrap
