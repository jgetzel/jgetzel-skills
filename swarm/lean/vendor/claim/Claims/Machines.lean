import Claims.Host
import Lean.Data.Json

/-! The machines `hc` knows. -/

namespace Claims
open Lean (Json)

/-- `{name: machine}` from `hc machine ls --json`; none when hc did not answer with a machine list. -/
def hcMachines? {m : Type → Type} [Monad m] (h : Host m) : m (Option (List (String × Json))) := do
  let some (0, txt) ← h.run ["hc", "machine", "ls", "--json"] | return none
  let some (.arr ms) := (Json.parse txt).toOption.bind (·.getObjVal? "machines" |>.toOption) | return none
  return some (ms.toList.filterMap fun x => (x.getObjVal? "name" |>.toOption.bind fun | .str s => some s | _ => none).map (·, x)).reverse

/-- `{name: machine}` from `hc machine ls --json`, [] without hc. -/
def hcMachines {m : Type → Type} [Monad m] (h : Host m) : m (List (String × Json)) :=
  return (← hcMachines? h).getD []

/-- A machine's string field of `hcMachines`. -/
def machineStr (x : Json) (k : String) : Option String :=
  match x.getObjVal? k with | .ok (.str s) => some s | _ => none

end Claims
