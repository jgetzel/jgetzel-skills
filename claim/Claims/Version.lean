/-! claim's versions: its own, its ops' wire's and its JSON output's. -/

namespace Claims

/-- claim's version. -/
def VERSION : String := "0.1.0"

/-- The version of the ops' wire: sent with each op (`--wire`) and the first line of each reply, `claim-op <version>`. -/
def PROTOCOL : Nat := 3

/-- The version of claim's JSON output, its `v`. -/
def JSON_VERSION : Int := 1

end Claims
