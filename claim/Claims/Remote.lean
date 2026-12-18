import Claims.Store
import Claims.Config

/-! Ledger ops on other machines: `claim op here --wire <version> …` run there through the configured transport. The far
side refuses another version before it reads the ledger; this side refuses a reply in another version. -/

namespace Claims
open Ledger (Reply)

/-- The version of the ops' wire: sent with each op (`--wire`) and the first line of each reply, `claim-op <version>`. -/
def PROTOCOL : Nat := 3

/-- claim's version. -/
def VERSION : String := "0.1.0"

def opHeader : String := s!"claim-op {PROTOCOL}"

/-- How a named machine is reached: the argv that runs `claim op here --wire <version>` there, before the op's own words,
or why none. -/
abbrev Via := String → Except String (List String)

/-- No machine but here. -/
def Via.hereOnly : Via := fun n => .error s!"no machine {n}"

/-- The transport's words for the machine of `s`, then `remote` and `op here --wire <version>`; `remote` is shell text
the far side's shell reads, as the transport passes it on. -/
def opPrefix (s : Config.Settings) : Except String (List String) :=
  s.transportArgv.map (· ++ [s.remote, "op", "here", "--wire", toString PROTOCOL])

/-- The argv of an op on a machine reached by `pre`: each op word quoted for the shell the transport hands it to. -/
def remoteArgv (pre args : List String) : List String := pre ++ args.map shquote

/-- What came back from a machine for an op: its exit code and stdout. The op's reply when its first line is this claim's
version; a refusal naming both versions when it is another; unreachable without one. -/
def readReply (code : Int) (out : String) : Except String Reply :=
  match out.splitOn "\n" with
  | first :: rest =>
    if first == opHeader then
      .ok { code := if code == 0 then 0 else if code == 2 then 2 else if code == 3 then 3 else 1, out := "\n".intercalate rest }
    else if first.startsWith "claim-op " then
      .error s!"claim there speaks {first}, this claim speaks {opHeader}"
    else .error s!"unreachable (no claim-op reply, exit {code})"
  | [] => .error s!"unreachable (no claim-op reply, exit {code})"

/-- An op on a machine (none: here): the op's reply, or why there is none. -/
def ask {m : Type → Type} [Monad m] (h : Host m) (via : Via) (mach : Option String) (args : List String) :
    m (Except String Reply) := do
  match mach with
  | none => return .ok (← runOp h args)
  | some n =>
    match via n with
    | .error e => return .error e
    | .ok pre =>
      match ← h.run (remoteArgv pre args) with
      | none => return .error s!"unreachable (the transport {(pre.headD "").quote} did not start)"
      | some (c, o) => return readReply c o

/-- An op on a machine (none: here) as a reply; a machine without one fails with exit 1, saying why. -/
def callReply {m : Type → Type} [Monad m] (h : Host m) (via : Via) (mach : Option String) (args : List String) : m Reply := do
  match ← ask h via mach args with
  | .ok r => return r
  | .error e => return { code := 1, err := s!"{mach.getD "here"}: {e}" }

/-- An op's stdout on a machine (none: here); none when it failed or did not answer, saying why on stderr. -/
def call {m : Type → Type} [Monad m] (h : Host m) (via : Via) (mach : Option String) (args : List String) :
    m (Option String) := do
  let r ← callReply h via mach args
  if r.code == 0 then return some r.out
  unless r.err.isEmpty do h.err s!"claim: {r.err}"
  return none

/-- Removes a claim and ticket (their absence is no error). -/
def release {m : Type → Type} [Monad m] (h : Host m) (via : Via) (mach : Option String) (id : String) : m Unit := do
  let r ← callReply h via mach ["drop", id]
  if r.code != 0 && r.code != 3 && !r.err.isEmpty then h.err s!"claim: {r.err}"

end Claims
