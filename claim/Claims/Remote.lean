import Claims.Store
import Claims.Config
import Claims.Version

/-! Ledger ops on other machines: `claim op here --wire <version> …` run there through the configured transport. The far
side refuses another version before it reads the ledger; this side refuses a reply in another version. -/

namespace Claims
open Ledger (Op Out Reply)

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

/-- What came back from a machine for `op`: its exit code and stdout. The op's reply when its first line is this claim's
version; a refusal naming both versions when it is another; unreachable without one, or with an answer that does not
read. -/
def readReply (op : Op) (code : Int) (out : String) : Except String Reply :=
  match out.splitOn "\n" with
  | first :: rest =>
    if first == opHeader then
      if code != 0 then .ok { code := if code == 2 then 2 else if code == 3 then 3 else 1 }
      else match Out.ofText op ("\n".intercalate rest) with
        | some o => .ok { out := o }
        | none => .error "unreachable (its answer does not read)"
    else if first.startsWith "claim-op " then
      .error s!"claim there speaks {first}, this claim speaks {opHeader}"
    else .error s!"unreachable (no claim-op reply, exit {code})"
  | [] => .error s!"unreachable (no claim-op reply, exit {code})"

/-- The op `args` on a machine (none: here): the op's reply, or why there is none. Words that are no op are refused here,
before any machine is asked. -/
def ask {m : Type → Type} [Monad m] (h : Host m) (via : Via) (mach : Option String) (args : List String) :
    m (Except String Reply) := do
  match Op.parse args with
  | .error r => return .ok r
  | .ok op =>
    match mach with
    | none => return .ok (← runOp h op)
    | some n =>
      match via n with
      | .error e => return .error e
      | .ok pre =>
        match ← h.run (remoteArgv pre args) with
        | none => return .error s!"unreachable (the transport {(pre.headD "").quote} did not start)"
        | some (c, o) => return readReply op c o

/-- An op on a machine (none: here) as a reply; a machine without one fails with exit 1, saying why. -/
def callReply {m : Type → Type} [Monad m] (h : Host m) (via : Via) (mach : Option String) (args : List String) : m Reply := do
  match ← ask h via mach args with
  | .ok r => return r
  | .error e => return { code := 1, err := s!"{mach.getD "here"}: {e}" }

/-- An op's answer on a machine (none: here); none when it failed or did not answer, saying why on stderr. -/
def call {m : Type → Type} [Monad m] (h : Host m) (via : Via) (mach : Option String) (args : List String) :
    m (Option Out) := do
  let r ← callReply h via mach args
  if r.code == 0 then return some r.out
  unless r.err.isEmpty do h.err s!"claim: {r.err}"
  return none

/-- Removes a claim and ticket (their absence is no error). -/
def release {m : Type → Type} [Monad m] (h : Host m) (via : Via) (mach : Option String) (id : String) : m Unit := do
  let r ← callReply h via mach ["drop", id]
  if r.code != 0 && r.code != 3 && !r.err.isEmpty then h.err s!"claim: {r.err}"

end Claims
