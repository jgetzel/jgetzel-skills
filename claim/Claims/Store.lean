import Claims.Host
import Claims.Ledger

/-! The ledger ops on a `Host`: the machine read outside the lock (a failed reading tried again, then an error), then under
the lock the ledger read, cleaned of claims whose holders are gone and lapsed tickets, the op applied and the ledger
written back. -/

namespace Claims
open Ledger (Op Reply)

/-- The machine's reading, tried `tries` times 200 ms apart. -/
def sampled {m : Type → Type} [Monad m] (h : Host m) (tries : Nat := 3) : m (Except String Sample) := do
  let mut last := "no reading"
  for i in [0:tries] do
    match ← h.sample with
    | .ok s => return .ok s
    | .error e =>
      last := e
      if i + 1 < tries then h.sleep 200
  return .error s!"reading the machine failed {tries} times: {last}"

/-- Runs the op `args` (`Ledger.Op.parse`) on this machine's ledger. -/
def runOp {m : Type → Type} [Monad m] (h : Host m) (args : List String) : m Reply := do
  let op ← match Op.parse args with
    | .ok op => pure op
    | .error r => return r
  let mut reading : Option Sample := none
  if op.reads then
    match ← sampled h with
    | .ok x => reading := some x
    | .error e => return (match op with | .try_ _ => { out := s!"error {e}\n" } | _ => { code := 1, err := e })
  let s := reading
  h.store.withLock fun txt => do
    match Ledger.parse txt with
    | .error e => return (none, { code := 1, err := e })
    | .ok l =>
      let now ← h.now
      let procs ← h.procs (l.holderPids ++ op.pids).eraseDups
      let alive (x : Holder) : Bool := procs.all fun ps => ps.contains (x.pid, x.start)
      let (l', r) := op.apply (l.clean now alive) s now procs
      let t := l'.print
      return (if t == txt then none else some t, r)

/-- The argv that runs a ledger op on machine `mach`: `claim op here …` there, through `hc exec`. -/
def remoteArgv (mach : String) (args : List String) : List String :=
  ["hc", "exec", "--on", mach, "--timeout", "20", "claim", "op", "here"] ++ args

/-- Runs a ledger op on a machine (none: here). A machine that does not answer fails with exit 1. -/
def callReply {m : Type → Type} [Monad m] (h : Host m) (mach : Option String) (args : List String) : m Reply := do
  match mach with
  | none => runOp h args
  | some n =>
    match ← h.run (remoteArgv n args) with
    | none => return { code := 1, err := s!"{n}: hc did not start" }
    | some (c, o) => return { code := if c == 0 then 0 else if c == 2 then 2 else if c == 3 then 3 else 1, out := o }

/-- A ledger op's stdout on a machine (none: here); none when it failed (here, saying why on stderr) or did not answer. -/
def call {m : Type → Type} [Monad m] (h : Host m) (mach : Option String) (args : List String) : m (Option String) := do
  let r ← callReply h mach args
  if r.code == 0 then return some r.out
  unless r.err.isEmpty do h.err s!"claim: {r.err}"
  return none

/-- Removes a claim and ticket (their absence is no error). -/
def release {m : Type → Type} [Monad m] (h : Host m) (mach : Option String) (id : String) : m Unit :=
  discard <| call h mach ["drop", id]

end Claims
