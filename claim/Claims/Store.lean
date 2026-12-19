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

/-- Runs `op` on this machine's ledger; an `ls` says whether claimed memory is enforced here, and claimed cores, with `limit`
this machine's setting. -/
def runOp {m : Type → Type} [Monad m] (h : Host m) (limit : Bool) (op : Op) : m Reply := do
  let mut reading : Option Sample := none
  if op.reads then
    match ← sampled h with
    | .ok x => reading := some x
    | .error e => return (match op with | .try_ _ => { out := .undecided e } | _ => { code := 1, err := e })
  let s := reading
  let r ← h.store.withLock fun txt => do
    match Ledger.parse txt with
    | .error e => return (none, { code := 1, err := e })
    | .ok l =>
      let now ← h.now
      let procs ← h.procs.table (l.holderPids ++ op.pids).eraseDups
      let alive (x : Holder) : Bool := procs.all fun ps => ps.contains (x.pid, x.start)
      let (l', r) := op.apply (l.clean now alive) s now procs
      let t := l'.print
      return (if t == txt then none else some t, r)
  match r.out with
  | .ls l =>
    let caps ← h.caps
    let e : Enforcement := if !limit then .unlimited else if caps.systemdRun then .scope else .noScope
    return { r with out := .ls { l with enforced := some e, cores := some (limit && caps.systemdRun && caps.cpu) } }
  | _ => return r

/-- Runs the op `args` (`Ledger.Op.parse`) on this machine's ledger, as `runOp`. -/
def runArgs {m : Type → Type} [Monad m] (h : Host m) (args : List String) (limit := true) : m Reply :=
  match Op.parse args with
  | .ok op => runOp h limit op
  | .error r => pure r

end Claims
