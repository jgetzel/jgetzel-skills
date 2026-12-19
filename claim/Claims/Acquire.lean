import Claims.Remote
import Claims.View

/-! The claim loop of `claim run`: try each machine, wait for room, give up when nothing can ever
fit. -/

namespace Claims

/-- The least memory (KiB) `acquire` lowers a defaulted size to: 1 GiB. -/
def MIN_LOWER : Int := 1048576

/-- What `acquire` does with a sized request short of memory by unclaimed use on every machine it waits on, after `held`
of `steady` seconds, with `room` the most any of them could give it: wait `left` seconds more, lower a defaulted size
(`fixed` false) to nine tenths of the room (available memory moves) when that is at least `MIN_LOWER`, or refuse. -/
inductive Short | wait (left : Int) | lower (memKb : Int) | refuse
  deriving BEq, Repr

def short (fixed : Bool) (room held steady : Int) : Short :=
  if held < steady then .wait (steady - held)
  else if fixed || room * 9 / 10 < MIN_LOWER then .refuse
  else .lower (room * 9 / 10)

/-- How long (s) a waiting request's ticket keeps its place without another try: three polls, at least a minute. -/
def ticketWait (pollMs : Nat) : Int := max 60 (3 * ((pollMs + 999) / 1000 : Nat))

/-- What a machine answered a try: the rule's answer, or that it could not decide now (asking again may). -/
inductive Try
  | answer (a : Admit.Answer)
  | error (why : String)
  deriving BEq, Repr

/-- What the loop needs of its caller. `cands` are the machines asked for (none: here). -/
structure Ask where
  cands : List (Option String)
  id : String
  size : Admit.Size
  /-- the expected wall time (s): what lets the request start before an older waiter -/
  est : Option Int := none
  who : String
  cmd : String
  /-- this process's pid, the holder of a claim here -/
  pid : Int
  pollMs : Nat
  /-- the size's cores and memory were asked for (`--cores`, `--mem`); a defaulted one is lowered to a cap it is over, and memory
  to what unclaimed use leaves (`short`) -/
  coresFixed : Bool := true
  memFixed : Bool := true
  /-- how long (s) every machine a sized request waits on must find it short of memory by unclaimed use (`Ls.memShort`)
  before `acquire` lowers a defaulted size or refuses a given one -/
  steadyS : Int
  /-- some: every claim is timed for this many seconds, here too, with no process holding it -/
  ttl : Option Int := none
  /-- How the named machines are reached. -/
  via : Via := Via.hereOnly

/-- Real idle cores of a machine: `ncpu - max busy claimed`, at least 0. -/
def idleCores (l : Ls) : Float :=
  let cc : Int := l.ledger.claims.foldl (fun s c => s + c.cores) 0
  let used := if l.busy > Float.ofInt cc then l.busy else Float.ofInt cc
  let x := Float.ofInt l.sample.ncpu - used
  if x < 0 then 0 else x

/-- A sized request of `mem` KiB is short of memory by unclaimed use: more than is available plus what every live claim
holds, so no claim ending lets it in. -/
def Ls.memShort (l : Ls) (mem : Int) : Bool := mem > l.sample.avail_kb + l.claimedMem

/-- The most memory (KiB) a sized request could hold with every live claim ended (`Admit.freeM + Admit.cm`). -/
def Ls.memRoom (l : Ls) (now : Int) : Int := let m := l.model now; Admit.freeM m + Admit.cm m

/-- `us` by real idle cores, most first; a tie keeps the order given (here first), a machine that did not answer goes last. -/
def rankByIdle (xs : List (Option String × Option Float)) : List (Option String × Option Float) :=
  xs.mergeSort fun a b => match a.2, b.2 with
    | some x, some y => x >= y
    | some _, none => true
    | none, some _ => false
    | none, none => true

/-- What the loop knows between rounds: the request (its candidates as they stand now), the machines it asks in order and
those it has asked (to release), the size it asks for, and what it has said and when. -/
structure Loop where
  a : Ask
  order : List (Option String)
  tried : List (Option String)
  size : Admit.Size
  first : Bool := true
  told : Option String := none
  lastWhy : Int := 0
  shortSince : Option Int := none

def nameOf (c : Option String) : String := c.getD "here"

/-- The machines by idle cores, and the line that says so; `reads` is each machine's `ls`. -/
def placing (a : Ask) (reads : List (Option String × Option Float)) : List (Option String) × String :=
  let ranked := rankByIdle reads
  let order := ranked.map (·.1)
  (order, s!"claim: placing: " ++ ", ".intercalate (a.cands.map fun c =>
    s!"{nameOf c} " ++ match ranked.lookup c with | some (some x) => s!"{fixed x 1} idle" | _ => "unreachable") ++
    s!" → {nameOf (order.headD none)}")

/-- What a round of answers comes to: `retry` asks again at once with a smaller size (and says so), `refuse` gives up
(and says why), `wait` goes on. -/
inductive Verdict
  | retry (s : Loop) (say : String)
  | refuse (say : String)
  | wait (s : Loop)

/-- A round in which no machine granted: `seen` the answers, `gone` a machine did not answer. Nothing that waits and nothing
that was missing: a defaulted size over a cap is lowered to it, else nothing can run the job. -/
def Loop.judge (s : Loop) (seen : List (Option String × Try)) (gone : Bool) : Verdict :=
  let a := s.a
  let anyWait := seen.any fun (_, x) => match x with | .answer (.wait ..) | .error _ => true | _ => false
  let s' := { s with first := false }
  if !anyWait && (s.first || !gone) then
    let capped := seen.findSome? fun (c, x) => match x, s.size.cores with
      | .answer (.never capc capm), some n =>
        let n' := if a.coresFixed then n else min n capc
        let g' := if a.memFixed then s.size.mem else min s.size.mem capm
        if 1 ≤ n' && n' ≤ capc && g' ≤ capm && (n' != n || g' != s.size.mem) then some (c, capc, capm, n, n', g') else none
      | _, _ => none
    match capped with
    | some (c, x, y, n, n', g') =>
      .retry { s' with size := ⟨some n', g'⟩, first := true }
        s!"claim: claiming {n'} cores, {gi g'}G, not {n} cores, {gi s.size.mem}G: {nameOf c}'s cap is {x} cores, {gi y}G"
    | none =>
      .refuse (s!"claim: nothing can run this job: " ++ "; ".intercalate (a.cands.map fun c =>
        s!"{nameOf c}: " ++ match seen.lookup c with
          | some (.answer (.never x y)) =>
            if a.size.cores.isNone then s!"the cap ({x} cores, {gi y}G) is below the whole machine"
            else s!"needs more than the cap ({x} cores, {gi y}G)"
          | some (.answer .off) => "off"
          | _ => "unreachable") ++
        (if a.size.cores.isNone then s!". Ask for a count of cores, or lift the cap: `claim cap <machine> --cores all --mem all`."
         else s!". Lower --cores/--mem, or `claim cap`/`on`."))
  else .wait s'

/-- Whether the wait line is due: none said yet, or the last one a minute ago. -/
def Loop.due (s : Loop) (now : Int) : Bool := s.told.isNone || now - s.lastWhy ≥ 60

/-- What a waiting round reports at `now`, given the `ls` of each machine that answered `wait` (none for one that did not):
the wait line (none when it is the one already said, up to its numbers), or a size lowered or refused for want of memory
that unclaimed use keeps (`short`). -/
inductive Report
  | retry (s : Loop) (say : String)
  | refuse (say : String)
  | line (s : Loop) (say : Option String)

def Loop.report (s : Loop) (now : Int) (seen : List (Option String × Try)) (reads : List (Option (Option Ls))) : Report :=
  let a := s.a
  let s := { s with lastWhy := now }
  let rows := seen.zip reads
  let parts := rows.map fun ((c, x), l) => match x, l with
    | .answer (.wait fc fm ah), some l => s!"{nameOf c}: " ++ ((l.bind (·.waitLine now a.id)).getD s!"{fc} cores, {gi fm}G free, {ah} ahead")
    | .error e, _ => s!"{nameOf c}: {e}; asking again"
    | _, _ => s!"{nameOf c}: no room"
  let rooms : List (Option Int) := rows.filterMap fun ((_, x), l) => match x, l with
    | .answer (.wait ..), some l => some (if s.size.cores.isNone then none else l.bind fun l => if l.memShort s.size.mem then some (l.memRoom now) else none)
    | _, _ => none
  let room := if !rooms.isEmpty && rooms.all (·.isSome) then (rooms.filterMap id).max? else none
  let say (s : Loop) (tail : String) : Report :=
    let line := s!"claim: waiting for room: " ++ "; ".intercalate parts ++ tail
    if s.told.map waitKey != some (waitKey line) then .line { s with told := some line } (some line) else .line s none
  match room with
  | none => say { s with shortSince := none } ""
  | some room =>
    let since := s.shortSince.getD now
    let s := { s with shortSince := some since }
    let why := s!"unclaimed use leaves at most {gi room}G with every claim ended"
    match short a.memFixed room (now - since) a.steadyS with
    | .wait left =>
      let act := (match short a.memFixed room a.steadyS a.steadyS with | .lower kb => s!"lowered to {gi kb}G" | _ => "refused")
      say s (s!"; {why}: {act} in {spanHM left}" ++ (if a.memFixed then " (--mem was given)" else ""))
    | .lower kb =>
      .retry { s with size := { s.size with mem := kb }, shortSince := none, told := none }
        s!"claim: claiming {gi kb}G, not {gi s.size.mem}G: {why}, for {spanHM (now - since)}"
    | .refuse =>
      .refuse (s!"claim: nothing can run this job: it needs {gi s.size.mem}G, and {why}, for {spanHM (now - since)}" ++
        (if a.memFixed then ". Lower --mem." else s!", under the {gi MIN_LOWER}G it could be lowered to."))
/-- The machines of `a` in the order they are asked: by idle cores when there are several, said on stderr, a machine that
does not answer as unreachable (its error is said by the try that follows). -/
def rank {m : Type → Type} [Monad m] (h : Host m) (a : Ask) : m (List (Option String)) := do
  if a.cands.length ≤ 1 then return a.cands
  let mut reads : List (Option String × Option Float) := []
  for c in a.cands do
    let r ← callReply h a.via c ["ls"]
    reads := reads ++ [(c, match r.code, r.out with | 0, .ls l => some (idleCores l) | _, _ => none)]
  let (order, say) := placing a reads
  h.err say
  return order

/-- The holder word a try on machine `c` carries: a claim timed for `a.ttl` when it has one, else this process here and
the default time elsewhere. -/
def Ask.holder (a : Ask) (c : Option String) : String :=
  match a.ttl with
  | some t => s!"t{t}"
  | none => if c.isNone then toString a.pid else "t"

/-- One try of `size` on each machine of `order` until one grants: the grant, the other answers, and the machines that
did not answer (each saying why on stderr). -/
def attempt {m : Type → Type} [Monad m] (h : Host m) (a : Ask) (order : List (Option String)) (size : Admit.Size) :
    m (Option (Option String × Int × Int) × List (Option String × Try) × List (Option String)) := do
  let mut seen : List (Option String × Try) := []
  let mut gone := []
  for c in order do
    match ← call h a.via c ["try", a.id, size.cores.elim "all" toString, toString size.mem, (a.est.elim "-" toString), a.holder c,
      toString (ticketWait a.pollMs), a.who, a.cmd] with
    | some (.answer (.ok n g)) => return (some (c, n, g), seen, gone)
    | some (.answer x) => seen := seen ++ [(c, .answer x)]
    | some (.undecided why) => seen := seen ++ [(c, .error why)]
    | _ => gone := gone ++ [c]
  return (none, seen, gone)

/-- What one round of tries came to: granted on a machine, waiting on some, never fitting, every machine off, or no
machine answering. -/
inductive Once
  | granted (mach : Option String) (cores mem : Int)
  | waiting (on : List (Option String))
  | never
  | off
  | unreachable
  deriving BEq, Repr

/-- One round of tries, as `claim take --no-wait` makes it: a grant releases the tickets the request left on the machines
tried before it; a waiting request keeps its tickets. -/
def once {m : Type → Type} [Monad m] (h : Host m) (a : Ask) : m Once := do
  let order ← rank h a
  let (won, seen, _) ← attempt h a order a.size
  if let some (c, n, g) := won then
    for (o, _) in seen do release h a.via o a.id
    return .granted c n g
  let waits := seen.filterMap fun (c, x) => match x with | .answer (.wait ..) | .error _ => some c | _ => none
  if !waits.isEmpty then return .waiting waits
  if seen.isEmpty then return .unreachable
  if seen.all (·.2 == .answer .off) then return .off
  return .never

/-- Claims on one of `a.cands` and waits for room (a machine whose reading failed is asked again, as one that waits): the machine, the cores and the memory granted, or none (after saying why)
when nothing can ever run it. The claims on the machines not chosen are released, but on a machine that did not answer the
last try, whose error is said already. A request no machine can ever fit does
not wait: a defaulted size over the cap is lowered to it, and a sized request short of memory by unclaimed use on every
machine it waits on for `steadyS` is lowered or refused (`short`), each with a stderr line; the wait line says which. -/
def acquire {m : Type → Type} [Monad m] (h : Host m) (a : Ask) : m (Option (Option String × Int × Int)) := do
  let mut s : Loop := { a, order := ← rank h a, tried := a.cands, size := a.size }
  let mut won : Option (Option String × Int × Int) := none
  let mut gone : List (Option String) := []
  repeat
    let (w, seen, g) ← attempt h s.a s.order s.size
    won := w
    gone := g
    if won.isSome then break
    match s.judge seen !gone.isEmpty with
    | .retry s' say => s := s'; h.err say; continue
    | .refuse say =>
      for c in s.tried do if !gone.contains c then release h a.via c s.a.id
      h.err say
      return none
    | .wait s' => s := s'
    let now ← h.now
    if s.due now then
      let mut reads : List (Option (Option Ls)) := []
      for (c, x) in seen do
        match x with
        | .answer (.wait ..) => reads := reads ++ [some (match ← call h a.via c ["ls"] with | some (.ls l) => some l | _ => none)]
        | _ => reads := reads ++ [none]
      match s.report now seen reads with
      | .retry s' say => s := s'; h.err say; continue
      | .refuse say =>
        for c in s.tried do if !gone.contains c then release h a.via c s.a.id
        h.err say
        return none
      | .line s' say => s := s'; if let some l := say then h.err l
    h.sleep s.a.pollMs
  let some (chosen, got, gotMem) := won | return none
  for c in s.tried do if c != chosen && !gone.contains c then release h a.via c s.a.id
  return some (chosen, got, gotMem)

end Claims
