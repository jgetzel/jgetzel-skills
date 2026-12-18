import Claims.Remote
import Claims.View

/-! The claim loop of `claim run`: try each usable machine, wait for room, give up when nothing can ever
fit. -/

namespace Claims

/-- How long (s) every machine a sized request waits on must find it short of memory by unclaimed use (`Ls.memShort`)
before `acquire` lowers a defaulted size or refuses a given one (board #104). -/
def STEADY : Int := 120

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

/-- What the loop needs of its caller. `cands` are the machines asked for (none: here), `usable` those of them that are
connected; `stateOf` says why one is not. `prog` prefixes the messages and `capCmd` is the command whose `cap` and `on` change a machine's limits. -/
structure Ask where
  prog : String
  capCmd : String
  cands : List (Option String)
  usable : List (Option String)
  stateOf : Option String → String
  id : String
  /-- a count or `all` (the whole machine, alone; `mem_kb` is then ignored) -/
  cores : String
  mem_kb : Int
  /-- the expected wall time (s): what lets the request start before an older waiter -/
  est : Option Int := none
  who : String
  cmd : String
  /-- this process's pid, the holder of a claim here -/
  pid : Int
  pollMs : Nat
  /-- `cores` and `mem_kb` were asked for (`--cores`, `--mem`); a defaulted one is lowered to a cap it is over, and memory
  to what unclaimed use leaves (`short`) -/
  coresFixed : Bool := true
  memFixed : Bool := true
  steadyS : Int := STEADY
  /-- How often (s), at most, a waiting request reads its machines again (`acquire`'s `reread`). -/
  rereadS : Int := 60
  /-- How the named machines are reached. -/
  via : Via := Via.hereOnly

/-- Real idle cores of a machine: `ncpu - max busy claimed`, at least 0. -/
def idleCores (l : Ls) : Float :=
  let cc : Int := l.claims.foldl (fun s c => s + c.cores) 0
  let used := if l.busy > Float.ofInt cc then l.busy else Float.ofInt cc
  let x := Float.ofInt l.ncpu - used
  if x < 0 then 0 else x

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
  cores : String
  mem : Int
  first : Bool := true
  told : Option String := none
  lastWhy : Int := 0
  shortSince : Option Int := none
  lastRead : Int := 0

def nameOf (c : Option String) : String := c.getD "here"

/-- The machines by idle cores, and the line that says so; `reads` is each usable machine's `ls`. -/
def placing (a : Ask) (reads : List (Option String × Option Float)) : List (Option String) × String :=
  let ranked := rankByIdle reads
  let order := ranked.map (·.1)
  (order, s!"{a.prog}: placing: " ++ ", ".intercalate (a.usable.map fun c =>
    s!"{nameOf c} " ++ match ranked.lookup c with | some (some x) => s!"{fixed x 1} idle" | _ => "unreachable") ++
    s!" → {nameOf (order.headD none)}")

/-- A reread of the candidates: the machines that left (to release), the line that says who joined and left, and the loop
with the new candidates, waiting on the usable ones from now. -/
def Loop.rejoin (s : Loop) (cands usable : List (Option String)) (stateOf : Option String → String) :
    Loop × List (Option String) × Option String :=
  let left := s.order.filter (!usable.contains ·)
  let joined := usable.filter (!s.order.contains ·)
  let a := { s.a with cands, usable, stateOf }
  if left.isEmpty && joined.isEmpty then ({ s with a }, [], none) else
  let order := s.order.filter usable.contains ++ joined
  let says := joined.map (fun c => s!"{nameOf c} joined") ++
    left.map fun c => s!"{nameOf c} left ({if cands.contains c then stateOf c else "not in run.machines"})"
  ({ s with a, order, tried := s.tried ++ joined.filter (!s.tried.contains ·), told := none, shortSince := none }, left,
    some (s!"{a.prog}: " ++ "; ".intercalate says ++ ": waiting on " ++ ", ".intercalate (order.map nameOf)))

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
  let anyWait := seen.any fun (_, x) => match x with | .wait .. | .error _ => true | _ => false
  let s' := { s with first := false }
  if !anyWait && (s.first || !gone) then
    let capped := seen.findSome? fun (c, x) => match x, s.cores.toInt? with
      | .never capc capm, some n =>
        let n' := if a.coresFixed then n else min n capc
        let g' := if a.memFixed then s.mem else min s.mem capm
        if 1 ≤ n' && n' ≤ capc && g' ≤ capm && (n' != n || g' != s.mem) then some (c, capc, capm, n', g') else none
      | _, _ => none
    match capped with
    | some (c, x, y, n', g') =>
      .retry { s' with cores := toString n', mem := g', first := true }
        s!"{a.prog}: claiming {n'} cores, {gi g'}G, not {s.cores} cores, {gi s.mem}G: {nameOf c}'s cap is {x} cores, {gi y}G"
    | none =>
      .refuse (s!"{a.prog}: nothing can run this job: " ++ "; ".intercalate (a.cands.map fun c =>
        s!"{nameOf c}: " ++ match a.stateOf c, (seen.lookup c) with
          | "connected", some (.never x y) =>
            if a.cores == "all" then s!"the cap ({x} cores, {gi y}G) is below the whole machine"
            else s!"needs more than the cap ({x} cores, {gi y}G)"
          | "connected", some .off => "off"
          | "connected", _ => "unreachable"
          | s, _ => s) ++
        (if a.cores == "all" then s!". Ask for a count of cores, or lift the cap: `{a.capCmd} cap <machine> --cores all --mem all`."
         else s!". Lower --cores/--mem, or `{a.capCmd} cap`/`on`."))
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
    | .wait fc fm ah, some l => s!"{nameOf c}: " ++ ((l.bind (·.waitLine now a.id)).getD s!"{fc} cores, {gi fm}G free, {ah} ahead")
    | .error e, _ => s!"{nameOf c}: {e}; asking again"
    | _, _ => s!"{nameOf c}: no room"
  let rooms : List (Option Int) := rows.filterMap fun ((_, x), l) => match x, l with
    | .wait .., some l => some (if s.cores == "all" then none else l.bind fun l => if l.memShort s.mem then some (l.memRoom now) else none)
    | _, _ => none
  let room := if !rooms.isEmpty && rooms.all (·.isSome) then (rooms.filterMap id).max? else none
  let say (s : Loop) (tail : String) : Report :=
    let line := s!"{a.prog}: waiting for room: " ++ "; ".intercalate parts ++ tail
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
      .retry { s with mem := kb, shortSince := none, told := none }
        s!"{a.prog}: claiming {gi kb}G, not {gi s.mem}G: {why}, for {spanHM (now - since)}; the job may use more than it claims"
    | .refuse =>
      .refuse (s!"{a.prog}: nothing can run this job: it needs {gi s.mem}G, and {why}, for {spanHM (now - since)}" ++
        (if a.memFixed then ". Lower --mem." else s!", under the {gi MIN_LOWER}G it could be lowered to."))
/-- Claims on one of `a.usable` and waits for room (a machine whose reading failed is asked again, as one that waits): the machine, the cores and the memory granted, or none (after saying why)
when nothing can ever run it. The claims on the machines not chosen are released. A request no machine can ever fit does
not wait: a defaulted size over the cap is lowered to it, and a sized request short of memory by unclaimed use on every
machine it waits on for `steadyS` is lowered or refused (`short`), each with a stderr line; the wait line says which.
While it waits, `reread` gives the candidates, the usable ones and their states anew (none: as they were), at most every
`rereadS`: a machine that became usable is tried from then on (its ticket dated then), one no longer usable is dropped, and
every machine tried is released at the end. -/
def acquire {m : Type → Type} [Monad m] (h : Host m) (a : Ask)
    (reread : m (Option (List (Option String) × List (Option String) × (Option String → String))) := pure none) :
    m (Option (Option String × Int × Int)) := do
  let mut s : Loop := { a, order := a.usable, tried := a.usable, cores := a.cores, mem := a.mem_kb }
  let mut won : Option (Option String × Int × Int) := none
  if a.usable.length > 1 then
    let mut reads : List (Option String × Option Float) := []
    for c in a.usable do
      reads := reads ++ [(c, (parseLs ((← call h a.via c ["ls"]).getD "")).map idleCores)]
    let (order, say) := placing a reads
    s := { s with order }
    h.err say
  s := { s with lastRead := ← h.now }
  repeat
    if !s.first then
      let now ← h.now
      if now - s.lastRead ≥ s.a.rereadS then
        s := { s with lastRead := now }
        if let some (cands, usable, stateOf) ← reread then
          let (s', left, say) := s.rejoin cands usable stateOf
          s := s'
          for c in left do release h a.via c s.a.id
          if let some l := say then h.err l
    -- a listed machine not connected now is one that did not answer: no reason to give up
    let mut gone := !s.first && s.a.cands.any (!s.order.contains ·)
    let mut seen : List (Option String × Try) := []
    for c in s.order do
      if won.isSome then break
      let holder := if c.isNone then toString s.a.pid else "t"
      let r := parseTry ((← call h a.via c ["try", s.a.id, s.cores, toString s.mem, (s.a.est.elim "-" toString), holder,
        toString (ticketWait s.a.pollMs), s.a.who, s.a.cmd]).getD "")
      match r with
      | .ok n g => won := some (c, n, g)
      | .gone => gone := true
      | x => seen := seen ++ [(c, x)]
    if won.isSome then break
    match s.judge seen gone with
    | .retry s' say => s := s'; h.err say; continue
    | .refuse say =>
      for c in s.tried do release h a.via c s.a.id
      h.err say
      return none
    | .wait s' => s := s'
    let now ← h.now
    if s.due now then
      let mut reads : List (Option (Option Ls)) := []
      for (c, x) in seen do
        match x with
        | .wait .. => reads := reads ++ [some (parseLs ((← call h a.via c ["ls"]).getD ""))]
        | _ => reads := reads ++ [none]
      match s.report now seen reads with
      | .retry s' say => s := s'; h.err say; continue
      | .refuse say =>
        for c in s.tried do release h a.via c s.a.id
        h.err say
        return none
      | .line s' say => s := s'; if let some l := say then h.err l
    h.sleep s.a.pollMs
  let some (chosen, got, gotMem) := won | return none
  for c in s.tried do if c != chosen then release h a.via c s.a.id
  return some (chosen, got, gotMem)

/-- The environment of a job that holds `cs` cores and `mem_kb`, on top of `nixConfig` (NIX_CONFIG as it is). -/
def jobEnv (cs : String) (mem_kb : Int) (nixConfig : Option String) : List (String × String) :=
  [("SWARM_CORES", cs), ("SWARM_MEM_KB", toString mem_kb), ("MAKEFLAGS", "-j" ++ cs), ("CARGO_BUILD_JOBS", cs),
    ("NIX_BUILD_CORES", cs), ("NIX_CONFIG", (match nixConfig with | some x => x ++ "\n" | none => "") ++ s!"cores = {cs}\nmax-jobs = 1")]

end Claims
