import Claims.Ledger

/-! How a machine's `ls` is shown: what it comes to (the cap and the reservation as they apply, busy cores, a claim's
holders in one word), the lines of `claim`, the wait lines of a request that waits, and the machine's JSON. -/

namespace Claims
open Ledger (Claim Ticket)

/-- The cores claims may take: the cap, else the machine's. -/
def Ls.capCores (l : Ls) : Int := l.ledger.cap.1.getD l.sample.ncpu

/-- The memory (KiB) claims may take: the cap, else the machine's. -/
def Ls.capMem (l : Ls) : Int := l.ledger.cap.2.getD l.sample.total_kb

/-- The reserved cores, no more than the machine has. -/
def Ls.resCores (l : Ls) : Int := min l.ledger.res.1 l.sample.ncpu

/-- The reserved memory (KiB), no more than the machine has. -/
def Ls.resMem (l : Ls) : Int := min l.ledger.res.2 l.sample.total_kb

/-- The busy cores. -/
def Ls.busy (l : Ls) : Float := Float.ofInt l.sample.busy / 100

/-- The cores the live claims hold. -/
def Ls.claimedCores (l : Ls) : Int := (l.ledger.claims.map (·.cores)).sum

/-- The memory (KiB) the live claims hold. -/
def Ls.claimedMem (l : Ls) : Int := (l.ledger.claims.map (·.mem_kb)).sum

/-- A claim's holders in one word: `p<pid@start>` each, and `t<expires>`. -/
def Ledger.Claim.holderWord (c : Claim) : String :=
  let ws := c.holders.map (fun x => s!"p{x.pid}@{x.start}") ++ c.expires.toList.map (s!"t{·}")
  if ws.isEmpty then "-" else ",".intercalate ws

/-- The busy cores no claim explains, one decimal (`outside` before the noise floor). -/
def Ls.unclaimed (l : Ls) : String :=
  let cc : Int := (l.ledger.claims.map (·.cores)).sum
  fixed (if l.busy > Float.ofInt cc then l.busy - Float.ofInt cc else 0) 1

/-- Why a waiting ticket is held (the model's `held`), in words: none when it is not held. -/
def Ls.whyHeld (l : Ls) (now : Int) (q : Ticket) : List String :=
  let m := l.model now
  if !Admit.held m q.model then [] else
  if Admit.yielded m q.model then [s!"held: {l.unclaimed} cores unclaimed use"] else
  match q.cores with
  | some c =>
    if c > Admit.limC m || q.mem_kb > Admit.limM m then ["held by the reservation"] else ["held by unclaimed memory use"]
  | none =>
    let rs := (if m.res != (0, 0) then ["reserved"] else []) ++ (if Admit.whole m then [] else ["cap below the machine"])
    ["held: " ++ ", ".intercalate rs]

/-- A claim, for a wait line: `who (4 cores, no estimate, 2h10m)` or `who (4 cores, ~12m left)`. -/
def Ledger.Claim.brief (c : Claim) (now : Int) : String :=
  s!"{c.who} ({c.cores} cores, " ++ match c.est with
    | none => s!"no estimate, {spanHM (now - c.start)})"
    | some e => s!"~{spanHM (c.start + e - now)} left)"

/-- A ticket's size in words. -/
def Ledger.Ticket.what (q : Ticket) : String := q.cores.elim "whole machine" fun c => s!"{c} cores {gi q.mem_kb}G"

/-- What a waiting ticket that is not held waits on, in words, as if it were the head: the claims it waits for (by
name, those without an estimate as such, since nothing passes a head that waits on one), unclaimed use (with the
yield's time left once it runs), or memory. -/
def Ls.waitsOn (l : Ls) (now : Int) (q : Ticket) : String :=
  let m := l.model now
  let t := q.model
  let r : Admit.Req := { id := q.id, cores := q.cores, mem := q.mem_kb, est := none }
  let claims := l.ledger.claims
  let noEst := claims.filter (·.est.isNone)
  let yieldIn := match q.since with
    | some s => s!", yields in {spanHM (s + Admit.YIELD - now)}"
    | none => if Admit.blockedOut m r then s!", yields in {spanHM Admit.YIELD}" else ""
  let unclaimed := s!"{l.unclaimed} cores unclaimed use{yieldIn}"
  let byClaims : Option String :=
    if claims.isEmpty then none else
    match q.cores with
    | some c => if c ≤ Admit.limC m - Admit.cc m then none else some ""
    | none => some ""
  let claimsPart : Option String := byClaims.map fun _ =>
    match Admit.shadow m t with
    | none => ", ".intercalate (noEst.map (·.brief now))
    | some τ =>
      let ending := claims.filter fun c => (c.est.map (fun e => max now (c.start + e))).any (· ≤ τ)
      ", ".intercalate (ending.map (·.brief now))
  let coresOut := match q.cores with
    | some c => c > Admit.freeC m && c ≤ Admit.limC m - Admit.cc m
    | none => claims.isEmpty && Admit.outside m > 0
  let memPart : Option String := match q.cores with
    | some _ => if q.mem_kb > Admit.freeM m then some s!"memory ({gi (max 0 (Admit.freeM m))}G free)" else none
    | none => none
  let parts := claimsPart.toList ++ (if coresOut then [unclaimed] else []) ++ memPart.toList
  if parts.isEmpty then (if Admit.fitsNow m r then "waits its turn" else "waits for room") else "waits on " ++ "; ".intercalate parts

/-- The wait line of the request whose ticket is `id`: what it, or the head before it, waits on; none when the ledger has
no such ticket. -/
def Ls.waitLine (l : Ls) (now : Int) (id : String) : Option String := do
  let q ← l.ledger.tickets.find? (·.id == id)
  let m := l.model now
  let r : Admit.Req := { id := q.id, cores := q.cores, mem := q.mem_kb, est := none }
  let held := l.whyHeld now q
  if !held.isEmpty then return s!"{q.what} {", ".intercalate held}; younger jobs go first"
  match Admit.head m r with
  | none => return s!"{q.what} {l.waitsOn now q}"
  | some h =>
    let n := (Admit.aheadOf m r).length
    let hq := (l.ledger.tickets.find? (·.id == h.id)).getD q
    return s!"{q.what}, {n} ahead: {hq.who} ({hq.what}, {spanHM (now - hq.first)}) {l.waitsOn now hq}"

/-- A wait line with its numbers taken out: what `acquire` compares to say it again only when the reason changes. -/
def waitKey (s : String) : String := String.ofList (s.toList.filter fun c => !c.isDigit && c != '.')

/-- What a machine's drain comes to at `now`: none when it is not draining; drained once no claim is left. -/
def Ls.drainWord (l : Ls) (now : Int) : Option String :=
  l.ledger.drain.map fun d =>
    if l.ledger.claims.isEmpty then "drained"
    else if now < d then s!"draining, deadline in {span (d - now)}"
    else "past its drain deadline, stopping its claims"

/-- The lines that show a machine. -/
def render (name : String) (l : Ls) (now : Int) : List String :=
  let claims := l.ledger.claims
  let cc := l.claimedCores
  let cm := l.claimedMem
  let m := l.model now
  let off := l.ledger.off
  let resC := if l.resCores > 0 then s!"{l.resCores} reserved, " else ""
  let resM := if l.resMem > 0 then s!"{gi l.resMem}G reserved, " else ""
  let drain := (l.drainWord now).elim "" (· ++ ", ")
  if off && claims.isEmpty && l.ledger.tickets.isEmpty then [s!"{name}: off" ++ (l.drainWord now).elim "" (s!" ({·})")] else
  [s!"{name}: {if off then "off, " else ""}{drain}{cc} of {Admit.limC m} cores claimed (cap {l.capCores} of {l.sample.ncpu}, {resC}{fixed l.busy 1} busy), " ++
    s!"{gi cm} of {gi (Admit.limM m)}G claimed ({resM}{gi l.sample.avail_kb}G available)"] ++
  claims.map (fun c => s!"  {c.who}   {c.cores} cores  {gi c.mem_kb}G  {span (now - c.start)}{c.est.elim "" fun e => s!" of ~{span e}"}  {c.cmd}") ++
  l.ledger.tickets.map fun q =>
    s!"  waiting: {q.who} {q.what} {span (now - q.first)}" ++
      (match l.whyHeld now q with | [] => "" | w => ", " ++ ", ".intercalate w)

/-- A machine that answered as `show --json` gives it: its name, the state `up`, then its figures in alphabetical order
(`enforcement` and `cores_enforced` null from a machine that does not say); `now` is for `held`. -/
def Ls.json (l : Ls) (name : String) (now : Int) : Json :=
  let m := l.model now
  let claims := l.ledger.claims
  Json.mkObj [("name", .str name), ("state", .str "up"), ("avail_kb", .int l.sample.avail_kb), ("busy", .float l.busy),
    ("cap_cores", .int l.capCores), ("cap_mem_kb", .int l.capMem), ("claimed_cores", .int l.claimedCores),
    ("claimed_mem_kb", .int l.claimedMem),
    ("claims", .arr (claims.toArray.map fun c => Json.mkObj [("cmd", .str c.cmd), ("cores", .int c.cores),
      ("est_s", .intOrNull c.est), ("holder", .str c.holderWord), ("id", .str c.id), ("mem_kb", .int c.mem_kb),
      ("start", .int c.start), ("who", .str c.who)])),
    ("cores_enforced", l.cores.elim .null .bool), ("drain_deadline", .intOrNull l.ledger.drain),
    ("draining", .bool (l.ledger.drain.isSome && !claims.isEmpty)),
    ("enforcement", l.enforced.elim .null (.str ·.word)), ("limit_cores", .int (Admit.limC m)),
    ("limit_mem_kb", .int (Admit.limM m)), ("ncpu", .int l.sample.ncpu), ("off", .bool l.ledger.off),
    ("queue", .arr (l.ledger.tickets.toArray.map fun q => Json.mkObj [("cores", .int (q.cores.getD l.sample.ncpu)),
      ("exclusive", .bool q.cores.isNone), ("first", .int q.first), ("held", .bool !(l.whyHeld now q).isEmpty),
      ("id", .str q.id), ("mem_kb", .int q.mem_kb), ("since", .intOrNull q.since), ("who", .str q.who)])),
    ("reserve_cores", .int l.resCores), ("reserve_mem_kb", .int l.resMem), ("total_kb", .int l.sample.total_kb)]

end Claims
