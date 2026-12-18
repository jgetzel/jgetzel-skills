import Claims.Json
import Claims.Types

/-! How a machine's `ls` is shown: the lines of `claim`, the wait lines of a request that waits, and the machine's JSON. -/

namespace Claims

/-- The busy cores no claim explains, one decimal (`outside` before the noise floor). -/
def Ls.unclaimed (l : Ls) : String :=
  let cc : Int := (l.claims.map (·.cores)).sum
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
def Claim.brief (c : Claim) (now : Int) : String :=
  s!"{c.who} ({c.cores} cores, " ++ match c.est with
    | none => s!"no estimate, {spanHM (now - c.start)})"
    | some e => s!"~{spanHM (c.start + e - now)} left)"

/-- A ticket's size in words. -/
def Ticket.what (q : Ticket) : String := q.cores.elim "whole machine" fun c => s!"{c} cores {gi q.mem_kb}G"

/-- What a waiting ticket that is not held waits on, in words, as if it were the head: the claims it waits for (by
name, those without an estimate as such, since nothing passes a head that waits on one), unclaimed use (with the
yield's time left once it runs), or memory. -/
def Ls.waitsOn (l : Ls) (now : Int) (q : Ticket) : String :=
  let m := l.model now
  let t := q.model
  let r : Admit.Req := ⟨q.id, q.cores, q.mem_kb, none⟩
  let noEst := l.claims.filter (·.est.isNone)
  let yieldIn := match q.since with
    | some s => s!", yields in {spanHM (s + Admit.YIELD - now)}"
    | none => if Admit.blockedOut m r then s!", yields in {spanHM Admit.YIELD}" else ""
  let unclaimed := s!"{l.unclaimed} cores unclaimed use{yieldIn}"
  let byClaims : Option String :=
    if l.claims.isEmpty then none else
    match q.cores with
    | some c => if c ≤ Admit.limC m - Admit.cc m then none else some ""
    | none => some ""
  let claimsPart : Option String := byClaims.map fun _ =>
    match Admit.shadow m t with
    | none => ", ".intercalate (noEst.map (·.brief now))
    | some τ =>
      let ending := l.claims.filter fun c => (c.est.map (fun e => max now (c.start + e))).any (· ≤ τ)
      ", ".intercalate (ending.map (·.brief now))
  let coresOut := match q.cores with
    | some c => c > Admit.freeC m && c ≤ Admit.limC m - Admit.cc m
    | none => l.claims.isEmpty && Admit.outside m > 0
  let memPart : Option String := match q.cores with
    | some _ => if q.mem_kb > Admit.freeM m then some s!"memory ({gi (max 0 (Admit.freeM m))}G free)" else none
    | none => none
  let parts := claimsPart.toList ++ (if coresOut then [unclaimed] else []) ++ memPart.toList
  if parts.isEmpty then (if Admit.fitsNow m r then "waits its turn" else "waits for room") else "waits on " ++ "; ".intercalate parts

/-- The wait line of the request whose ticket is `id`: what it, or the head before it, waits on; none when the ledger has
no such ticket. -/
def Ls.waitLine (l : Ls) (now : Int) (id : String) : Option String := do
  let q ← l.queue.find? (·.id == id)
  let m := l.model now
  let r : Admit.Req := ⟨q.id, q.cores, q.mem_kb, none⟩
  let held := l.whyHeld now q
  if !held.isEmpty then return s!"{q.what} {", ".intercalate held}; younger jobs go first"
  match Admit.head m r with
  | none => return s!"{q.what} {l.waitsOn now q}"
  | some h =>
    let n := (Admit.aheadOf m r).length
    let hq := (l.queue.find? (·.id == h.id)).getD q
    return s!"{q.what}, {n} ahead: {hq.who} ({hq.what}, {spanHM (now - hq.first)}) {l.waitsOn now hq}"

/-- A wait line with its numbers taken out: what `acquire` compares to say it again only when the reason changes. -/
def waitKey (s : String) : String := String.ofList (s.toList.filter fun c => !c.isDigit && c != '.')

/-- A claim's size in words: `the whole machine` for every core, else `4 cores 2.0G`. -/
def Ls.claimWhat (l : Ls) (c : Claim) : String :=
  if c.cores ≥ l.ncpu then "the whole machine" else s!"{c.cores} cores {gi c.mem_kb}G"

/-- What a machine's drain comes to at `now`: none when it is not draining; drained once no claim is left. -/
def Ls.drainWord (l : Ls) (now : Int) : Option String :=
  l.drain.map fun d =>
    if l.claims.isEmpty then "drained"
    else if now < d then s!"draining, deadline in {span (d - now)}"
    else "past its drain deadline, stopping its claims"

/-- The lines that show a machine. -/
def render (name : String) (l : Ls) (now : Int) : List String :=
  let cc := (l.claims.map (·.cores)).sum
  let cm := (l.claims.map (·.mem_kb)).sum
  let m := l.model now
  let resC := if l.res_cores > 0 then s!"{l.res_cores} reserved, " else ""
  let resM := if l.res_mem_kb > 0 then s!"{gi l.res_mem_kb}G reserved, " else ""
  let drain := (l.drainWord now).elim "" (· ++ ", ")
  if l.off && l.claims.isEmpty && l.queue.isEmpty then [s!"{name}: off" ++ (l.drainWord now).elim "" (s!" ({·})")] else
  [s!"{name}: {if l.off then "off, " else ""}{drain}{cc} of {Admit.limC m} cores claimed (cap {l.cap_cores} of {l.ncpu}, {resC}{fixed l.busy 1} busy), " ++
    s!"{gi cm} of {gi (Admit.limM m)}G claimed ({resM}{gi l.avail_kb}G available)"] ++
  l.claims.map (fun c => s!"  {c.who}   {c.cores} cores  {gi c.mem_kb}G  {span (now - c.start)}{c.est.elim "" fun e => s!" of ~{span e}"}  {c.cmd}") ++
  l.queue.map fun q =>
    s!"  waiting: {q.who} {q.what} {span (now - q.first)}" ++
      (match l.whyHeld now q with | [] => "" | w => ", " ++ ", ".intercalate w)

/-- The version of claim's JSON output, its `v`. -/
def JSON_VERSION : Int := 1

/-- A machine's `ls` as JSON, keys in alphabetical order; `now` is for `held`. -/
def Ls.json (l : Ls) (now : Int) : Json :=
  let m := l.model now
  Json.mkObj [("avail_kb", .int l.avail_kb), ("busy", .float l.busy), ("cap_cores", .int l.cap_cores),
    ("cap_mem_kb", .int l.cap_mem_kb),
    ("claims", .arr (l.claims.toArray.map fun c => Json.mkObj [("cmd", .str c.cmd), ("cores", .int c.cores),
      ("est_s", .intOrNull c.est), ("holder", .str c.holder), ("id", .str c.id), ("mem_kb", .int c.mem_kb),
      ("start", .int c.start), ("who", .str c.who)])),
    ("drain_deadline", .intOrNull l.drain), ("draining", .bool (l.drain.isSome && !l.claims.isEmpty)),
    ("limit_cores", .int (Admit.limC m)), ("limit_mem_kb", .int (Admit.limM m)),
    ("mem_enforced", match l.enforced with | some e => .bool e.on | none => .null), ("ncpu", .int l.ncpu), ("off", .bool l.off),
    ("queue", .arr (l.queue.toArray.map fun q => Json.mkObj [("cores", .int (q.cores.getD l.ncpu)),
      ("exclusive", .bool q.cores.isNone), ("first", .int q.first), ("held", .bool !(l.whyHeld now q).isEmpty),
      ("id", .str q.id), ("mem_kb", .int q.mem_kb), ("since", .intOrNull q.since), ("who", .str q.who)])),
    ("reserve_cores", .int l.res_cores), ("reserve_mem_kb", .int l.res_mem_kb), ("total_kb", .int l.total_kb)]

end Claims
