import Lean.Data.Json
import Claims.Types

/-! How a machine's `ls` is shown: the lines of `claim`, the wait lines of a request that waits, and the machine's JSON. -/

namespace Claims
open Lean (Json)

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

/-- The lines that show a machine. -/
def render (name : String) (l : Ls) (now : Int) : List String :=
  let cc := (l.claims.map (·.cores)).sum
  let cm := (l.claims.map (·.mem_kb)).sum
  let m := l.model now
  let resC := if l.res_cores > 0 then s!"{l.res_cores} reserved, " else ""
  let resM := if l.res_mem_kb > 0 then s!"{gi l.res_mem_kb}G reserved, " else ""
  if l.off && l.claims.isEmpty && l.queue.isEmpty && l.notes.isEmpty then [s!"{name}: off"] else
  [s!"{name}: {if l.off then "off, " else ""}{cc} of {Admit.limC m} cores claimed (cap {l.cap_cores} of {l.ncpu}, {resC}{fixed l.busy 1} busy), " ++
    s!"{gi cm} of {gi (Admit.limM m)}G claimed ({resM}{gi l.avail_kb}G available)"] ++
  l.claims.map (fun c => s!"  {c.who}   {c.cores} cores  {gi c.mem_kb}G  {span (now - c.start)}{c.est.elim "" fun e => s!" of ~{span e}"}  {c.cmd}") ++
  (l.queue.map fun q =>
    s!"  waiting: {q.who} {q.what} {span (now - q.first)}" ++
      (match l.whyHeld now q with | [] => "" | w => ", " ++ ", ".intercalate w)) ++
  l.notes.map fun n =>
    s!"  queued: {n.who} {n.cmd} (owner {n.owner}){n.est.elim "" fun e => s!" ~{span e}"}, since {span (now - n.since)}"

/-- An integer as JSON. -/
def jint (i : Int) : Json := .num (Lean.JsonNumber.fromInt i)

/-- A float as JSON: an integral one as the integer, as cjson's `%.16g` prints it. -/
def jfloat (f : Float) : Json :=
  if f == f.floor && f.abs < 1e15 then jint f.toInt64.toInt else Lean.toJson f

/-- A machine's `ls` as JSON; `now` is for `held`. -/
def Ls.json (l : Ls) (now : Int) : Json :=
  let m := l.model now
  Json.mkObj [("ncpu", jint l.ncpu), ("busy", jfloat l.busy), ("total_kb", jint l.total_kb), ("avail_kb", jint l.avail_kb),
    ("cap_cores", jint l.cap_cores), ("cap_mem_kb", jint l.cap_mem_kb), ("off", .bool l.off),
    ("reserve_cores", jint l.res_cores), ("reserve_mem_kb", jint l.res_mem_kb),
    ("limit_cores", jint (Admit.limC m)), ("limit_mem_kb", jint (Admit.limM m)),
    ("claims", .arr (l.claims.toArray.map fun c => Json.mkObj [("id", .str c.id), ("cores", jint c.cores), ("mem_kb", jint c.mem_kb),
      ("holder", .str c.holder), ("start", jint c.start), ("est_s", c.est.elim .null jint), ("who", .str c.who), ("cmd", .str c.cmd)])),
    ("queue", .arr (l.queue.toArray.map fun q => Json.mkObj [("id", .str q.id), ("first", jint q.first), ("cores", jint (q.cores.getD l.ncpu)),
      ("mem_kb", jint q.mem_kb), ("who", .str q.who), ("exclusive", .bool q.cores.isNone),
      ("held", .bool !(l.whyHeld now q).isEmpty), ("since", q.since.elim .null jint)])),
    ("queued", .arr (l.notes.toArray.map fun n => Json.mkObj [("since", jint n.since), ("est_s", n.est.elim .null jint),
      ("who", .str n.who), ("owner", .str n.owner), ("cmd", .str n.cmd)]))]

end Claims
