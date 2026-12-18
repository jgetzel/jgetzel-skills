/-! The admission rule: what `try` decides, as pure definitions over the machine and ledger as the store reads them under
its lock. `Ledger.admit` answers with `decide` and leaves the ledger `after` describes; ClaimTests/Spec.lean checks the
store against these definitions on generated cases. -/

namespace Claims.Admit

/-- A live claim: its size, its start, its estimate (none: unknown, and every old line). -/
structure Claim where
  cores : Int
  mem : Int
  start : Int
  est : Option Int

/-- A live ticket; `cores` none: exclusive (`all`). `since`: when its own `try` first found it blocked only by
unclaimed use (`blockedOut`), none otherwise and on every old line. -/
structure Ticket where
  id : String
  first : Int
  cores : Option Int
  mem : Int
  since : Option Int

/-- The machine and its ledger as `try` reads them under the lock, after `clean`. -/
structure Machine where
  ncpu : Int
  total : Int
  busy : Int                         -- hundredths of a core
  avail : Int                        -- KiB
  cap : Option Int × Option Int      -- the cap file; none: `-`, or no file
  res : Int × Int                    -- the reserve file; (0, 0): none
  off : Bool
  now : Int
  claims : List Claim
  tickets : List Ticket              -- every live ticket, the requester's own included

/-- What a request asks for: `cores` cores and `mem` KiB, or with `cores` none the whole machine alone (exclusive, `all`),
which carries no memory of its own. -/
structure Size where
  cores : Option Int
  mem : Int
  deriving BEq, Repr

/-- The whole machine, alone. -/
def Size.whole : Size := ⟨none, 0⟩

/-- `cores` (none: exclusive) and `mem`, the memory dropped from an exclusive size. -/
def Size.of (cores : Option Int) (mem : Int) : Size := ⟨cores, if cores.isSome then mem else 0⟩

/-- A request of a size. -/
structure Req extends Size where
  id : String
  est : Option Int
  deriving BEq, Repr

inductive Answer
  | ok (cores mem : Int) | wait (fc fm ahead : Int) | never (capc capm : Int) | off
  deriving BEq, Repr

/-- The room sized jobs may take of `size`: the cap, less the reservation clamped to the machine. -/
def lim (cap size res : Int) : Int := min cap (size - min size (max 0 res))

def capC (m : Machine) : Int := m.cap.1.getD m.ncpu
def capM (m : Machine) : Int := m.cap.2.getD m.total
def limC (m : Machine) : Int := lim (capC m) m.ncpu m.res.1
def limM (m : Machine) : Int := lim (capM m) m.total m.res.2
def cc (m : Machine) : Int := (m.claims.map (·.cores)).sum
def cm (m : Machine) : Int := (m.claims.map (·.mem)).sum
def outside (m : Machine) : Int := max 0 ((m.busy - 100 * cc m + 50).tdiv 100 - max 1 (m.ncpu / 8))
def freeC (m : Machine) : Int := min (limC m - cc m) (m.ncpu - cc m - outside m)
def freeM (m : Machine) : Int := min (limM m - cm m) m.avail

/-- No cap below the whole machine. -/
def whole (m : Machine) : Bool := capC m ≥ m.ncpu && capM m ≥ m.total
/-- Nothing but claims keeps an exclusive job off: no reservation, no unclaimed use past the noise floor. -/
def quiet (m : Machine) : Bool := m.res == (0, 0) && outside m == 0

/-- How long (s) a ticket blocked only by unclaimed use keeps its place before it yields: our default, not the
user's rule. -/
def YIELD : Int := 600

/-- It has been blocked only by unclaimed use for `YIELD` seconds. -/
def yielded (m : Machine) (t : Ticket) : Bool := t.since.any (· + YIELD ≤ m.now)

/-- Held: neither ahead of anyone nor head (the Slurm-style rule). Only what the user set, what
can never fit, and the yield hold a ticket; unclaimed cores (`outside`) do not. A sized ticket: more cores than the cap less
the reservation (`limC`), or more memory than it could have with every live claim ended (`freeM m + cm m = min (limM m)
(avail + cm m)`: the cap, the reservation or low available memory, the 2026-11-15 rule kept for memory). An exclusive
one: the reservation or a cap below the machine. Either, once it has yielded. -/
def held (m : Machine) (t : Ticket) : Bool := yielded m t || match t.cores with
  | some c => c > limC m || t.mem > freeM m + cm m
  | none => !whole m || m.res != (0, 0)

/-- (first, id) order; String's `<` is bytewise on these ids, as LC_ALL=C. The one place the queue order is set. -/
def before (a b : Int × String) : Bool := a.1 < b.1 || (a.1 == b.1 && decide (a.2 < b.2))
def first (m : Machine) (r : Req) : Int := ((m.tickets.find? (·.id == r.id)).map (·.first)).getD m.now
def aheadOf (m : Machine) (r : Req) : List Ticket :=
  m.tickets.filter fun t => t.id != r.id && !held m t && before (t.first, t.id) (first m r, r.id)
def head (m : Machine) (r : Req) : Option Ticket :=
  (aheadOf m r).foldl (fun a t => match a with
    | none => some t
    | some h => if before (t.first, t.id) (h.first, h.id) then some t else some h) none

def endOf (m : Machine) (c : Claim) : Option Int := c.est.map fun e => max m.now (c.start + e)
def events (m : Machine) : List Int := m.now :: m.claims.filterMap (endOf m)
def released (m : Machine) (τ : Int) : Int × Int :=
  let g := m.claims.filter fun c => (endOf m c).any (· ≤ τ)
  ((g.map (·.cores)).sum, (g.map (·.mem)).sum)
/-- The head fits at `τ` by the claims alone: cores from the cap less the reservation and the claims still live at `τ`, with no
unclaimed use (it reserves its place against claims, not against unclaimed use); memory as available. -/
def fitsAt (m : Machine) (h : Ticket) (τ : Int) : Bool := match h.cores with
  | some c => c ≤ limC m - cc m + (released m τ).1 && h.mem ≤ freeM m + (released m τ).2
  | none => m.claims.all fun c => (endOf m c).any (· ≤ τ)
/-- The head's estimated start. -/
def shadow (m : Machine) (h : Ticket) : Option Int := ((events m).filter (fitsAt m h)).min?

def tooBig (m : Machine) (r : Req) : Bool := match r.cores with
  | some c => c > capC m || r.mem > capM m
  | none => !whole m
def fitsNow (m : Machine) (r : Req) : Bool := match r.cores with
  | some c => c ≤ freeC m && r.mem ≤ freeM m
  | none => m.claims.isEmpty && quiet m
/-- It would start now on the claims alone, and does not on the machine as measured: no live claim, nothing the user set in
its way, and unclaimed cores keep it out. The clock of the yield (`sinceOf`). -/
def blockedOut (m : Machine) (r : Req) : Bool := m.claims.isEmpty && !fitsNow m r && match r.cores with
  | some c => c ≤ limC m && r.mem ≤ freeM m
  | none => m.res == (0, 0)

/-- The requester's own ticket's `since`. -/
def ownSince (m : Machine) (r : Req) : Option Int := (m.tickets.find? (·.id == r.id)).bind (·.since)

/-- The `since` a wait writes: kept from its ticket while it is still blocked only by unclaimed use, else now; none
otherwise. -/
def sinceOf (m : Machine) (r : Req) : Option Int := if blockedOut m r then some ((ownSince m r).getD m.now) else none

/-- What a grant claims. -/
def take (m : Machine) (r : Req) : Int × Int := match r.cores with
  | some c => (c, r.mem)
  | none => (m.ncpu, m.avail)

def decide (m : Machine) (r : Req) : Answer :=
  if m.off then .off else
  if tooBig m r then .never (capC m) (capM m) else
  let bf := match head m r, r.est with
    | some h, some e => (shadow m h).any (m.now + e ≤ ·)
    | _, _ => false
  if fitsNow m r && ((aheadOf m r).isEmpty || bf) then .ok (take m r).1 (take m r).2
  else .wait (max 0 (freeC m)) (max 0 (freeM m)) (aheadOf m r).length

/-- The line `try` prints. -/
def Answer.line : Answer → String
  | .ok c g => s!"ok {c} {g}" | .wait a b n => s!"wait {a} {b} {n}" | .never a b => s!"never {a} {b}" | .off => "off"

def grant (m : Machine) (r : Req) : Machine :=
  { m with claims := m.claims ++ [⟨(take m r).1, (take m r).2, m.now, r.est⟩],
           tickets := m.tickets.filter (·.id != r.id) }

/-- The ledger `try` leaves: a grant adds the claim and drops the ticket; a wait writes the ticket, with its `since`; never
and off drop it. -/
def after (m : Machine) (r : Req) : Machine :=
  let rest := m.tickets.filter (·.id != r.id)
  match decide m r with
  | .ok .. => grant m r
  | .wait .. =>
    let s := Size.of r.cores r.mem
    { m with tickets := rest ++ [⟨r.id, first m r, s.cores, s.mem, sinceOf m r⟩] }
  | _ => { m with tickets := rest }

end Claims.Admit
