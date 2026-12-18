import Claims.Text
import Claims.Admit

/-! What a machine's `ls` and `try` say, as data (`Ls` and its rows, `Try`) and as the text `claim op` prints, and the
questions the claim loop asks of an `ls`. -/

namespace Claims

/-- A claim row of `ls`; `id` is its file's name. -/
structure Claim where
  id : String := ""
  cores : Int
  mem_kb : Int
  holder : String
  start : Int
  /-- the estimate (s) the request carried, none for a claim without one -/
  est : Option Int := none
  who : String
  cmd : String
  deriving BEq, Repr

/-- A ticket row of `ls`; `cores` none: an exclusive (`all`) request. `id` is its file's name; `since` when it was first
found blocked only by unclaimed use (`Admit.Ticket.since`). -/
structure Ticket where
  id : String := ""
  first : Int
  cores : Option Int
  mem_kb : Int
  since : Option Int := none
  who : String
  deriving BEq, Repr

/-- Whether claimed memory is a hard limit on a machine, and why not when it is not. -/
inductive Enforcement
  | scope
  | unlimited
  | noScope
  deriving BEq, Repr

/-- The word `ls` carries it as. -/
def Enforcement.word : Enforcement → String
  | .scope => "scope"
  | .unlimited => "limit-off"
  | .noScope => "no-scope"

def Enforcement.ofWord? : String → Option Enforcement
  | "scope" => some .scope
  | "limit-off" => some .unlimited
  | "no-scope" => some .noScope
  | _ => none

/-- Whether claimed memory is a hard limit. -/
def Enforcement.on : Enforcement → Bool
  | .scope => true
  | _ => false

/-- One machine's `ls`. -/
structure Ls where
  ncpu : Int
  busy : Float
  total_kb : Int
  avail_kb : Int
  cap_cores : Int
  cap_mem_kb : Int
  off : Bool
  /-- the reservation, clamped to the machine -/
  res_cores : Int := 0
  res_mem_kb : Int := 0
  /-- when the machine's drain stops its claims -/
  drain : Option Int := none
  /-- what the machine says of its memory limit; none from a claim that does not say -/
  enforced : Option Enforcement := none
  claims : List Claim := []
  queue : List Ticket := []

/-- The text of `claim op <machine> ls`: the machine's line, a `drain <deadline>` line while draining, a `c` line per claim and a
`q` line per ticket (see `Ls.text`). -/
def parseLs (s : String) : Option Ls := do
  let ls := splitlines s
  let [a, b, c, d, e, f, g, h, i] := words (← ls.head?) | none
  let mut r : Ls := { ncpu := ← parseInt a, busy := ← parseFloat b, total_kb := ← parseInt c, avail_kb := ← parseInt d,
                      cap_cores := ← parseInt e, cap_mem_kb := ← parseInt f, off := (← parseInt g) != 0,
                      res_cores := ← parseInt h, res_mem_kb := ← parseInt i }
  for l in ls.tail do
    match words l with
    | "c" :: i :: x :: y :: h :: z :: rest =>
      let (est, rest) ← match rest with
        | e :: tl => if e.startsWith "~" then pure (some (← parseInt (e.drop 1).toString), tl) else pure (none, rest)
        | [] => none
      let w :: cmd := rest | none
      r := { r with claims := r.claims ++ [{ id := i, cores := ← parseInt x, mem_kb := ← parseInt y, holder := h, start := ← parseInt z, est,
                                              who := w, cmd := " ".intercalate cmd }] }
    | "q" :: i :: x :: y :: z :: rest =>
      let cores ← if y == "all" then pure none else (parseInt y).map some
      let (since, rest) ← match rest with
        | e :: tl => if e.startsWith "@" then pure (some (← parseInt (e.drop 1).toString), tl) else pure (none, rest)
        | [] => pure (none, [])
      let [w] := rest | none
      r := { r with queue := r.queue ++ [{ id := i, first := ← parseInt x, cores, mem_kb := ← parseInt z, since, who := w }] }
    | ["drain", d] => r := { r with drain := parseInt d }
    | ["enforced", w] => r := { r with enforced := Enforcement.ofWord? w }
    | _ => pure ()
  return r

/-- The text `parseLs` reads. -/
def Ls.text (l : Ls) : String :=
  s!"{l.ncpu} {fixed l.busy 2} {l.total_kb} {l.avail_kb} {l.cap_cores} {l.cap_mem_kb} {if l.off then 1 else 0} {l.res_cores} {l.res_mem_kb}\n" ++
  l.drain.elim "" (s!"drain {·}\n") ++
  l.enforced.elim "" (s!"enforced {·.word}\n") ++
  String.join (l.claims.map fun c => s!"c {c.id} {c.cores} {c.mem_kb} {c.holder} {c.start} {c.est.elim "" (s!"~{·} ")}{c.who} {c.cmd}\n") ++
  String.join (l.queue.map fun q => s!"q {q.id} {q.first} {q.cores.elim "all" toString} {q.mem_kb} {q.since.elim "" (s!"@{·} ")}{q.who}\n")

/-- What `try` answered. -/
inductive Try
  /-- granted: the cores and memory the claim holds (an exclusive claim's are the machine's) -/
  | ok (cores mem_kb : Int)
  | wait (cores mem_kb : Int) (ahead : Int)
  | never (cap_cores cap_mem_kb : Int)
  | off
  /-- the machine could not decide now (its reading failed); asking again may -/
  | error (why : String)
  /-- the machine did not answer, or not in words -/
  | gone
  deriving BEq, Repr

/-- The text of `claim op <machine> try`. -/
def parseTry (s : String) : Try :=
  match words s with
  | ["ok", c, g] => match parseInt c, parseInt g with
    | some c, some g => .ok c g
    | _, _ => .gone
  | ["wait", a, b, c] => match parseInt a, parseInt b, parseInt c with
    | some a, some b, some c => .wait a b c
    | _, _, _ => .gone
  | ["never", a, b] => match parseInt a, parseInt b with
    | some a, some b => .never a b
    | _, _ => .gone
  | ["off"] => .off
  | "error" :: why => .error (" ".intercalate why)
  | _ => .gone

/-- The model's machine for an `ls` (tickets named by their place) at `now`. -/
def Ls.model (l : Ls) (now : Int) : Admit.Machine where
  ncpu := l.ncpu
  total := l.total_kb
  busy := (l.busy * 100).round.toInt64.toInt
  avail := l.avail_kb
  cap := (some l.cap_cores, some l.cap_mem_kb)
  res := (l.res_cores, l.res_mem_kb)
  off := l.off
  now
  claims := l.claims.map fun c => ⟨c.cores, c.mem_kb, c.start, c.est⟩
  tickets := l.queue.map fun q => ⟨q.id, q.first, q.cores, q.mem_kb, q.since⟩

def Ticket.model (q : Ticket) : Admit.Ticket := ⟨q.id, q.first, q.cores, q.mem_kb, q.since⟩

/-- The memory (KiB) the live claims hold. -/
def Ls.claimedMem (l : Ls) : Int := (l.claims.map (·.mem_kb)).sum

/-- A sized request of `mem` KiB is short of memory by unclaimed use: more than is available plus what every live claim
holds, so no claim ending lets it in. -/
def Ls.memShort (l : Ls) (mem : Int) : Bool := mem > l.avail_kb + l.claimedMem

/-- The most memory (KiB) a sized request could hold with every live claim ended (`Admit.freeM + Admit.cm`). -/
def Ls.memRoom (l : Ls) (now : Int) : Int := let m := l.model now; Admit.freeM m + Admit.cm m

/-- What waiting ticket `q` lacks on the claims alone, as `Admit.fitsAt` reads it now (unclaimed cores aside): cores,
memory. An exclusive ticket lacks both while any claim lives. -/
def Ls.short (l : Ls) (now : Int) (q : Ticket) : Bool × Bool :=
  let m := l.model now
  match q.cores with
  | some c => (c > Admit.limC m - Admit.cc m, q.mem_kb > Admit.freeM m)
  | none => (!l.claims.isEmpty, !l.claims.isEmpty)

/-- Claim `c` keeps ticket `q` waiting: `q` is not held, does not fit on the claims, and `c` holds
some of what it lacks. -/
def Ls.keepsWaiting (l : Ls) (now : Int) (c : Claim) (q : Ticket) : Bool :=
  let (sc, sm) := l.short now q
  !Admit.held (l.model now) q.model && ((sc && c.cores > 0) || (sm && c.mem_kb > 0))

/-- The claims that have kept a ticket waiting more than `n` seconds at `now`, each with those tickets: `c` has kept `q`
waiting since the later of its start and `q`'s first. -/
def Ls.longWaits (l : Ls) (now n : Int) : List (Claim × List Ticket) :=
  l.claims.filterMap fun c =>
    let qs := l.queue.filter fun q => now - max c.start q.first > n && l.keepsWaiting now c q
    if qs.isEmpty then none else some (c, qs)

end Claims
