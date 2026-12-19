import Claims.View
import Claims.Remote

/-! The text `claim op` printed before wire 4 and the ledger's file before claim-ledger 2, kept as the tests' notation: an
answer as one line; an `ls` as its machine line, its `drain`, `enforced` and `cores_enforced` lines, a `c` row per claim and
a `q` row per waiting ticket, and `lsOf`, which reads that back; a ledger as its lines. Then the replies a test reads off
`claim op`'s stdout, and far sides that answer with a reply. -/

namespace Claims.Tests
open Claims Ledger

/-- An answer of `try` as one line. -/
def answerText : Admit.Answer → String
  | .ok c g => s!"ok {c} {g}" | .wait a b n => s!"wait {a} {b} {n}" | .never a b => s!"never {a} {b}" | .off => "off"

/-- An `ls` as text: the machine's line (ncpu, busy, total, available, the cap and the reservation as they apply, off), then
`drain <deadline>`, `enforced <word>`, `cores_enforced <bool>`, a `c` row per claim and a `q` row per ticket. -/
def lsText (l : Ls) : String :=
  let s := l.sample
  s!"{s.ncpu} {fixed l.busy 2} {s.total_kb} {s.avail_kb} {l.capCores} {l.capMem} {if l.ledger.off then 1 else 0} {l.resCores} {l.resMem}\n" ++
  l.ledger.drain.elim "" (s!"drain {·}\n") ++
  l.enforced.elim "" (s!"enforced {·.word}\n") ++
  l.cores.elim "" (s!"cores_enforced {·}\n") ++
  String.join (l.ledger.claims.map fun c =>
    s!"c {c.id} {c.cores} {c.mem_kb} {c.holderWord} {c.start} {c.est.elim "" (s!"~{·} ")}{c.who} {c.cmd}\n") ++
  String.join (l.ledger.tickets.map fun q =>
    s!"q {q.id} {q.first} {q.cores.elim "all" toString} {q.mem_kb} {q.since.elim "" (s!"@{·} ")}{q.who}\n")

/-- A claim's holders and expiry from its word in `lsText`. -/
def holdersOf (w : String) : Option (List Holder × Option Int) :=
  if w == "-" then some ([], none) else
  (w.splitOn ",").foldlM (init := ([], none)) fun (hs, e) x =>
    if x.startsWith "p" then
      match (x.drop 1).toString.splitOn "@" with
      | [p, st] => do return (hs ++ [⟨← p.toNat?, st⟩], e)
      | _ => none
    else if x.startsWith "t" then do return (hs, some (← parseInt (x.drop 1).toString))
    else none

/-- An `ls` from its text (`lsText`): the cap as given, a ticket expiring at 0, since the text has neither its expiry nor
a claim's stop. -/
def lsOf (s : String) : Option Ls := do
  let ls := splitlines s
  let [a, b, c, d, e, f, g, h, i] := words (← ls.head?) | none
  let busy ← parseFloat b
  let mut r : Ls := { sample := { ncpu := ← parseInt a, busy := (busy * 100).round.toInt64.toInt, total_kb := ← parseInt c,
                                  avail_kb := ← parseInt d },
                      ledger := { cap := (some (← parseInt e), some (← parseInt f)), off := (← parseInt g) != 0,
                                  res := (← parseInt h, ← parseInt i) } }
  for l in ls.tail do
    match words l with
    | "c" :: id :: x :: y :: hw :: z :: rest =>
      let (est, rest) ← match rest with
        | e :: tl => if e.startsWith "~" then pure (some (← parseInt (e.drop 1).toString), tl) else pure (none, rest)
        | [] => none
      let w :: cmd := rest | none
      let (holders, expires) ← holdersOf hw
      r := { r with ledger.claims := r.ledger.claims ++ [{ id, cores := ← parseInt x, mem_kb := ← parseInt y, holders, expires,
                                                            start := ← parseInt z, est, who := w, cmd := " ".intercalate cmd }] }
    | "q" :: id :: x :: y :: z :: rest =>
      let cores ← if y == "all" then pure none else (parseInt y).map some
      let (since, rest) ← match rest with
        | e :: tl => if e.startsWith "@" then pure (some (← parseInt (e.drop 1).toString), tl) else pure (none, rest)
        | [] => pure (none, [])
      let [w] := rest | none
      r := { r with ledger.tickets := r.ledger.tickets ++ [{ id, first := ← parseInt x, cores, mem_kb := ← parseInt z, since,
                                                              expires := 0, who := w }] }
    | ["drain", d] => r := { r with ledger.drain := parseInt d }
    | ["enforced", w] => r := { r with enforced := Enforcement.ofWord? w }
    | ["cores_enforced", w] => r := { r with cores := some (w == "true") }
    | _ => pure ()
  return r

/-- An answer as text, as `claim op` printed it before wire 4. -/
def outText : Out → String
  | .done => ""
  | .answer a => answerText a ++ "\n"
  | .undecided why => s!"error {why}\n"
  | .hold c m o => s!"{c} {m} {o}\n"
  | .unhold live stopped => s!"{live} {if stopped then 1 else 0}\n"
  | .held none => ""
  | .held (some (id, c, m)) => s!"{id} {c} {m}\n"
  | .renew e => s!"{e}\n"
  | .drain n => s!"{n}\n"
  | .draining n d => s!"{n} {d.elim "-" toString}\n"
  | .stop pids ids => s!"{" ".intercalate (pids.map toString)}\n{" ".intercalate ids}\n"
  | .ls l => lsText l

/-- A ledger as lines: `cap`, `reserve`, `off`, `drain` while it drains, a `c` line per claim
(`c <id> <cores> <mem_kb> <start> <est|-> <expires|-> <pid@start,…|-> <who> <cmd…>`), an `s` line per stopped claim and a `q`
line per ticket (`q <id> <first> <cores|all> <mem_kb> <since|-> <expires> <who>`). -/
def ledgerNotation (l : Ledger) : String :=
  let opt (x : Option Int) : String := x.elim "-" toString
  s!"cap {opt l.cap.1} {opt l.cap.2}\nreserve {l.res.1} {l.res.2}\noff {if l.off then 1 else 0}\n" ++
  l.drain.elim "" (s!"drain {·}\n") ++
  String.join (l.claims.map fun c =>
    let hs := if c.holders.isEmpty then "-" else ",".intercalate (c.holders.map fun h => s!"{h.pid}@{h.start}")
    s!"c {c.id} {c.cores} {c.mem_kb} {c.start} {opt c.est} {opt c.expires} {hs} {c.who} {c.cmd}\n") ++
  String.join ((l.claims.filter (·.stopped)).map fun c => s!"s {c.id}\n") ++
  String.join (l.tickets.map fun t =>
    s!"q {t.id} {t.first} {t.cores.elim "all" toString} {t.mem_kb} {opt t.since} {t.expires} {t.who}\n")

/-- The reply to the op `args` on the line after the first `claim-op` line of `stdout` (a job's other lines around it). -/
def replyIn (args : List String) (stdout : String) : Option Reply := do
  let op ← (Op.parse args).toOption
  let _ :: j :: _ := (splitlines stdout).dropWhile (· != opHeader) | none
  Reply.ofJson? op (← (Json.parse j).toOption)

/-- The text of the `ls` reply in `stdout` (`replyIn`), "" without one. -/
def lsIn (stdout : String) : String := (replyIn ["ls"] stdout).elim "" (outText ·.out)

/-- `claim op`'s stdout for the op `args`, its reply as text after its `claim-op` line; as it is when there is no reply. -/
def opText (args : List String) (stdout : String) : String :=
  match replyIn args stdout with
  | some r => opHeader ++ "\n" ++ outText r.out
  | none => stdout

/-- What a far side that answers with `r` prints: this claim's `claim-op` line and the reply. -/
def replyLines (r : Reply) : String := opHeader ++ "\n" ++ r.toJson.compress ++ "\n"

/-- The `ls` reply of an idle 8-core, 16G machine with an empty ledger that says `enforced` and `cores` (none: says
nothing). -/
def idleLs (enforced : Option Enforcement) (cores : Option Bool := none) : Reply :=
  { out := .ls { sample := { ncpu := 8, busy := 0, total_kb := 16777216, avail_kb := 16777216 }, ledger := {}, enforced, cores } }

end Claims.Tests
