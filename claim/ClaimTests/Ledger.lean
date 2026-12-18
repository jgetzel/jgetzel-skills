import Claims.View
import Claims.Acquire
import ClaimTests.Text

/-! The answers of `claim op` and the `ls` rendering, as pure functions. -/

open Claims Claims.Tests

open Ledger in
def tryOp : Op := .try_ { id := "a", cores := some 1, mem := 0, wait_s := 60, who := "w", cmd := "" }

/-- The reply to `op` read back from its JSON text, as the near side reads the wire. -/
def wire (op : Ledger.Op) (r : Ledger.Reply) : Option Ledger.Reply :=
  (Json.parse r.toJson.compress).toOption.bind (Ledger.Reply.ofJson? op)

-- every answer reads back as the op that asked, from the JSON the far side prints
open Ledger in
#guard [(tryOp, Out.answer (.ok 4 1024)), (tryOp, .answer (.wait 2 1024 3)), (tryOp, .answer (.never 8 16)), (tryOp, .answer .off),
  (tryOp, .undecided "reading the machine failed"), (Op.hold "a" none, Out.hold 2 1024 1), (.unhold "a" 4 none, .unhold 0 true),
  (.held [4], .held (some ("a", 2, 1024))), (.held [4], .held none), (.renew "a" 60, .renew 1060), (.drain 9, .drain 3),
  (.draining, .draining 3 (some 9)), (.draining, .draining 0 none), (.stop, .stop [4, 5] ["a", "b"]), (.stop, .stop [] []),
  (.off, .done)].all fun (op, o) => wire op { out := o } == some { out := o }
open Ledger in
#guard (Reply.toJson { out := .answer (.ok 4 1024) }).compress == "{\"code\":0,\"err\":\"\",\"out\":{\"answer\":\"ok\",\"cores\":4,\"mem_kb\":1024}}"
-- a failed op's reply carries its code and its error, and no answer
open Ledger in
#guard wire tryOp { code := 3, err := "no claim x" } == some { code := 3, err := "no claim x" }
-- an answer that is not the op's shape does not read
open Ledger in
#guard wire (.hold "a" none) { out := .renew 1060 } == none
open Ledger in
#guard wire tryOp { out := .done } == none
open Ledger in
#guard (Json.parse "{\"code\":0,\"err\":\"\"}").toOption.bind (Reply.ofJson? tryOp) == none

def lsSample : String := "24 9.30 25165824 15000000 24 25165824 0 4 8388608
c a1 6 8388608 p31@700 700 ~600 sr-3 nix build .#x
c a2 2 2097152 t999 800 sr-5 cargo test
q t1 880 22 2097152 sr-7
q t2 890 all 0 bench
"

#guard (lsOf lsSample).map (fun l => (l.sample.ncpu, l.capMem, l.ledger.off, l.resCores, l.resMem, l.ledger.claims.length, l.ledger.tickets.length)) == some (24, 25165824, false, 4, 8388608, 2, 2)
-- a claim with `~600` has its estimate and its who; one without has none
#guard (lsOf lsSample).bind (·.ledger.claims.head?) == some { id := "a1", cores := 6, mem_kb := 8388608, holders := [⟨31, "700"⟩], start := 700, est := some 600, who := "sr-3", cmd := "nix build .#x" }
#guard ((lsOf lsSample).bind (·.ledger.claims[1]?)).map (fun c => (c.est, c.who, c.cmd)) == some (none, "sr-5", "cargo test")
-- a ticket with `all` is exclusive
#guard ((lsOf lsSample).map (·.ledger.tickets.map (·.cores))) == some [some 22, none]
#guard ((lsOf lsSample).map lsText) == some lsSample
-- an `ls` reads back from its JSON, whether its machine says if memory is enforced or not; one missing a member does not
#guard (lsOf lsSample).all fun l => [l, { l with enforced := some .scope }, { l with ledger.drain := some 5 }].all fun l =>
  (Json.parse l.toJson.compress).toOption.bind Ls.ofJson? == some l
#guard (Json.parse "{\"sample\":{\"ncpu\":8,\"busy\":0,\"total_kb\":1,\"avail_kb\":1},\"enforced\":null}").toOption.bind Ls.ofJson? == none
#guard ((lsOf lsSample).map (render "here" · 1000)) == some [
  "here: 8 of 20 cores claimed (cap 24 of 24, 4 reserved, 9.3 busy), 10.0 of 16.0G claimed (8.0G reserved, 14.3G available)",
  "  sr-3   6 cores  8.0G  5m of ~10m  nix build .#x",
  "  sr-5   2 cores  2.0G  3m  cargo test",
  "  waiting: sr-7 22 cores 2.0G 2m, held by the reservation",
  "  waiting: bench whole machine 1m, held: reserved"]
#guard ((lsOf "8 0.00 100 100 8 100 1 0 0\n").map (render "desktop" · 0)) == some ["desktop: off"]
-- nothing reserved, nothing held
#guard ((lsOf "8 0.00 16777216 16777216 8 16777216 0 0 0\nq b 5 all 0 b\n").map (render "here" · 65)) == some [
  "here: 0 of 8 cores claimed (cap 8 of 8, 0.0 busy), 0.0 of 16.0G claimed (16.0G available)",
  "  waiting: b whole machine 1m"]
-- an exclusive waiter under a cap below the machine, with unclaimed use: every reason
#guard ((lsOf "8 4.00 16777216 16777216 4 16777216 0 1 0\nq b 5 all 0 b\n").map (render "here" · 5)) == some [
  "here: 0 of 4 cores claimed (cap 4 of 8, 1 reserved, 4.0 busy), 0.0 of 16.0G claimed (16.0G available)",
  "  waiting: b whole machine 0s, held: reserved, cap below the machine"]
-- unclaimed use alone holds no one (2026-11-21); the yield does, ten minutes on
#guard ((lsOf "8 4.00 16777216 16777216 8 16777216 0 0 0\nq b 5 all 0 @5 b\n").map (render "here" · 300 |>.getLast!)) ==
  some "  waiting: b whole machine 4m"
#guard ((lsOf "8 4.00 16777216 16777216 8 16777216 0 0 0\nq b 5 all 0 @5 b\n").map (render "here" · 605 |>.getLast!)) ==
  some "  waiting: b whole machine 10m, held: 4.0 cores unclaimed use"
#guard ((lsOf "8 4.00 16777216 16777216 8 16777216 0 0 0\nq b 5 all 0 @5 b\n").map (·.ledger.tickets.map (·.since))) == some [some 5]
#guard ((lsOf lsSample).map (·.json "here" 1000 |>.compress |>.splitOn "\"limit_cores\":20" |>.length)) == some 2
#guard ((lsOf lsSample).map (·.json "here" 1000 |>.compress |>.splitOn "\"est_s\":600" |>.length)) == some 2
#guard ((lsOf lsSample).map (·.json "here" 1000 |>.compress |>.splitOn "\"est_s\":null" |>.length)) == some 2
#guard ((lsOf lsSample).map (·.json "here" 1000 |>.compress |>.splitOn "\"exclusive\":true,\"first\":890,\"held\":true,\"id\":\"t2\"" |>.length)) == some 2

open Claims.Admit in
/-- An idle 8-core, 16-unit machine at t = 1000 with no cap, no reservation and an empty ledger. -/
def idle : Machine :=
  { ncpu := 8, total := 16, busy := 0, avail := 16, cap := (none, none), res := (0, 0), off := false, now := 1000, claims := [],
    tickets := [] }

open Claims.Admit in
def req (cores : Option Int) (est : Option Int) : Req := { id := "r", cores, mem := 1, est }

open Claims.Admit in
/-- The example: a 6-core claim ending in 90 s, an 8-core head waiting. -/
def ex : Machine := { idle with claims := [⟨6, 1, 1000, some 90⟩], tickets := [⟨"h", 990, some 8, 1, none⟩] }

open Claims.Admit in
#guard decide ex (req (some 2) (some 50)) == .ok 2 1
open Claims.Admit in
#guard decide ex (req (some 2) (some 200)) == .wait 2 15 1
open Claims.Admit in
#guard decide ex (req (some 2) none) == .wait 2 15 1
-- the claim has no estimate: the head's start is unknown, nothing passes it
open Claims.Admit in
#guard decide { ex with claims := [⟨6, 1, 1000, none⟩] } (req (some 2) (some 1)) == .wait 2 15 1
-- a held sized ticket (more than the limit) is not ahead
open Claims.Admit in
#guard decide { ex with tickets := [⟨"h", 990, some 9, 1, none⟩] } (req (some 2) none) == .ok 2 1
-- the oldest ticket first, the id breaking a tie bytewise
open Claims.Admit in
#guard decide { idle with tickets := [⟨"a", 1000, some 1, 1, none⟩] } (req (some 1) none) == .wait 8 16 1
open Claims.Admit in
#guard decide { idle with tickets := [⟨"s", 1000, some 1, 1, none⟩] } (req (some 1) none) == .ok 1 1
-- off and never
open Claims.Admit in
#guard decide { idle with off := true } (req (some 1) none) == .off
open Claims.Admit in
#guard decide { idle with cap := (some 4, none) } (req (some 5) none) == .never 4 16
-- a reservation of 4 of 8: a 6-core request is held, a 2-core one runs
open Claims.Admit in
#guard decide { idle with res := (4, 0), tickets := [⟨"h", 990, some 6, 1, none⟩] } (req (some 2) none) == .ok 2 1
open Claims.Admit in
#guard limC { idle with res := (4, 0), cap := (some 6, none) } == 4 && limM { idle with res := (0, 20) } == 0

-- exclusive: an empty quiet machine
open Claims.Admit in
#guard decide idle (req none none) == .ok 8 16
open Claims.Admit in
#guard decide { idle with claims := [⟨1, 1, 1000, none⟩] } (req none none) == .wait 7 15 0
open Claims.Admit in
#guard decide { idle with cap := (some 4, some 8) } (req none none) == .never 4 8
-- an exclusive head behind a 6-core claim ending in 90 s: a 2-core est-50 request passes it, an est-200 one waits
open Claims.Admit in
def exx : Machine := { idle with claims := [⟨6, 1, 1000, some 90⟩], tickets := [⟨"h", 990, none, 0, none⟩] }
open Claims.Admit in
#guard decide exx (req (some 2) (some 50)) == .ok 2 1
open Claims.Admit in
#guard decide exx (req (some 2) (some 200)) == .wait 2 15 1
-- a reservation holds the exclusive ticket: a younger 2-core request without an estimate runs
open Claims.Admit in
#guard decide { idle with res := (1, 0), tickets := [⟨"h", 990, none, 0, none⟩] } (req (some 2) none) == .ok 2 1
-- unclaimed use does not (2026-11-21): the head keeps its place, and with no claim its shadow is now, so nothing passes
open Claims.Admit in
#guard decide { idle with busy := 300, tickets := [⟨"h", 990, none, 0, none⟩] } (req (some 2) none) == .wait 6 16 1
open Claims.Admit in
#guard decide { idle with busy := 300, tickets := [⟨"h", 990, none, 0, none⟩] } (req (some 2) (some 50)) == .wait 6 16 1
-- ten minutes blocked only by unclaimed use, it yields: held, and the younger request runs
open Claims.Admit in
#guard decide { idle with busy := 300, tickets := [⟨"h", 990, none, 0, some 400⟩] } (req (some 2) none) == .ok 2 1
open Claims.Admit in
#guard decide { idle with busy := 300, tickets := [⟨"h", 990, none, 0, some 401⟩] } (req (some 2) none) == .wait 6 16 1
-- unclaimed use and a claim ending in 90 s keep the head off: a younger job ending by then passes it, one without an
-- estimate or ending later waits (the old rule held this head and let both run)
open Claims.Admit in
def exo : Machine := { exx with busy := 800 }
open Claims.Admit in
#guard decide exo (req (some 1) (some 50)) == .ok 1 1 && decide exo (req (some 1) none) == .wait 1 15 1 &&
  decide exo (req (some 1) (some 200)) == .wait 1 15 1
-- the yield's clock: an exclusive request on a machine with no claim and unclaimed use starts it, keeps it, and a claim
-- clears it
open Claims.Admit in
#guard ((after { idle with busy := 300 } (req none none)).tickets.map (·.since)) == [some 1000]
open Claims.Admit in
#guard ((after { idle with busy := 300, tickets := [⟨"r", 900, none, 0, some 950⟩] } (req none none)).tickets.map (·.since)) == [some 950]
open Claims.Admit in
#guard ((after { idle with busy := 300, claims := [⟨1, 1, 1000, none⟩], tickets := [⟨"r", 900, none, 0, some 950⟩] } (req none none)).tickets.map (·.since)) == [none]
open Claims.Admit in
#guard ((after { idle with claims := [⟨1, 1, 1000, none⟩] } (req none none)).tickets.map (·.since)) == [none]
-- a sized request: more cores than unclaimed use leaves, within the cap
open Claims.Admit in
#guard ((after { idle with busy := 300 } (req (some 7) none)).tickets.map (·.since)) == [some 1000]
-- an ncpu-core claim live: nothing else fits
open Claims.Admit in
#guard decide { idle with claims := [⟨8, 1, 1000, none⟩] } (req (some 1) none) == .wait 0 15 0
-- after: a grant adds the claim with its estimate, a wait writes the ticket
open Claims.Admit in
#guard ((after ex (req (some 2) (some 50))).claims.map (·.est)) == [some 90, some 50]
open Claims.Admit in
#guard ((after ex (req (some 2) (some 200))).tickets.map (·.id)) == ["h", "r"]

-- the desktop (2026-11-15): 12 free cores, 23 GiB available. The oldest ticket asks 8 cores and 30 GiB, more than it could
-- have with every claim ended (23 + 4 GiB), so it is held, and the 3-core 12 GiB request behind it runs

open Claims.Admit in
def desk : Machine :=
  { ncpu := 24, total := 67108864, busy := 1500, avail := 24117248, cap := (none, none), res := (0, 0), off := false,
    now := 1000000, claims := [⟨4, 2097152, 999400, some 1200⟩, ⟨4, 2097152, 999940, none⟩],
    tickets := [⟨"old", 989140, some 8, 31457280, none⟩, ⟨"young", 989200, some 3, 12582912, none⟩] }
open Claims.Admit in
#guard held desk ⟨"old", 989140, some 8, 31457280, none⟩ && (freeC desk, freeM desk) == (12, 24117248)
open Claims.Admit in
#guard decide desk { id := "young", cores := some 3, mem := 12582912, est := none } == .ok 3 12582912
-- once 26 GiB are available it would fit with every claim ended: an ordinary head again, whose start the claim without an
-- estimate leaves unknown, so nothing passes it
open Claims.Admit in
#guard !held { desk with avail := 27262976 } ⟨"old", 989140, some 8, 31457280, none⟩ &&
  decide { desk with avail := 27262976 } { id := "young", cores := some 3, mem := 12582912, est := some 60 } == .wait 12 27262976 1
-- the rendering says why: unclaimed use, not the reservation
#guard ((lsOf "24 15.00 67108864 24117248 24 67108864 0 0 0\nc k1 4 2097152 t9999999 999400 ~1200 a x\nc k2 4 2097152 t9999999 999940 b y\nq old 989140 8 31457280 old\n").map
  (render "desktop" · 1000000 |>.getLast!)) == some "  waiting: old 8 cores 30.0G 3h, held by unclaimed memory use"

-- the wait line names what the head waits on
#guard ((lsOf "8 4.00 16777216 16777216 8 16777216 0 0 0\nc k3 4 2097152 t9999999 992200 hpl-ci ci\nq me 999000 all 0 timing\n").bind
  (·.waitLine 1000000 "me")) == some "whole machine waits on hpl-ci (4 cores, no estimate, 2h10m)"
#guard ((lsOf "8 4.00 16777216 16777216 8 16777216 0 0 0\nc k4 4 2097152 t9999999 999400 ~1200 b x\nq me 999000 all 0 timing\n").bind
  (·.waitLine 1000000 "me")) == some "whole machine waits on b (4 cores, ~10m left)"
#guard ((lsOf "8 4.00 16777216 16777216 8 16777216 0 0 0\nq me 999000 all 0 @999700 timing\n").bind
  (·.waitLine 1000000 "me")) == some "whole machine waits on 4.0 cores unclaimed use, yields in 5m"
#guard ((lsOf "8 4.00 16777216 16777216 8 16777216 0 0 0\nq me 999000 all 0 @999000 timing\n").bind
  (·.waitLine 1000000 "me")) == some "whole machine held: 4.0 cores unclaimed use; younger jobs go first"
#guard ((lsOf "8 4.00 16777216 16777216 8 16777216 0 0 0\nc k5 4 2097152 t9999999 992200 hpl-ci ci\nq h 990000 all 0 bench\nq me 999000 2 1048576 w\n").bind
  (·.waitLine 1000000 "me")) == some "2 cores 1.0G, 1 ahead: bench (whole machine, 2h46m) waits on hpl-ci (4 cores, no estimate, 2h10m)"
#guard ((lsOf "8 0.00 16777216 16777216 8 16777216 0 0 0\nq me 999000 2 1048576 w\n").bind (·.waitLine 1000000 "nobody")) == none
#guard waitKey "desktop: whole machine waits on hpl-ci (4 cores, no estimate, 2h10m)" ==
  waitKey "desktop: whole machine waits on hpl-ci (4 cores, no estimate, 2h11m)"
#guard spanHM 7800 == "2h10m" && spanHM 7200 == "2h" && spanHM 59 == "59s"

-- short of memory by unclaimed use, 4.5G available on an idle machine and a 10G ticket: no claim ending lets it in
def short45 : String := "10 0.50 16777216 4718592 10 16777216 0 0 0\nq me 999000 4 10485760 w\n"
#guard (lsOf short45).map (fun l => (l.memShort 10485760, l.memShort 4718592, l.memRoom 1000000)) == some (true, false, 4718592)
-- a live claim of 8G would leave 12.5G when it ends: waiting for it is no shortage
#guard (lsOf "10 0.50 16777216 4718592 10 16777216 0 0 0\nc k6 2 8388608 t9999999 999000 a x\nq me 999000 4 10485760 w\n").map
  (·.memShort 10485760) == some false
-- the room is no more than the cap less the reservation
#guard (lsOf "10 0.50 16777216 4718592 10 16777216 0 0 14680064\n").map (·.memRoom 1000000) == some 2097152
-- the wait, then a defaulted size lowered to nine tenths of the room, a given one (or a room under 1 GiB) refused
#guard short false 4718592 0 120 == .wait 120 && short true 4718592 119 120 == .wait 1
#guard short false 4718592 120 120 == .lower 4246732 && short false 4718592 0 0 == .lower 4246732
#guard short true 4718592 120 120 == .refuse && short false 1048576 120 120 == .refuse
