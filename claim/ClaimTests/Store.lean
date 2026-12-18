import ClaimTests.Fake
import Claims.Store

/-! The ledger store: its file, its pure parts, and its ops on a fake world (the real lock and file, a clock and readings
the test sets). The fixture's machine is an idle 8-core, 16G one. -/

namespace Claims.Tests.Store
open Claims Claims.Tests

def sampleLedger : Ledger :=
  { cap := (some 6, none), res := (2, 1048576), off := true,
    claims := [{ id := "a", cores := 2, mem_kb := 1024, start := 5, est := some 60, expires := some 900,
                 holders := [⟨12, "345"⟩, ⟨13, "Wed_Dec_17_10:00:00_2026"⟩], who := "w", cmd := "a b  c" },
               { id := "b", cores := 1, mem_kb := 0, start := 6, who := "x", cmd := "" }],
    tickets := [{ id := "q", first := 3, cores := none, mem_kb := 0, since := some 4, expires := 99, who := "x" },
                { id := "r", first := 4, cores := some 2, mem_kb := 7, expires := 98, who := "y" }] }

#guard (Ledger.parse sampleLedger.print).toOption == some sampleLedger
#guard (Ledger.parse "").toOption == some {}
#guard (Ledger.parse "claim-ledger 2\n").toOption.isNone
#guard (Ledger.parse "claim-ledger 1\nc a 1 2 3\n").toOption.isNone
#guard (sampleLedger.toLs IDLE).text.startsWith "8 0.00 16777216 16777216 6 16777216 1 2 1048576\nc a 2 1024 p12@345,p13@Wed_Dec_17_10:00:00_2026,t900 5 ~60 w a b  c\n"
#guard (parseLs (sampleLedger.toLs IDLE).text).map (·.queue.map (·.cores)) == some [none, some 2]
-- a claim lives while a holder runs or until it expires; a ticket until it expires
#guard ((sampleLedger.clean 899 fun _ => false).claims.map (·.id)) == ["a"]
#guard ((sampleLedger.clean 900 fun h => h.start == "345").claims.map (·.id)) == ["a"]
#guard ((sampleLedger.clean 900 fun _ => false).claims.map (·.id)) == []
#guard ((sampleLedger.clean 98 fun _ => false).tickets.map (·.id)) == ["q"]
#guard (Ledger.Op.parse ["try", "a", "all", "x", "-", "t", "60", "who me", "x\ty"]).toOption ==
  some (.try_ { id := "a", cores := none, mem_kb := 0, holder := none, wait_s := 60, who := "who_me", cmd := "x y" })
#guard (Ledger.Op.parse ["try", "a", "0", "1", "-", "t", "60"]) matches .error { code := 2, .. }
#guard (Ledger.Op.parse ["try", "../a", "1", "1", "-", "t", "60"]) matches .error { code := 2, .. }
#guard (Ledger.Op.parse ["try", "a", "1", "1", "-", "t", "0"]) matches .error { code := 2, .. }
#guard (Ledger.Op.parse ["cap", "=", "-"]).toOption == some (.cap none (some none))
#guard (Ledger.Op.parse ["bogus"]) matches .error { code := 2, .. }
-- a try held by a pid, with the process table unreadable, is no answer but an error; one by a pid not running is refused
def heldTry : Ledger.Op := .try_ { id := "a", cores := some 1, mem_kb := 0, holder := some 7, wait_s := 60, who := "w", cmd := "" }
#guard (heldTry.apply {} (some IDLE) 0 none).2 == { out := "error the process table could not be read\n" }
#guard (heldTry.apply {} (some IDLE) 0 (some [])).2.code == 2

-- the readings: busy cores from two /proc/stat lines, macOS's vm_stat, process start times
#guard Sample.busyOf 4 "cpu 100 0 100 800 0 0 0 0 0 0" "cpu 300 0 200 1000 0 0 0 0 0 0" == some 240
#guard Sample.busyOf 4 "cpu 1 0 0 0 0 0 0" "cpu 1 0 0 0 0 0 0" == some 0
#guard (Sample.linux "cpu  0 0 0 800 0 0 0 0 0 0\ncpu0 0 0 0 100 0 0 0\ncpu1 0 0 0 100 0 0 0\n"
    "cpu  100 0 0 900 0 0 0 0 0 0\n" "MemTotal:       16777216 kB\nMemFree: 1 kB\nMemAvailable:   4096 kB\n").toOption ==
  some { ncpu := 2, busy := 100, total_kb := 16777216, avail_kb := 4096 }
#guard (Sample.linux "cpu  0 0 0 800 0 0 0 0 0 0\ncpu0 0 0 0 100\n" "cpu  0 0 0 800 0 0 0 0 0 0\n" "MemTotal: 5 kB\n").toOption.isNone
#guard Sample.vmAvail "Mach Virtual Memory Statistics: (page size of 16384 bytes)\nPages free:                               12345.\nPages active:                            200000.\nPages inactive:                          100000.\nPages speculative:                         5000.\nPages throttled:                              0.\nPages wired down:                         80000.\nPages purgeable:                           2655.\n" == some (120000 * 16)
#guard Sample.psBusy "%CPU\n 12.5\n  0.0\n 100.2\n" == some 113
#guard (Sample.darwin "10\n" "17179869184\n" "%CPU\n 50.0\n" "Mach Virtual Memory Statistics: (page size of 4096 bytes)\nPages free: 256.\n").toOption ==
  some { ncpu := 10, busy := 50, total_kb := 16777216, avail_kb := 1024 }
#guard Sample.statStart "4242 (a (b) c) S 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 9876 20 21" == some "9876"
#guard Sample.statStart "4242 (x) Z 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 9876 20 21" == none
#guard Sample.psStarts "  4242 Wed Dec 17 10:00:00 2026\n17 Thu Dec 18 01:02:03 2026\n" ==
  [(4242, "Wed_Dec_17_10:00:00_2026"), (17, "Thu_Dec_18_01:02:03_2026")]

def op (w : World) (args : List String) : IO Ledger.Reply := runOp w.host args

/-- `try` of `cores` and 1 MiB expecting `est` seconds (`-`: no estimate) as holder `holder`, its one-line answer. -/
def try_ (w : World) (id cores : String) (est := "-") (holder := "t") (wait := "60") : IO String :=
  return strip (← op w ["try", id, cores, "1024", est, holder, wait, "w", "cmd"]).out

/-- The `ls` lines of a kind (`c` or `q`). -/
def rows (w : World) (tag : String) : IO (List String) :=
  return (splitlines (← op w ["ls"]).out).filter (·.startsWith (tag ++ " "))

def lsHead (w : World) : IO String := return (splitlines (← op w ["ls"]).out).headD ""

def ledger (w : World) : IO Ledger := do IO.ofExcept (Ledger.parse ((← slurp (w.dir ++ "/ledger")).getD ""))

/-- Changes the ledger under the lock, as a test's fixture. -/
def seed (w : World) (f : Ledger → Ledger) : IO Unit :=
  w.host.store.withLock fun txt => do return (some (f (← IO.ofExcept (Ledger.parse txt))).print, ())

/-- The ledger file's line of claim `id`, "" when there is none. -/
def claimLine (w : World) (id : String) : IO String :=
  return ((splitlines ((← slurp (w.dir ++ "/ledger")).getD "")).find? (·.startsWith s!"c {id} ")).getD ""

def test_store_50_parallel_tries_grant_exactly_4 (t : T) : IO Unit := do
  let w ← World.new t
  let tasks ← (List.range 50).mapM fun k => IO.asTask (try_ w s!"c{k}" "2") .dedicated
  let rs ← tasks.mapM fun x => do IO.ofExcept (← IO.wait x)
  eq (rs.filter (·.startsWith "ok")).length 4 s!"grants; answers {rs.eraseDups}"
  eq (← rows w "c").length 4
  eq (← rows w "q").length 46

def test_store_50_parallel_exclusive_tries_one_winner (t : T) : IO Unit := do
  let w ← World.new t
  let tasks ← (List.range 50).mapM fun k => IO.asTask (try_ w s!"c{k}" "all") .dedicated
  let rs ← tasks.mapM fun x => do IO.ofExcept (← IO.wait x)
  eq (rs.filter (·.startsWith "ok")).length 1 s!"grants; answers {rs.eraseDups}"
  eq (← rows w "c").length 1

/-- The lock is `flock(2)`: a second open of the file waits while another process holds it, and the kernel frees it when
that process is killed (SIGKILL). The holder is `claim-tests --hold-lock`. -/
def test_store_an_op_waits_for_the_lock_and_a_killed_holder_frees_it (t : T) : IO Unit := do
  let w ← World.new t
  mkdir w.dir
  let child ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["--hold-lock", w.dir ++ "/lock"], stdin := .null,
                                 stdout := .piped, stderr := .null }
  eq (strip (← child.stdout.getLine)) "held"
  let h ← IO.FS.Handle.mk (w.dir ++ "/lock") .append
  eq (← h.tryLock) false "a second open of the held lock"
  let task ← IO.asTask (op w ["off"]) .dedicated
  IO.sleep 500
  eq (← IO.hasFinished task) false "an op while the lock is held"
  child.kill
  discard <| child.wait
  for _ in [0:100] do
    if ← IO.hasFinished task then break
    IO.sleep 50
  eq (← IO.hasFinished task) true "an op once the holder is killed"
  eq (← IO.ofExcept (← IO.wait task)).code 0
  eq (← ledger w).off true
  eq (← h.tryLock) true "the lock once the op is done"
  h.unlock

/-- A failed reading is tried again; one that keeps failing is an error, never an answer, and changes nothing. -/
def test_store_a_failed_reading_is_retried_then_an_error (t : T) : IO Unit := do
  let w ← World.new t
  w.fails.set 3
  let r ← op w ["try", "a", "1", "1024", "-", "t", "60", "w", "cmd"]
  eq r.code 0; has r.out "error reading the machine failed 3 times: the fake reading failed"
  eq (← exists_ (w.dir ++ "/ledger")) false
  w.fails.set 2
  eq (← try_ w "b" "1") "ok 1 1024"
  w.fails.set 3
  let r ← op w ["ls"]
  eq r.code 1; has r.err "reading the machine failed"
  eq ((← ledger w).claims.map (·.id)) ["b"]

def test_store_dead_claims_are_not_counted (t : T) : IO Unit := do
  let w ← World.new t
  let me := (← IO.Process.getPID).toNat
  let c (id : String) : Ledger.Claim := { id, cores := 8, mem_kb := 1024, start := 1, who := "w", cmd := "x" }
  -- the last: a pid now running another process
  seed w fun l => { l with claims := [{ c "dead" with holders := [⟨4343, "s"⟩] }, { c "lapsed" with expires := some 1 },
    { c "reused" with holders := [⟨me, "an-earlier-process"⟩] }] }
  eq (← try_ w "n" "8") "ok 8 1024"
  eq ((← ledger w).claims.map (·.id)) ["n"]
  -- one running holder of several keeps a claim, past its expiry too
  let st := ((← w.live.get).lookup me).getD ""
  seed w fun l => { l with claims := [{ c "kept" with expires := some 1, holders := [⟨4343, "s"⟩, ⟨me, st⟩] }] }
  has (← try_ w "m" "1") "wait 0 "
  eq ((← ledger w).claims.map (·.id)) ["kept"]

def test_store_older_ticket_holds_back_younger (t : T) : IO Unit := do
  let w ← World.new t
  let n ← w.now.get
  seed w fun l => { l with tickets := [{ id := "old", first := n - 5, cores := some 8, mem_kb := 1024, expires := n + 60, who := "w" }] }
  has (← try_ w "young" "1") "wait 8 16777216 1"
  eq (← try_ w "old" "8") "ok 8 1024"
  -- the old one is served; the young one's ticket stays until it is granted or dropped
  eq (← try_ w "young" "1") "wait 0 16776192 0"
  discard <| op w ["drop", "old"]
  eq (← try_ w "young" "1") "ok 1 1024"
  eq ((← ledger w).tickets.map (·.id)) []

/-- A ticket keeps its place as long as its own expiry says, set by each try: not a fixed minute. -/
def test_store_a_ticket_lapses_at_its_own_expiry (t : T) : IO Unit := do
  let w ← World.new t (now := 1000)
  eq (← try_ w "hog" "8") "ok 8 1024"
  eq (← try_ w "a" "1" (wait := "30")) "wait 0 16776192 0"
  eq (← try_ w "b" "1" (wait := "600")) "wait 0 16776192 1"
  w.now.set 1029
  eq (← rows w "q").length 2
  w.now.set 1030
  eq ((← rows w "q").map fun l => (words l).take 2) [["q", "b"]]
  w.now.set 1599
  eq (← rows w "q").length 1
  w.now.set 1600
  eq (← rows w "q").length 0

def test_store_never_off_and_bad_size (t : T) : IO Unit := do
  let w ← World.new t
  discard <| op w ["cap", "4", "-"]
  eq (← try_ w "big" "5") "never 4 16777216"
  discard <| op w ["off"]
  eq (← try_ w "x" "1") "off"
  discard <| op w ["on"]
  eq (← try_ w "one" "2") "ok 2 1024"
  -- `=` keeps a field of the cap
  discard <| op w ["cap", "=", "2048"]
  eq (← lsHead w) "8 0.00 16777216 16777216 4 2048 0 0 0"
  -- no cores, a negative or a word for the estimate
  let r ← op w ["try", "z", "0", "1024", "-", "t", "60", "w", "cmd"]
  eq r.code 2; has r.err "bad size"
  eq (← op w ["try", "z", "1", "1024", "soon", "t", "60", "w", "cmd"]).code 2
  eq (← op w ["bogus"]).code 2

def test_store_exclusive_all (t : T) : IO Unit := do
  let w ← World.new t
  eq (← try_ w "one" "2") "ok 2 1024"
  eq (← try_ w "every" "all") "wait 6 16776192 0"
  -- its ticket says all 0; a later 1-core request is held back by neither the claim nor the ticket's size
  let q ← rows w "q"
  eq q.length 1; has (q.headD "") " all 0 w"
  discard <| op w ["drop", "one"]
  eq (← try_ w "every" "all") "ok 8 16777216"
  has ((← rows w "c").headD "") "8 16777216 t"
  eq (← rows w "q").length 0
  -- nothing else fits beside it
  has (← try_ w "more" "1") "wait 0"
  -- under a cap below the machine it never runs
  discard <| op w ["drop", "every"]
  discard <| op w ["cap", "4", "-"]
  eq (← try_ w "every" "all") "never 4 16777216"

def test_store_backfill (t : T) : IO Unit := do
  let w ← World.new t
  let n ← w.now.get
  eq (← try_ w "run" "6" "90") "ok 6 1024"
  seed w fun l => { l with tickets := [{ id := "head", first := n - 5, cores := some 8, mem_kb := 1024, expires := n + 60, who := "w" }] }
  -- it ends in 90 s and the head cannot start before: 200 s past it is a delay, no estimate is no promise
  has (← try_ w "slow" "2" "200") "wait 2 16776192 1"
  has (← try_ w "none" "2") "wait 2 16776192 "
  eq (← try_ w "quick" "2" "50") "ok 2 1024"
  let c ← rows w "c"
  eq c.length 2
  eq (c.filter (subIn · " ~50 w cmd")).length 1
  eq (c.filter (subIn · " ~90 w cmd")).length 1

def test_store_an_old_claim_without_an_estimate_blocks_only_a_head_that_needs_its_cores (t : T) : IO Unit := do
  let w ← World.new t (name := "b2")
  let n ← w.now.get
  -- a 6-core claim without an estimate, and an 8-core head: the head's start is unknown
  let c (id : String) (cores : Int) : Ledger.Claim := { id, cores, mem_kb := 1024, start := n, expires := some (n + 100000), who := "w", cmd := "x" }
  let head (cores : Int) : Ledger.Ticket := { id := "head", first := n - 5, cores := some cores, mem_kb := 1024, expires := n + 60, who := "w" }
  seed w fun l => { l with claims := [c "old" 6], tickets := [head 8] }
  has (← try_ w "r" "2" "50") "wait"
  -- a 2-core one and a 4-core one with an estimate: the 4-core head needs room the estimated claim gives back
  let w ← World.new t (name := "b3")
  seed w fun l => { l with claims := [c "old" 2, { c "est" 4 with est := some 90 }], tickets := [head 4] }
  eq (← try_ w "r" "2" "50") "ok 2 1024"

def test_store_reserve (t : T) : IO Unit := do
  let w ← World.new t (name := "r1")
  discard <| op w ["reserve", "4", "0"]
  -- 6 cores wait for the user (held); a younger 2-core request runs past it, with no estimate
  has (← try_ w "big" "6") "wait 4 "
  eq (← try_ w "small" "2") "ok 2 1024"
  eq (← lsHead w) "8 0.00 16777216 16777216 8 16777216 0 4 0"
  discard <| op w ["reserve", "0", "0"]
  eq (← try_ w "big" "6") "ok 6 1024"
  -- the cap and the reservation are apart
  let w ← World.new t (name := "r2")
  discard <| op w ["cap", "6", "-"]
  discard <| op w ["reserve", "4", "0"]
  discard <| op w ["reserve", "0", "0"]
  eq (← ledger w).cap (some 6, none)
  eq (← ledger w).res (0, 0)
  -- a reservation larger than the machine is clamped when shown
  discard <| op w ["reserve", "20", "999999999999"]
  has (← op w ["ls"]).out " 0 8 16777216\n"
  eq (← op w ["reserve", "x", "0"]).code 2

def test_store_an_exclusive_head_keeps_its_place_through_unclaimed_use_then_yields (t : T) : IO Unit := do
  let w ← World.new t
  -- 4 busy cores that no claim explains: 3 past the noise floor
  w.sample.set { IDLE with busy := 400 }
  let try2 (now : Int) (id cores : String) (est := "-") : IO String := do
    w.now.set now
    return strip (← op w ["try", id, cores, "1024", est, "t", "1000", "w", "cmd"]).out
  let ticket (now : Int) (id : String) : IO String := do
    w.now.set now
    return ((splitlines (← op w ["ls"]).out).find? (·.startsWith s!"q {id} ")).getD ""
  eq (← try2 5000 "bench" "all") "wait 5 16777216 0"
  -- no claim, and unclaimed use keeps it off: its clock starts
  eq (← ticket 5000 "bench") "q bench 5000 all 0 @5000 w"
  -- it keeps its place: no estimate waits, and with no claim its shadow is now, so no estimate is short enough
  eq (← try2 5000 "small" "2") "wait 5 16777216 1"
  eq (← try2 5000 "quick" "2" "50") "wait 5 16777216 1"
  -- its own tries keep the clock
  eq (← try2 5300 "bench" "all") "wait 5 16777216 0"
  eq (← ticket 5300 "bench") "q bench 5000 all 0 @5000 w"
  -- ten minutes on it has yielded: held, so it blocks no one (the oldest waiter behind it runs)
  eq (← try2 5600 "quick" "2" "50") "ok 2 1024"
  -- a claim is live: the clock stops, and it is a head again
  eq (← try2 5601 "bench" "all") "wait 5 16776192 0"
  eq (← ticket 5601 "bench") "q bench 5000 all 0 w"
  eq (← try2 5601 "tiny" "1") "wait 5 16776192 2"
  has (← op w ["ls"]).out " 5600 ~50 w cmd"

/-- `hold`: the claim gains a holder, which keeps it alive past its 15 minutes, and the minutes keep it alive past the
holder. A timed claim the job takes over
late has lapsed, and `hold` fails, as for a claim whose holder died or one never made. -/
def test_store_hold_adds_a_holder_and_fails_on_a_lapsed_claim (t : T) : IO Unit := do
  let w ← World.new t (now := 1000)
  w.live.modify (· ++ [(4242, "s42")])
  eq (strip (← op w ["try", "r", "1", "1024", "60", "t", "60", "w", "a b  c"]).out) "ok 1 1024"
  eq (← claimLine w "r") "c r 1 1024 1000 60 1900 - w a b  c"
  -- the job starts within the 15 minutes: its pid holds the claim, past them too
  w.now.set 1899
  eq (← op w ["hold", "r", "4242"]).out "1 1024 0\n"
  eq (← claimLine w "r") "c r 1 1024 1000 60 1900 4242@s42 w a b  c"
  w.now.set 5000
  discard <| op w ["ls"]
  eq (← claimLine w "r") "c r 1 1024 1000 60 1900 4242@s42 w a b  c"
  -- the job starts after them: the claim lapsed, the job is told
  w.now.set 1000
  eq (← try_ w "s" "1") "ok 1 1024"
  w.now.set 1901
  let r ← op w ["hold", "s", "4242"]
  eq r.code 3; has r.err "no claim s"
  eq (← claimLine w "s") ""
  -- a claim whose holder died, and one never made
  seed w fun l => { l with claims := l.claims ++ [{ id := "d", cores := 1, mem_kb := 1024, start := 1000, holders := [⟨4343, "s43"⟩], who := "w", cmd := "c" }] }
  eq (← op w ["hold", "d", "4242"]).code 3
  eq (← claimLine w "d") ""
  eq (← op w ["hold", "none", "4242"]).code 3
  eq (← op w ["hold", "../x", "4242"]).code 2
  eq (← op w ["hold", "r", "x"]).code 2
  -- a pid that does not run
  eq (← op w ["hold", "r", "4343"]).code 2
  eq (← claimLine w "r") "c r 1 1024 1000 60 1900 4242@s42 w a b  c"
  -- a try held by a pid records its start time
  w.now.set 2000
  eq (strip (← op w ["try", "p", "1", "1024", "-", "4242", "60", "w", "c"]).out) "ok 1 1024"
  eq (← claimLine w "p") "c p 1 1024 2000 - - 4242@s42 w c"
  eq (← op w ["try", "q", "1", "1024", "-", "4343", "60", "w", "c"]).code 2
  -- a holder that ends before the claim's time leaves it to its time, and is no longer listed
  eq (strip (← op w ["try", "e", "1", "1024", "-", "t", "60", "w", "c"]).out) "ok 1 1024"
  eq (← op w ["hold", "e", "4242"]).out "1 1024 0\n"
  w.live.modify (·.filter (·.1 != 4242))
  w.now.set 2899
  discard <| op w ["ls"]
  eq (← claimLine w "e") "c e 1 1024 2000 - 2900 - w c"
  w.now.set 2901
  discard <| op w ["ls"]
  eq (← claimLine w "e") ""

/-- `hold <id> t`: a timed claim's 15 minutes start again, so a long sync keeps a remote claim; a lapsed claim is not
renewed, and a claim held by a pid is kept as it is. -/
def test_store_hold_t_renews_a_timed_claim_and_fails_on_a_lapsed_one (t : T) : IO Unit := do
  let w ← World.new t (now := 1000)
  w.live.modify (· ++ [(4242, "s42")])
  eq (strip (← op w ["try", "r", "1", "1024", "60", "t", "60", "w", "a b  c"]).out) "ok 1 1024"
  w.now.set 1800
  eq (← op w ["hold", "r", "t"]).code 0
  eq (← claimLine w "r") "c r 1 1024 1000 60 2700 - w a b  c"
  -- past the first expiry it still holds
  w.now.set 2000
  discard <| op w ["ls"]
  eq (← claimLine w "r") "c r 1 1024 1000 60 2700 - w a b  c"
  -- the job's pid then holds it too, and a late renewal leaves it as it is, its time and its pid
  w.now.set 2600
  eq (← op w ["hold", "r", "4242"]).code 0
  w.now.set 2650
  eq (← op w ["hold", "r", "t"]).code 0
  eq (← claimLine w "r") "c r 1 1024 1000 60 2700 4242@s42 w a b  c"
  -- a lapsed claim is not renewed
  w.now.set 1000
  eq (← try_ w "s" "1") "ok 1 1024"
  w.now.set 1901
  let r ← op w ["hold", "s", "t"]
  eq r.code 3; has r.err "no claim s"
  eq (← claimLine w "s") ""

def test_store_the_ledger_file (t : T) : IO Unit := do
  let w ← World.new t
  eq (← try_ w "r" "1" "60") "ok 1 1024"
  eq ((splitlines (← readF [w.dir, "ledger"])).take 4) ["claim-ledger 1", "cap - -", "reserve 0 0", "off 0"]
  eq (← exists_ (w.dir ++ "/ledger.tmp")) false
  -- another version is an error, and its file is left as it is
  put (w.dir ++ "/ledger") "claim-ledger 2\n"
  let r ← op w ["ls"]
  eq r.code 1; has r.err "claim-ledger 2"
  eq (← op w ["try", "s", "1", "1024", "-", "t", "60", "w", "c"]).code 1
  eq (← readF [w.dir, "ledger"]) "claim-ledger 2\n"

/-- This machine's own readings and process table, as `claim` reads them (macOS's on macOS). The `ps` reading is macOS's,
and is also tried where Linux's `ps` has `lstart`. -/
def test_store_this_machines_readings (t : T) : IO Unit := do
  let s ← IO.ofExcept (← if System.Platform.isOSX then System.sampleDarwin else System.sampleLinux)
  unless s.ncpu ≥ 1 && s.total_kb > 0 && s.avail_kb ≥ 0 && s.busy ≥ 0 do fail s!"reading {repr s}"
  let me := (← IO.Process.getPID).toNat
  let some ps ← (if System.Platform.isOSX then System.procsDarwin else System.procsLinux) [me, 999999999] | fail "no process table"
  eq (ps.map (·.1)) [me]
  unless ps.all (!·.2.isEmpty) do fail s!"start times {ps}"
  if !System.Platform.isOSX && (← t.exec ["ps", "-o", "pid=", "-o", "lstart=", "-p", toString me]).code == 0 then
    let some ps ← System.procsDarwin [me, 999999999] | fail "no process table from ps"
    eq (ps.map (·.1)) [me]

/-- The real Host's job: its exit code, exactly this process's environment, and 127 for a command that is not there. -/
def test_store_the_real_host_runs_a_job (t : T) : IO Unit := do
  let h := System.host (t.d ++ "/.state/claim") none
  let envTo (f : String) : String := s!"env | LC_ALL=C sort > {shquote (t.d ++ "/" ++ f)}"
  eq (← h.spawn { argv := ["sh", "-c", envTo "job" ++ "; exit 7"], started := fun _ => pure () }) 7
  discard <| IO.Process.output { cmd := "sh", args := #["-c", envTo "here"] }
  eq (← readF [t.d, "job"]) (← readF [t.d, "here"])
  eq (← h.spawn { argv := [t.d ++ "/no-such-command"], started := fun _ => pure () }) 127

def tests : List Case := [
  ("test_store_the_real_host_runs_a_job", test_store_the_real_host_runs_a_job),
  ("test_store_50_parallel_tries_grant_exactly_4", test_store_50_parallel_tries_grant_exactly_4),
  ("test_store_50_parallel_exclusive_tries_one_winner", test_store_50_parallel_exclusive_tries_one_winner),
  ("test_store_an_op_waits_for_the_lock_and_a_killed_holder_frees_it", test_store_an_op_waits_for_the_lock_and_a_killed_holder_frees_it),
  ("test_store_a_failed_reading_is_retried_then_an_error", test_store_a_failed_reading_is_retried_then_an_error),
  ("test_store_dead_claims_are_not_counted", test_store_dead_claims_are_not_counted),
  ("test_store_older_ticket_holds_back_younger", test_store_older_ticket_holds_back_younger),
  ("test_store_a_ticket_lapses_at_its_own_expiry", test_store_a_ticket_lapses_at_its_own_expiry),
  ("test_store_never_off_and_bad_size", test_store_never_off_and_bad_size),
  ("test_store_exclusive_all", test_store_exclusive_all),
  ("test_store_backfill", test_store_backfill),
  ("test_store_an_old_claim_without_an_estimate_blocks_only_a_head_that_needs_its_cores", test_store_an_old_claim_without_an_estimate_blocks_only_a_head_that_needs_its_cores),
  ("test_store_reserve", test_store_reserve),
  ("test_store_an_exclusive_head_keeps_its_place_through_unclaimed_use_then_yields", test_store_an_exclusive_head_keeps_its_place_through_unclaimed_use_then_yields),
  ("test_store_hold_adds_a_holder_and_fails_on_a_lapsed_claim", test_store_hold_adds_a_holder_and_fails_on_a_lapsed_claim),
  ("test_store_hold_t_renews_a_timed_claim_and_fails_on_a_lapsed_one", test_store_hold_t_renews_a_timed_claim_and_fails_on_a_lapsed_one),
  ("test_store_the_ledger_file", test_store_the_ledger_file),
  ("test_store_this_machines_readings", test_store_this_machines_readings)]

end Claims.Tests.Store
