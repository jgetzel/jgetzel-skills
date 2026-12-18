import ClaimTests.Job

/-! `claim drain`: the machine turned off with its deadline, the wait for its claims, the stop at the deadline (TERM, then KILL
after the grace period), the exit code 75 of what was stopped, a remote machine's drain. The cases that need no real signals
run in-process on the fake world (its clock set by the test, its process groups recorded, not signalled); the others run the
built `claim` with jobs in sessions of their own. -/

namespace Claims.Tests.Drain
open Claims Claims.Tests Claims.Tests.Cli Claims.Tests.Job

#guard (Drain.parseWhen "10m").toOption == some (.after 600)
#guard (Drain.parseWhen "90s").toOption == some (.after 90)
#guard (Drain.parseWhen "1500ms").toOption == some (.after 2)
#guard (Drain.parseWhen "0s").toOption == some (.after 0)
#guard (Drain.parseWhen "07:30").toOption == some (.clock 27000)
#guard (Drain.parseWhen "7:30").toOption == some (.clock 27000)
#guard (Drain.parseWhen "23:59").toOption == some (.clock 86340)
#guard (Drain.parseWhen "24:00").toOption == none
#guard (Drain.parseWhen "12:5").toOption == none
#guard (Drain.parseWhen "tomorrow").toOption == none
#guard Drain.secondsUntil 3600 7200 == 3600
#guard Drain.secondsUntil 7200 3600 == 82800
#guard Drain.secondsUntil 3600 3600 == 86400
#guard Drain.secondsUntil 86399 0 == 1
#guard Drain.parseTimeOfDay "13:05:09\n" == some 47109
#guard Drain.parseTimeOfDay "13:05" == none

private def drained : Ledger :=
  { off := true, drain := some 77,
    claims := [{ id := "a", cores := 1, mem_kb := 2, start := 3, holders := [⟨4, "s"⟩], who := "w", cmd := "c", stopped := true },
               { id := "b", cores := 1, mem_kb := 2, start := 3, expires := some 9, who := "w", cmd := "c" }] }

#guard drained.print == "claim-ledger 1\ncap - -\nreserve 0 0\noff 1\ndrain 77\nc a 1 2 3 - - 4@s w c\nc b 1 2 3 - 9 - w c\ns a\n"
#guard (Ledger.parse drained.print).toOption == some drained
#guard (Ledger.parse "claim-ledger 1\ncap - -\nreserve 0 0\noff 1\ns a\n").toOption == none
private def lsOfDrain : Ls :=
  { ncpu := 2, busy := 0, total_kb := 3, avail_kb := 3, cap_cores := 2, cap_mem_kb := 3, off := true, drain := some 5 }

#guard (parseLs lsOfDrain.text).bind (·.drain) == some 5
#guard (parseLs { lsOfDrain with drain := none }.text).bind (·.drain) == none

/-- A drain of the world's machine in the background, polling every 100 ms: its world, whose `out` and `err` are its own, and
its exit code to come. -/
def bgDrain (w : World) (args : List String) : IO (World × Task (Except IO.Error UInt32)) := do
  let w ← w.fresh
  let task ← IO.asTask (Claims.cli w.host (["drain", "here", "--poll", "100ms"] ++ args)) .dedicated
  return (w, task)

/-- The ledger file's text, "" before there is one. -/
def ledgerText (w : World) : IO String := return (← slurp (w.dir ++ "/ledger")).getD ""

/-- A process the fake world knows, as a claim's holder. -/
def holder (w : World) (pid : Nat) (id : String) : IO Unit := do
  w.live.modify (· ++ [(pid, s!"s{pid}")])
  has (← op w ["try", id, "2", "1024", "-", toString pid, "60", "w", "cmd"]).out "ok 2"

/-- A drain turns the machine off, with its deadline, at once: a new claim finds it off, `claim` shows it draining and its
deadline, and the drain is done when the claims end, with no signal sent. The machine stays off until `on`. -/
def test_drain_refuses_new_claims_and_ends_with_the_claims (t : T) : IO Unit := do
  let w ← World.new t
  holder w 4242 "hog"
  let (d, task) ← bgDrain w ["--deadline", "10m"]
  until_ do return subIn (← ledgerText w) "drain 1000600\n"
  has (← ledgerText w) "off 1\n"
  let r ← claim w ["run", "--cores", "1", "--", "echo", "ran"]
  eq r.code 255; hasnt r.stdout "ran"; has r.stderr "here: off"
  let r ← claim w ["take", "--no-wait"]
  eq r.code 255; has r.stdout "off "
  has (← claim w []).stdout "here: off, draining, deadline in 10m, 2 of 8 cores claimed"
  let j := (← claim w ["--json", "here"]).stdout
  has j "\"drain_deadline\":1000600"; has j "\"draining\":true"; has j "\"off\":true"
  eq (← IO.hasFinished task) false
  discard <| op w ["drop", "hog"]
  eq (← Claims.Tests.Cli.ended task) 0
  eq (strip (← d.out.get)) "here: drained"
  has (← d.err.get) "claim: drain here: off, deadline in 10m, 1 claims to wait for"
  eq (← w.signalled.get) []
  eq (← claim w ["run", "--cores", "1", "--", "echo", "ran"]).code 255
  eq ((splitlines (← claim w []).stdout).headD "") "here: off (drained)"
  let j := (← claim w ["--json", "here"]).stdout
  has j "\"drain_deadline\":1000600"; has j "\"draining\":false"
  eq (← claim w ["on", "here"]).code 0
  hasnt (← ledgerText w) "drain"
  hasnt (← claim w []).stdout "drain"
  eq (strip (← claim w ["run", "--cores", "1", "--", "echo", "ran"]).stdout) "ran"

/-- At the deadline the claims left are stopped: TERM to their holders' process groups; a holder that has not ended when the
grace period is over gets KILL. The jobs of the stopped claims are marked drained, so `wait` says so whatever killed them. -/
def test_drain_term_then_kill_after_the_grace (t : T) : IO Unit := do
  let w ← World.new t
  holder w 4242 "a"
  holder w 4343 "b"
  for (j, c, p) in [("a.1", "a", 4242), ("b.1", "b", 4343)] do
    mkdir s!"{w.dir}/jobs/{j}"
    put s!"{w.dir}/jobs/{j}/claim" (c ++ "\n")
    put s!"{w.dir}/jobs/{j}/pid" s!"{p} s{p}\n"
  let (d, task) ← bgDrain w ["--deadline", "10m", "--grace", "30s"]
  until_ do return subIn (← ledgerText w) "drain 1000600\n"
  eq (← w.signalled.get) []
  w.now.set 1000601
  until_ do return (← w.signalled.get).length == 2
  eq (← w.signalled.get) [("TERM", 4242), ("TERM", 4343)]
  has (← ledgerText w) "s a\ns b\n"
  eq (← exists_ (w.dir ++ "/jobs/a.1/drained")) true
  eq (← exists_ (w.dir ++ "/jobs/b.1/drained")) true
  -- a holder's claim is stopped: no new holder joins it, and nothing renews it
  eq (← op w ["hold", "a", "4242"]).code 3
  eq (← op w ["renew", "a", "60"]).code 3
  eq (← op w ["unhold", "a", "4242"]).out "0 1\n"
  w.live.modify (·.filter (·.1 != 4242))
  w.now.set 1000620
  eq (← IO.hasFinished task) false
  eq (← w.signalled.get).length 2
  w.now.set 1000632
  until_ do return (← w.signalled.get).length == 3
  eq (← w.signalled.get) [("TERM", 4242), ("TERM", 4343), ("KILL", 4343)]
  w.live.modify (·.filter (·.1 != 4343))
  eq (← Claims.Tests.Cli.ended task) 0
  eq (strip (← d.out.get)) "here: drained (stopped 2 claims, killed 1 process groups)"
  let r ← claim w ["wait", "--json", "b.1"]
  eq r.code 75; eq r.stdout "{\"v\":1,\"state\":\"drained\",\"rc\":75}\n"; has r.stderr "was stopped: its machine was drained"
  eq (← claim w ["wait", "a.1"]).code 75
  eq (← rows w "c").length 0

/-- `claim on` while a drain waits ends it: the drain says so and exits 1, and does not turn the machine off again. -/
def test_drain_ended_by_on (t : T) : IO Unit := do
  let w ← World.new t
  holder w 4242 "hog"
  let (d, task) ← bgDrain w ["--deadline", "10m"]
  until_ do return subIn (← ledgerText w) "off 1\n"
  eq (← claim w ["on", "here"]).code 0
  eq (← Claims.Tests.Cli.ended task) 1
  has (← d.err.get) "claim on ended the drain"
  eq (← d.out.get) ""
  hasnt (← ledgerText w) "off 1"; hasnt (← ledgerText w) "drain"
  eq (← w.signalled.get) []
  eq (strip (← claim w ["run", "--cores", "1", "--", "echo", "ran"]).stdout) "ran"

/-- Claims still held after KILL are an error, not "drained": nothing is printed on stdout and the exit code is 1. -/
def test_drain_claims_left_after_kill_are_an_error (t : T) : IO Unit := do
  let w ← World.new t
  holder w 4242 "a"
  let (d, task) ← bgDrain w ["--deadline", "10m", "--grace", "30s"]
  until_ do return subIn (← ledgerText w) "drain 1000600\n"
  w.now.set 1000601
  until_ do return (← w.signalled.get).length == 1
  w.now.set 1000632
  until_ do return (← w.signalled.get).length == 2
  eq (← w.signalled.get) [("TERM", 4242), ("KILL", 4242)]
  w.now.set 1000640
  eq (← Claims.Tests.Cli.ended task) 1
  has (← d.err.get) "1 claims are still held after KILL"
  eq (← d.out.get) ""

/-- The last holder to leave with `keep` times the claim in the same step, so a claim whose own time ran out while it was held is
kept, not cleaned between the leaving and the timing. -/
def test_unhold_with_keep_times_the_claim_at_once (t : T) : IO Unit := do
  let w ← World.new t
  discard <| claim w ["take", "--id", "k", "--ttl", "60s"]
  w.live.modify (· ++ [(4242, "s4242"), (4343, "s4343")])
  eq (← op w ["hold", "k", "4242"]).out "2 2097152 0\n"
  eq (← op w ["hold", "k", "4343"]).out "2 2097152 1\n"
  w.now.set 1001000
  eq (← op w ["unhold", "k", "4242", "120"]).out "1 0\n"
  eq (← op w ["unhold", "k", "4343", "120"]).out "0 0\n"
  has (← ledgerText w) " 1001120 - take take\n"
  w.now.set 1001100
  has (← ledgerText w) "c k 2 2097152 1000000 - 1001120 - "
  eq (← op w ["unhold", "k", "4343", "0"]).code 2

/-- The ops: `stop` ends the claims no process holds and marks the others, `on` lifts the drain. -/
def test_drain_ops_stop_and_on (t : T) : IO Unit := do
  let w ← World.new t
  holder w 4242 "a"
  discard <| claim w ["take", "--id", "kept"]
  eq (← op w ["drain", "5000"]).out "2\n"
  eq (← op w ["draining"]).out "2 5000\n"
  eq (← op w ["stop"]).out "4242\na kept\n"
  eq (← rows w "c").length 1
  eq (← op w ["stop"]).out "4242\na\n"
  eq (← op w ["drain", "x"]).code 2
  discard <| op w ["on"]
  eq (← op w ["draining"]).out "1 -\n"
  hasnt (← ledgerText w) "drain"
  has (← ledgerText w) "s a\n"

/-- `--deadline HH:MM` is the next such time on the machine's clock. -/
def test_drain_clock_deadline (t : T) : IO Unit := do
  let w ← World.new t
  let r ← claim w ["drain", "here", "--deadline", "12:00"]
  eq r.code 0
  let some d := ((← ledgerText w).splitOn "\n").findSome? (fun l => match words l with | ["drain", d] => d.toNat? | _ => none)
    | fail "no drain row"
  if d ≤ 1000000 || d > 1000000 + 86400 then fail s!"deadline {d} is not within a day of now"
  eq (← claim w ["drain", "here", "--deadline", "25:00"]).code 2
  eq (← claim w ["drain", "here", "--grace", "x"]).code 2
  eq (← claim w ["drain"]).code 2
  eq (← claim w ["drain", "nowhere"]).code 1

/-- Kills the processes of a test that failed half way: the pids given, those in the files of the test's dir, and the
process groups of the detached jobs' supervisors. -/
def killJobs (t : T) (pids files : List String) : IO Unit := do
  let mut all := pids
  for f in files do
    if let some s ← slurp (t.d ++ "/" ++ f) then all := all ++ [strip s]
  for p in all do discard <| t.exec ["kill", "-9", p]
  let jobs := t.d ++ "/.state/claim/jobs"
  if ← System.FilePath.pathExists jobs then
    for e in ← System.FilePath.readDir jobs do
      if let some s ← slurp (e.path.toString ++ "/pid") then
        if let some sup := (words s).head? then discard <| t.exec ["sh", "-c", "kill -9 -- -$0 2>/dev/null", sup]

/-- A foreground job and a detached one are stopped at the deadline and exit 75, and `wait` says drained; the machine stays
off afterwards. -/
def test_drain_stops_a_foreground_and_a_detached_job (t : T) : IO Unit := do
  let b ← bin
  let loop (name : String) := s!"echo $$ > {name}; while :; do sleep 0.05; done"
  let fg ← t.start (setsid := true) [b, "run", "--cores", "1", "--", "sh", "-c", loop "fgpid"]
  try
    let det ← t.exec [b, "run", "--detach", "--cores", "1", "--", "sh", "-c", loop "dpid"] (cwd := some t.d)
    eq det.code 0
    let jid := strip det.stdout
    until_ (exists_ (t.d ++ "/fgpid"))
    until_ (exists_ (t.d ++ "/dpid"))
    let r ← t.exec [b, "drain", "here", "--deadline", "1s", "--grace", "20s", "--poll", "200ms", "--json"]
    eq r.code 0
    has r.stdout "\"machine\":\"here\",\"state\":\"drained\""; has r.stdout "\"stopped\":2,\"killed\":0}"
    let code ← IO.mkRef (none : Option UInt32)
    until_ do code.set (← fg.tryWait); return (← code.get).isSome
    eq (← code.get) (some 75)
    has (← readF [t.d, "out"]) "this machine was drained"
    let w ← t.exec [b, "wait", "--json", jid]
    eq w.code 75; eq w.stdout "{\"v\":1,\"state\":\"drained\",\"rc\":75}\n"
    eq (← t.exec [b, "wait", jid]).code 75
    for p in ["fgpid", "dpid"] do
      eq (← running ((strip (← readF [t.d, p])).toNat?.getD 0)) false
    eq (← t.exec [b, "run", "--cores", "1", "--", "true"]).code 255
    has (← t.exec [b, "here"]).stdout "here: off (drained)"
    eq (← t.exec [b, "on", "here"]).code 0
    eq (← t.exec [b, "run", "--cores", "1", "--", "true"]).code 0
  finally
    killJobs t [fg.pid.toNat.repr] ["fgpid", "dpid"]

/-- A job that ignores TERM is sent KILL when the grace period is over, supervisor and all, and still waits as drained. -/
def test_drain_kills_a_job_that_ignores_term (t : T) : IO Unit := do
  let b ← bin
  let det ← t.exec [b, "run", "--detach", "--cores", "1", "--", "sh", "-c",
    "trap '' TERM; echo $ > dpid; while :; do sleep 0.05; done"] (cwd := some t.d)
  eq det.code 0
  let jid := strip det.stdout
  try
    until_ (exists_ (t.d ++ "/dpid"))
    let r ← t.exec [b, "drain", "here", "--deadline", "1s", "--grace", "1s", "--poll", "200ms", "--json"]
    eq r.code 0
    has r.stdout "\"stopped\":1,\"killed\":1}"
    has r.stderr "grace over: KILL to 1 process groups"
    eq (← exists_ (t.d ++ "/.state/claim/jobs/" ++ jid ++ "/rc")) false
    let w ← t.exec [b, "wait", "--json", jid]
    eq w.code 75; eq w.stdout "{\"v\":1,\"state\":\"drained\",\"rc\":75}\n"
    eq (← running ((strip (← readF [t.d, "dpid"])).toNat?.getD 0)) false
  finally
    killJobs t [] ["dpid"]

/-- A drain of another machine runs there, through its transport: it is off with its deadline, its claim is stopped, and the
answer names the machine. -/
def test_drain_a_remote_machine (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop"]
  seedFar t "laptop" "f1"
  let r ← claim w ["drain", "laptop", "--deadline", "1s", "--grace", "1s", "--poll", "200ms"]
  eq r.code 0
  eq (strip r.stdout) "laptop: drained (stopped 1 claims)"
  has r.stderr "claim: drain laptop: off, deadline in "
  let led ← readF [t.d, "far", "laptop", "claim", "ledger"]
  has led "off 1\n"; has led "\ndrain "; hasnt led "\nc "
  let j ← claim w ["--json", "laptop"]
  has j.stdout "\"drain_deadline\":"; has j.stdout "\"off\":true"
  has (← claim w ["laptop"]).stdout "laptop: off (drained)"
  let r ← claim w ["run", "--on", "laptop", "--cores", "1", "--", "true"]
  eq r.code 255; has r.stderr "laptop: off"
  let r ← claim w ["drain", "laptop", "--deadline", "1s", "--json"]
  eq r.code 0; has r.stdout "{\"v\":1,\"machine\":\"laptop\",\"state\":\"drained\",\"deadline\":"; has r.stdout ",\"stopped\":0,\"killed\":0}"
  eq (← claim w ["on", "laptop"]).code 0
  hasnt (← readF [t.d, "far", "laptop", "claim", "ledger"]) "drain"
  eq (← claim w ["run", "--on", "laptop", "--cores", "1", "--", "true"]).code 0

def tests : List Case := [
  ("test_drain_refuses_new_claims_and_ends_with_the_claims", test_drain_refuses_new_claims_and_ends_with_the_claims),
  ("test_drain_term_then_kill_after_the_grace", test_drain_term_then_kill_after_the_grace),
  ("test_drain_ended_by_on", test_drain_ended_by_on),
  ("test_drain_claims_left_after_kill_are_an_error", test_drain_claims_left_after_kill_are_an_error),
  ("test_unhold_with_keep_times_the_claim_at_once", test_unhold_with_keep_times_the_claim_at_once),
  ("test_drain_ops_stop_and_on", test_drain_ops_stop_and_on),
  ("test_drain_clock_deadline", test_drain_clock_deadline),
  ("test_drain_stops_a_foreground_and_a_detached_job", test_drain_stops_a_foreground_and_a_detached_job),
  ("test_drain_kills_a_job_that_ignores_term", test_drain_kills_a_job_that_ignores_term),
  ("test_drain_a_remote_machine", test_drain_a_remote_machine)]

end Claims.Tests.Drain
