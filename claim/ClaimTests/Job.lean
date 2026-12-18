import ClaimTests.Cli

/-! `claim run`'s job: its holders, the signals `claim run` passes on, runs inside a claim an ancestor holds. The built
`claim` runs where a test needs a process of its own; its ledger is the world's. -/

namespace Claims.Tests.Job
open Claims Claims.Tests Claims.Tests.Cli

#guard Sample.statPpid "12 (a b) c) S 34 12 12 0" == some 34
#guard Sample.ancestry (fun p => [(9, 7), (7, 3), (3, 1)].lookup p) 9 64 == [7, 3]
#guard Sample.ancestry (fun p => [(9, 9)].lookup p) 9 64 == []
#guard Sample.psParents "  9  7\n 7 3\nx\n" == [(9, 7), (7, 3)]

/-- Whether a process runs. -/
def alive (pid : Nat) : IO Bool := return (← IO.Process.output { cmd := "kill", args := #["-0", toString pid] }).exitCode == 0

/-- The `c` row of claim `id` as the built `claim` sees this machine's processes, or "". -/
def row (t : T) (id : String) : IO String := do
  let r ← t.exec [← bin, "op", "here", "ls"]
  return ((splitlines r.stdout).find? (·.startsWith s!"c {id} ")).getD ""

/-- A process the test starts, in the world's process table with its real start time. -/
def known (w : World) (pid : Nat) : IO Unit := do
  let some st := (← System.procs [pid]).bind (·.lookup pid) | fail s!"no process {pid}"
  w.live.modify (· ++ [(pid, st)])

/-- A claim `x` held by a shell that waits for the file `start`, then runs the built `claim run -- job`: the shell. -/
def parentWithClaim (t : T) (w : World) (job : String) :
    IO (IO.Process.Child { stdin := .null, stdout := .inherit, stderr := .inherit }) := do
  let p ← t.start ["sh", "-c", s!"while [ ! -e start ]; do sleep 0.05; done; {shquote (← bin)} run -- sh -c {shquote job}; echo $?"]
  known w p.pid.toNat
  eq (← op w ["try", "x", "1", "1024", "-", toString p.pid, "60", "w", "cmd"]).out "ok 1 1024\n"
  put (t.d ++ "/start") ""
  return p

/-- The job's pid and its parent's (`claim run`), once the job has written them to `pids`. -/
def pids (t : T) : IO (Nat × Nat) := do
  until_ (exists_ (t.d ++ "/pids"))
  until_ do return (words (← readF [t.d, "pids"])).length == 2
  let [some j, some c] := (words (← readF [t.d, "pids"])).map String.toNat? | fail s!"pids: {← readF [t.d, "pids"]}"
  return (j, c)

/-- A `claim run` killed with -9 leaves its job running and holding the claim: the claim ends with the job. -/
def test_job_kill9_of_claim_run_keeps_the_claim_while_the_job_lives (t : T) : IO Unit := do
  let w ← World.new t
  let p ← parentWithClaim t w "echo $$ $PPID > pids; while [ ! -e go ]; do sleep 0.05; done"
  let (job, cr) ← pids t
  try
    until_ do let r ← row t "x"; return subIn r s!"p{job}@" && subIn r s!"p{cr}@" && subIn r s!"p{p.pid}@"
    discard <| t.exec ["kill", "-9", toString p.pid, toString cr]
    discard <| p.wait
    until_ do return !(← alive cr)
    eq (← alive job) true
    has (← row t "x") s!"p{job}@"
    put (t.d ++ "/go") ""
    until_ do return (← row t "x").isEmpty
  finally
    discard <| t.exec ["kill", "-9", toString job]

/-- A TERM sent to `claim run` alone reaches the job; `claim run` waits for it, and the claim ends with them. -/
def test_job_term_to_claim_run_reaches_the_job (t : T) : IO Unit := do
  let w ← World.new t
  let p ← parentWithClaim t w "trap 'echo term > termed; exit 5' TERM; echo $$ $PPID > pids; while :; do sleep 0.05; done"
  let (job, cr) ← pids t
  try
    until_ do return subIn (← row t "x") s!"p{job}@"
    discard <| t.exec ["kill", "-9", toString p.pid]
    discard <| p.wait
    discard <| t.exec ["kill", "-TERM", toString cr]
    until_ do return !(← alive cr)
    eq (← readF [t.d, "termed"]) "term\n"
    eq (← alive job) false
    eq (← row t "x") ""
  finally
    discard <| t.exec ["kill", "-9", toString job]

/-- A run inside a claim an ancestor holds runs in it at once, with its size and id: no claim of its own, no wait, though the
machine is off. -/
def test_job_a_nested_run_neither_waits_nor_claims (t : T) : IO Unit := do
  let w ← World.new t
  let b := shquote (← bin)
  let inner := s!"echo inner {"{{"}cores}} {"{{"}mem}} {"{{"}claim}}; {b} op here ls"
  let r ← claim w ["run", "--cores", "2", "--mem", "1", "--", "sh", "-c",
    s!"{b} op here off >/dev/null; {b} run -- sh -c {shquote inner}; echo rc=$?"]
  eq r.code 0
  let id := s!"sh-{← IO.Process.getPID}-1000000"
  has r.stdout s!"inner 2 1024 {id}\n"
  has r.stdout "rc=0\n"
  eq ((splitlines r.stdout).filter (·.startsWith "c ")).length 1
  eq (← rows w "c").length 0

/-- A holder is a pid and its start time: a pid that now runs another process holds nothing. -/
def test_job_a_reused_pid_holds_nothing (t : T) : IO Unit := do
  let w ← World.new t
  w.live.modify (· ++ [(4242, "s1")])
  eq (← op w ["try", "a", "1", "1024", "-", "4242", "60", "w", "c"]).out "ok 1 1024\n"
  eq (← op w ["held", "4343", "4242"]).out "a 1 1024\n"
  eq (← op w ["hold", "a", "4242"]).out "1 1024 0\n"
  w.live.modify fun ps => ps.map fun (p, s) => if p == 4242 then (p, "s2") else (p, s)
  eq (← op w ["held", "4242"]).out ""
  eq (← rows w "c").length 0
  eq (← op w ["held", "x"]).code 2


/-- Epoch seconds now. -/
def realNow : IO Int := (System.host "/nonexistent" none).now

/-- The `c` row of claim `id` in the world's ledger, cleaned at the world's time. -/
def cRow (w : World) (id : String) : IO String :=
  return ((← rows w "c").find? (·.startsWith s!"c {id} ")).getD ""

/-- A claim taken lives for its time from its grant, held by no process, and lapses then. -/
def test_take_lives_for_its_ttl (t : T) : IO Unit := do
  let w ← World.new t
  let r ← claim w ["take", "--cores", "2", "--mem", "1", "--ttl", "60s", "--who", "me"]
  eq r.code 0
  let id := s!"me-{← IO.Process.getPID}-1000000"
  eq r.stdout s!"here {id}\n"
  has (← cRow w id) s!"c {id} 2 1048576 t1000060 1000000 "
  w.now.set 1000059
  has (← cRow w id) s!"c {id} "
  w.now.set 1000061
  eq (← cRow w id) ""
  let j ← claim w ["take", "--json", "--id", "j1"]
  eq j.stdout "{\"v\":1,\"machine\":\"here\",\"id\":\"j1\",\"cores\":2,\"mem_kb\":2097152,\"expires\":1000961}\n"
  eq (← claim w ["take", "--cores", "9"]).code 255
  eq (← claim w ["take", "--ttl", "0s"]).code 2
  eq (← claim w ["take", "--id", "../x"]).code 2

/-- `run --claim` runs under a taken claim with its size, this process and the job holding it, and drops it at the end;
`--keep` times it anew instead. A claim that is gone never runs the job. -/
def test_take_run_claim_consumes_or_keeps (t : T) : IO Unit := do
  let w ← World.new t
  let b := shquote (← bin)
  discard <| claim w ["take", "--cores", "3", "--mem", "1", "--id", "c1"]
  let r ← claim w ["run", "--claim", "c1", "--", "sh", "-c", s!"echo {"{"}cores} {"{"}mem} {"{"}claim} $$; {b} op here ls"]
  eq r.code 0
  let job := (words ((splitlines r.stdout).headD "")).getD 3 ""
  has r.stdout s!"3 1024 c1 {job}\n"
  has r.stdout s!"c c1 3 1048576 p{← IO.Process.getPID}@"
  has r.stdout s!",p{job}@"
  eq (← cRow w "c1") ""
  discard <| claim w ["take", "--id", "c2", "--ttl", "60s"]
  eq (← claim w ["run", "--claim", "c2", "--keep", "--ttl", "120s", "--", "sh", "-c", "exit 4"]).code 4
  has (← cRow w "c2") "c c2 2 2097152 t1000120 "
  w.now.set 1000121
  eq (← cRow w "c2") ""
  let r ← claim w ["run", "--claim", "c2", "--", "echo", "ran"]
  eq r.code 255; hasnt r.stdout "ran"; has r.stderr "no claim c2 here"
  eq (← claim w ["run", "--keep", "--", "true"]).code 2
  eq (← claim w ["run", "--claim", "x", "--cores", "2", "--", "true"]).code 2

/-- `renew` times a claim anew; `drop` ends it; either on a claim that is not there fails. -/
def test_take_renew_and_drop (t : T) : IO Unit := do
  let w ← World.new t
  discard <| claim w ["take", "--id", "r1", "--ttl", "60s"]
  w.now.set 1000030
  eq (← claim w ["renew", "r1", "--ttl", "300s"]).code 0
  has (← cRow w "r1") " t1000330 "
  eq (← claim w ["renew", "r1"]).code 0
  has (← cRow w "r1") " t1000930 "
  let r ← claim w ["renew", "nope"]
  eq r.code 1; has r.stderr "no claim nope on here"
  eq (← claim w ["drop", "r1"]).code 0
  eq (← cRow w "r1") ""
  let r ← claim w ["drop", "r1"]
  eq r.code 1; has r.stderr "no claim r1 on here"
  eq (← claim w ["drop"]).code 2
  eq (← claim w ["drop", "a@nowhere"]).code 2

/-- `take --no-wait` tries once and says how it stands; a waiting one keeps its ticket and its place under the same id. -/
def test_take_no_wait_states (t : T) : IO Unit := do
  let w ← World.new t
  let r ← claim w ["take", "--no-wait", "--json", "--id", "g1"]
  eq r.code 0
  eq r.stdout "{\"v\":1,\"state\":\"granted\",\"machine\":\"here\",\"id\":\"g1\",\"cores\":2,\"mem_kb\":2097152,\"expires\":1000900}\n"
  discard <| claim w ["drop", "g1"]
  has (← op w ["try", "hog", "8", "1024", "-", "t", "60", "w", "cmd"]).out "ok 8"
  let r ← claim w ["take", "--no-wait", "--json", "--id", "w1"]
  eq r.code 0; eq r.stdout "{\"v\":1,\"state\":\"waiting\",\"id\":\"w1\"}\n"
  let q ← rows w "q"
  eq (q.map fun l => (words l).take 3) [["q", "w1", "1000000"]]
  w.now.set 1000010
  eq (← claim w ["take", "--no-wait", "--id", "w1"]).stdout "waiting w1\n"
  eq ((← rows w "q").map fun l => (words l).take 3) [["q", "w1", "1000000"]]
  discard <| op w ["drop", "hog"]
  eq (← claim w ["take", "--no-wait", "--id", "w1"]).stdout "here w1\n"
  eq (← rows w "q") []
  let r ← claim w ["take", "--no-wait", "--cores", "9", "--json", "--id", "n1"]
  eq r.code 255; eq r.stdout "{\"v\":1,\"state\":\"never\",\"id\":\"n1\"}\n"
  discard <| claim w ["off", "here"]
  let r ← claim w ["take", "--no-wait", "--id", "o1"]
  eq r.code 255; eq r.stdout "off o1\n"

/-- A TERM sent to `claim run --claim` reaches the job; claim exits with the job's code and drops the claim it consumed. -/
def test_take_term_to_run_claim_drops_it (t : T) : IO Unit := do
  let w ← World.new t (now := ← realNow)
  let k := s!"k-{← IO.Process.getPID}-{← realNow}"
  discard <| claim w ["take", "--id", k]
  let p ← t.start [← bin, "run", "--claim", k, "--", "sh", "-c",
    "trap 'echo term > termed; exit 5' TERM; echo $$ $PPID > pids; while :; do sleep 0.05; done"]
  let (job, cr) ← pids t
  try
    eq cr p.pid.toNat
    until_ do return subIn (← row t k) s!"p{job}@"
    discard <| t.exec ["kill", "-TERM", toString cr]
    eq (← p.wait) 5
    eq (← readF [t.d, "termed"]) "term\n"
    eq (← row t k) ""
  finally
    discard <| t.exec ["kill", "-9", toString job]

def tests : List Case := [
  ("test_take_lives_for_its_ttl", test_take_lives_for_its_ttl),
  ("test_take_run_claim_consumes_or_keeps", test_take_run_claim_consumes_or_keeps),
  ("test_take_renew_and_drop", test_take_renew_and_drop),
  ("test_take_no_wait_states", test_take_no_wait_states),
  ("test_take_term_to_run_claim_drops_it", test_take_term_to_run_claim_drops_it),
  ("test_job_kill9_of_claim_run_keeps_the_claim_while_the_job_lives", test_job_kill9_of_claim_run_keeps_the_claim_while_the_job_lives),
  ("test_job_term_to_claim_run_reaches_the_job", test_job_term_to_claim_run_reaches_the_job),
  ("test_job_a_nested_run_neither_waits_nor_claims", test_job_a_nested_run_neither_waits_nor_claims),
  ("test_job_a_reused_pid_holds_nothing", test_job_a_reused_pid_holds_nothing)]

end Claims.Tests.Job
