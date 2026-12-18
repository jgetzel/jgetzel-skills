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

/-- A TERM that reaches `claim run` after its job has ended, while it is leaving the claim (another process holds the ledger's
lock), does not end it: it leaves the claim and exits with the job's code. -/
def test_job_term_after_the_job_ended_does_not_end_claim_run (t : T) : IO Unit := do
  let w ← World.new t (now := ← realNow)
  let k := s!"k-{← IO.Process.getPID}-{← realNow}"
  discard <| claim w ["take", "--id", k]
  let p ← t.start [← bin, "run", "--claim", k, "--", "sh", "-c",
    "echo $$ $PPID > pids; while [ ! -e go ]; do sleep 0.05; done; exit 7"]
  let (job, cr) ← pids t
  try
    eq cr p.pid.toNat
    until_ do return subIn (← row t k) s!"p{job}@"
    let lock ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["--hold-lock", w.dir ++ "/lock"], stdin := .null,
                                  stdout := .piped, stderr := .null }
    try
      eq (strip (← lock.stdout.getLine)) "held"
      put (t.d ++ "/go") ""
      until_ do return !(← alive job)
      IO.sleep 300
      discard <| t.exec ["kill", "-TERM", toString cr]
      IO.sleep 300
    finally
      lock.kill
      discard <| lock.wait
    eq (← p.wait) 7
    eq (← row t k) ""
  finally
    discard <| t.exec ["kill", "-9", toString job]

/-- A claim `id` on the far machine `host` of `farConfig`, timed for 15 minutes from now, written to its ledger as it is. -/
def seedFar (t : T) (host id : String) : IO Unit := do
  let n ← realNow
  mkdir s!"{t.d}/far/{host}/claim"
  put s!"{t.d}/far/{host}/claim/ledger"
    s!"claim-ledger 1\ncap - -\nreserve 0 0\noff 0\nc {id} 1 1048576 {n} - {n + 900} - test cmd\n"

/-- Whether a process runs, as this OS's process table says (a zombie does not). -/
def running (pid : Nat) : IO Bool := return ((← System.procs [pid]).bind (·.lookup pid)).isSome

/-- A job on another machine: its output here as it comes, its exit code claim's; its claim there is gone after, its record stays. -/
def test_remote_run_shows_the_jobs_output_and_code (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop"]
  let r ← claim w ["run", "--on", "laptop", "--cores", "1", "--", "sh", "-c", "echo out-{cores} $XDG_STATE_HOME; exit 6"]
  eq r.code 6
  eq r.stdout s!"out-1 {t.d}/far/laptop\n"
  hasnt (← readF [t.d, "far", "laptop", "claim", "ledger"]) "\nc "
  eq (← System.FilePath.readDir (t.d ++ "/far/laptop/claim/jobs")).size 1
  eq (← rows w "c").length 0

/-- The job on another machine is its own: a caller killed there leaves it running, and wait gives its code later. -/
def test_remote_job_outlives_its_caller (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop"]
  seedFar t "laptop" "f1"
  let p ← t.start [← bin, "run", "--claim", "f1@laptop", "--poll", "200ms", "--", "sh", "-c",
    s!"echo {"{"}claim} > {t.d}/started; while [ ! -e {t.d}/go ]; do sleep 0.05; done; exit 7"]
  until_ (exists_ (t.d ++ "/started"))
  eq (strip (← readF [t.d, "started"])) "f1"
  let id := "f1.1"
  discard <| t.exec ["kill", "-9", toString p.pid]
  discard <| p.wait
  put (t.d ++ "/go") ""
  let r ← claim w ["wait", "--json", id ++ "@laptop"]
  eq r.code 7; eq r.stdout "{\"v\":1,\"state\":\"exited\",\"rc\":7}\n"
  eq (← claim w ["wait", id ++ "@laptop"]).code 7

/-- A claim on another machine given with `--keep --ttl` stays there timed anew; one that is gone there never runs the job,
255; a command missing there is 127. -/
def test_remote_claim_kept_or_gone (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop"]
  seedFar t "laptop" "k1"
  eq (← claim w ["run", "--claim", "k1@laptop", "--keep", "--ttl", "20m", "--", "true"]).code 0
  let row := ((← readF [t.d, "far", "laptop", "claim", "ledger"]).splitOn "\n").find? (·.startsWith "c k1 ")
  let some exp := (row.map words).bind (·[6]?) |>.bind String.toInt? | fail s!"no k1 row: {row}"
  if exp < (← realNow) + 1100 then fail s!"k1 timed for less than 20m: {row}"
  let r ← claim w ["run", "--claim", "gone@laptop", "--", "true"]
  eq r.code 255; has r.stderr "no claim gone here"
  let r ← claim w ["run", "--claim", "k1@laptop", "--", "no-such-command-claim"]
  eq r.code 127; has r.stderr "command not found"

/-- A job whose supervisor is killed while the job runs is not lost: wait goes on until the job's process group is gone,
then says it was lost, 255, and it stays lost. -/
def test_remote_a_killed_supervisor_is_lost (t : T) : IO Unit := do
  let w ← World.new t (now := ← realNow)
  let k := s!"s-{← IO.Process.getPID}-{← realNow}"
  discard <| claim w ["take", "--id", k]
  let r ← t.exec [← bin, "run", "--claim", k, "--detach", "--", "sh", "-c",
    "echo $$ > jobpid; while [ ! -e go ]; do sleep 0.05; done"] (cwd := some t.d)
  let jid := k ++ ".1"
  eq r.code 0; eq r.stdout s!"{jid}\n"
  let some sp := (words (← readF [t.d, ".state", "claim", "jobs", jid, "pid"])).head?.bind String.toNat? | fail "pid"
  until_ (exists_ (t.d ++ "/jobpid"))
  let procs : Jobs.Procs := ⟨System.procs, System.groupAlive⟩
  try
    discard <| t.exec ["kill", "-9", toString sp]
    until_ do return !(← running sp)
    eq (← Jobs.state procs (t.d ++ "/.state/claim") jid) .running
    let p ← t.start [← bin, "wait", "--json", jid]
    eq (← Jobs.state procs (t.d ++ "/.state/claim") jid) .running
    put (t.d ++ "/go") ""
    eq (← p.wait) 255
    has (← readF [t.d, "out"]) "{\"v\":1,\"state\":\"lost\",\"rc\":null}\n"
    has (← readF [t.d, "out"]) s!"claim: job {jid} was lost"
    eq (← Jobs.state procs (t.d ++ "/.state/claim") jid) .lost
  finally
    put (t.d ++ "/go") ""
    let job := strip (← readF [t.d, "jobpid"])
    discard <| t.exec ["kill", "-9", job]
    until_ do return !(← running (job.toNat?.getD 0))

/-- A claim kept for several detached runs has a job, with its own log and exit code, for each. -/
def test_detach_twice_under_a_kept_claim_keeps_both_jobs (t : T) : IO Unit := do
  let w ← World.new t
  discard <| claim w ["take", "--id", "k"]
  let a ← claim w ["run", "--claim", "k", "--keep", "--detach", "--", "sh", "-c", "echo one; exit 3"]
  let b ← claim w ["run", "--claim", "k", "--keep", "--detach", "--", "sh", "-c", "echo two; exit 4"]
  eq a.stdout "k.1\n"; eq b.stdout "k.2\n"
  eq (← claim w ["wait", "k.1"]).code 3; eq (← claim w ["wait", "k.2"]).code 4
  eq (← claim w ["log", "k.1"]).stdout "one\n"; eq (← claim w ["log", "k.2"]).stdout "two\n"
  eq (← claim w ["wait", "k.1"]).code 3
  eq (strip (← readF [w.dir, "jobs", "k.2", "claim"])) "k"

/-- `--on any` places the job on a machine that has room for it. -/
def test_remote_on_any_picks_a_machine_with_room (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop", "desk"]
  eq (← claim w ["cap", "laptop", "--cores", "1"]).code 0
  eq (← claim w ["off", "here"]).code 0
  let r ← claim w ["run", "--on", "any", "--cores", "2", "--", "sh", "-c", "echo {cores} $XDG_STATE_HOME"]
  eq r.code 0; eq r.stdout s!"2 {t.d}/far/desk\n"
  has r.stderr "placing: "

/-- The job's directory there is --dir, else this one's path; one that is not there is refused, naming it, and the claim
taken for the job is dropped. claim copies no files. -/
def test_remote_a_missing_directory_is_refused (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop"]
  let r ← claim w ["run", "--on", "laptop", "--dir", "/nonexistent-claim-dir", "--", "true"]
  eq r.code 1
  has r.stderr "/nonexistent-claim-dir: no such directory here; name the job's directory with --dir"
  hasnt (← readF [t.d, "far", "laptop", "claim", "ledger"]) "\nc "
  seedFar t "laptop" "f4"
  let r ← claim w ["run", "--claim", "f4@laptop", "--dir", "/", "--", "pwd"]
  eq r.code 0; eq r.stdout "/\n"
  -- a claim given with --claim is the caller's: a job that does not start leaves it
  seedFar t "laptop" "f5"
  eq (← claim w ["run", "--claim", "f5@laptop", "--dir", "/nonexistent-claim-dir", "--", "true"]).code 1
  has (← readF [t.d, "far", "laptop", "claim", "ledger"]) "\nc f5 "
  let r ← claim w ["run", "--dir", "/nonexistent-claim-dir", "--", "true"]
  eq r.code 1; has r.stderr "name the job's directory with --dir"

/-- A detached job: run prints its id at once; log follows its output to its end; wait gives its code once and removes its
record. Its supervisor leads its own session. -/
def test_detach_then_log_then_wait (t : T) : IO Unit := do
  let w ← World.new t
  -- the session id where ps shows it (procps)
  let sid := if System.Platform.isOSX then "echo sid" else "echo sid $(ps -o sid= -p $$ | tr -d ' ')"
  let r ← claim w ["run", "--detach", "--cores", "1", "--", "sh", "-c", s!"echo hi {"{"}cores}; {sid} >&2; sleep 0.2; exit 4"]
  eq r.code 0
  let id := strip r.stdout
  let l ← claim w ["log", "-f", id]
  eq l.code 0
  let sup := (words (← readF [w.dir, "jobs", id, "pid"])).headD ""
  let sp := if System.Platform.isOSX then "" else " " ++ sup
  eq l.stdout s!"hi 1\nsid{sp}\n"
  eq (← claim w ["log", id, "--from", "3"]).stdout s!"1\nsid{sp}\n"
  let r ← claim w ["wait", "--json", id]
  eq r.code 4; eq r.stdout "{\"v\":1,\"state\":\"exited\",\"rc\":4}\n"
  eq (← exists_ (w.dir ++ "/jobs/" ++ id)) true
  eq (← claim w ["wait", id]).code 4
  eq (← claim w ["wait", "--json", id]).stdout "{\"v\":1,\"state\":\"exited\",\"rc\":4}\n"
  eq (← claim w ["log", id, "--from", "3"]).stdout s!"1\nsid{sp}\n"
  eq (← claim w ["wait", "nojob"]).code 1
  eq (← claim w ["log", "nojob"]).code 1
  eq (← rows w "c").length 0
  -- a record that ended more than a week ago goes with the next op; a newer one stays
  for j in ["old", "new"] do
    mkdir s!"{w.dir}/jobs/{j}"
    put s!"{w.dir}/jobs/{j}/rc" "0\n"
  discard <| t.exec ["touch", "-t", "202001010000", s!"{w.dir}/jobs/old/rc"]
  discard <| op w ["ls"]
  eq (← exists_ (w.dir ++ "/jobs/old")) false
  eq (← exists_ (w.dir ++ "/jobs/new")) true
  -- on another machine: the id there, then log and wait from here
  farConfig t ["laptop"]
  seedFar t "laptop" "f3"
  let r ← claim w ["run", "--claim", "f3@laptop", "--detach", "--", "sh", "-c", "echo far; exit 9"]
  eq r.code 0
  let x := strip r.stdout
  eq x "f3.1@laptop"
  eq (← claim w ["log", "-f", x]).stdout "far\n"
  eq (← claim w ["wait", x]).code 9

/-- A dropped connection is said and reattached from the byte the output had reached, so none is lost or repeated. -/
def test_remote_reattaches_after_a_dropped_connection (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop"]
  let fake := shquote (t.d ++ "/bin/fake-ssh")
  let flaky ← script t "flaky-ssh"
    s!"case \"$*\" in *\" log \"*) [ -e {t.d}/dropped ] || {"{"} touch {t.d}/dropped; {fake} \"$@\" | head -c 3; exit 255; };; esac\nexec {fake} \"$@\"\n"
  let cfg ← readF [t.d, ".config", "claim", "config.toml"]
  put (t.d ++ "/.config/claim/config.toml") (cfg.replace (t.d ++ "/bin/fake-ssh") flaky)
  seedFar t "laptop" "f2"
  let r ← claim w ["run", "--claim", "f2@laptop", "--", "sh", "-c", "echo abcdefgh; exit 2"]
  eq r.code 2
  eq r.stdout "abcdefgh\n"
  has r.stderr "laptop: the connection dropped; reattaching"

def tests : List Case := [
  ("test_remote_run_shows_the_jobs_output_and_code", test_remote_run_shows_the_jobs_output_and_code),
  ("test_remote_job_outlives_its_caller", test_remote_job_outlives_its_caller),
  ("test_remote_a_killed_supervisor_is_lost", test_remote_a_killed_supervisor_is_lost),
  ("test_detach_twice_under_a_kept_claim_keeps_both_jobs", test_detach_twice_under_a_kept_claim_keeps_both_jobs),
  ("test_remote_claim_kept_or_gone", test_remote_claim_kept_or_gone),
  ("test_remote_on_any_picks_a_machine_with_room", test_remote_on_any_picks_a_machine_with_room),
  ("test_remote_a_missing_directory_is_refused", test_remote_a_missing_directory_is_refused),
  ("test_detach_then_log_then_wait", test_detach_then_log_then_wait),
  ("test_remote_reattaches_after_a_dropped_connection", test_remote_reattaches_after_a_dropped_connection),
  ("test_take_lives_for_its_ttl", test_take_lives_for_its_ttl),
  ("test_take_run_claim_consumes_or_keeps", test_take_run_claim_consumes_or_keeps),
  ("test_take_renew_and_drop", test_take_renew_and_drop),
  ("test_take_no_wait_states", test_take_no_wait_states),
  ("test_take_term_to_run_claim_drops_it", test_take_term_to_run_claim_drops_it),
  ("test_job_term_after_the_job_ended_does_not_end_claim_run", test_job_term_after_the_job_ended_does_not_end_claim_run),
  ("test_job_kill9_of_claim_run_keeps_the_claim_while_the_job_lives", test_job_kill9_of_claim_run_keeps_the_claim_while_the_job_lives),
  ("test_job_term_to_claim_run_reaches_the_job", test_job_term_to_claim_run_reaches_the_job),
  ("test_job_a_nested_run_neither_waits_nor_claims", test_job_a_nested_run_neither_waits_nor_claims),
  ("test_job_a_reused_pid_holds_nothing", test_job_a_reused_pid_holds_nothing)]

end Claims.Tests.Job
