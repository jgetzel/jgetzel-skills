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
  until_ do let r ← row t "x"; return subIn r s!"p{job}@" && subIn r s!"p{cr}@" && subIn r s!"p{p.pid}@"
  discard <| t.exec ["kill", "-9", toString p.pid, toString cr]
  discard <| p.wait
  until_ do return !(← alive cr)
  eq (← alive job) true
  has (← row t "x") s!"p{job}@"
  put (t.d ++ "/go") ""
  until_ do return (← row t "x").isEmpty

/-- A TERM sent to `claim run` alone reaches the job; `claim run` waits for it, and the claim ends with them. -/
def test_job_term_to_claim_run_reaches_the_job (t : T) : IO Unit := do
  let w ← World.new t
  let p ← parentWithClaim t w "trap 'echo term > termed; exit 5' TERM; echo $$ $PPID > pids; while :; do sleep 0.05; done"
  let (job, cr) ← pids t
  until_ do return subIn (← row t "x") s!"p{job}@"
  discard <| t.exec ["kill", "-9", toString p.pid]
  discard <| p.wait
  discard <| t.exec ["kill", "-TERM", toString cr]
  until_ do return !(← alive cr)
  eq (← readF [t.d, "termed"]) "term\n"
  eq (← alive job) false
  eq (← row t "x") ""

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

def tests : List Case := [
  ("test_job_kill9_of_claim_run_keeps_the_claim_while_the_job_lives", test_job_kill9_of_claim_run_keeps_the_claim_while_the_job_lives),
  ("test_job_term_to_claim_run_reaches_the_job", test_job_term_to_claim_run_reaches_the_job),
  ("test_job_a_nested_run_neither_waits_nor_claims", test_job_a_nested_run_neither_waits_nor_claims),
  ("test_job_a_reused_pid_holds_nothing", test_job_a_reused_pid_holds_nothing)]

end Claims.Tests.Job
