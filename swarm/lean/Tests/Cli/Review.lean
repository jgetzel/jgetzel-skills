import Tests.Cli.Fixture

/-! Fresh-context review (hpl review design, 2026-12-03): with `review` on in a repo's .claude/swarm.json, `task done`
puts a task In Review and files a review task for a fresh reviewer, whose `task verdict` completes it or sends it back
to Ready; Proposed tasks get proposal reviews. Off (the default), done is as before. -/

namespace SwarmLean.Tests.Cli.Review
open SwarmLean.Tests.Cli
open Lean (Json toJson)

def rev (t : T) (dir : String) : IO String := return strip (← t.git dir ["rev-parse", "HEAD"])
def state (t : T) (id : Nat) : IO Json := return (← t.q1 "select state from task where id=?" [.int id]).f "state"
def col (t : T) (id : Nat) (c : String) : IO Json := return (← t.q1 s!"select {c} from task where id=?" [.int id]).f c

/-- A reviewer `n` holds review task `id`, as watchd's reviewer pass staffs it. -/
def staff (t : T) (id : Nat) (n : String) : IO Unit := t.sw_ "comms" ["spawn", n, "--task", toString id, "--role", "reviewer"]

def cfg (t : T) (extra : List (String × Json) := []) : IO Unit := do
  IO.FS.createDirAll (t.repo ++ "/.claude")
  put (t.repo ++ "/.claude/swarm.json") (Json.mkObj [("review", Json.mkObj ([("code", toJson true), ("proposals", toJson true)] ++ extra))]).compress

/-- Review on in the repo, and one reviewer for the swarm. -/
def on (t : T) (extra : List (String × Json) := []) : IO Unit := do
  cfg t extra
  t.sw_ "comms" ["limits", "--reviewers", "1"]

/-- comms is the communicator; a holds task 1, claimed. -/
def setup (t : T) : IO Unit := do
  t.q_ "update swarm set comms='comms' where name='t'"
  t.fakes
  for n in ["a", "b", "comms"] do t.agent n
  t.sw_ "comms" ["task", "add", "fix it", "--body", "Done when:\n- it is fixed"]
  t.sw_ "a" ["task", "claim", "1"]

def test_review_off_done_as_before (t : T) : IO Unit := do
  setup t
  let sha ← rev t t.repo
  has (← t.sw "a" ["task", "done", "1", "--evidence", sha]).stdout "done #1"
  eq (← state t 1) "completed"
  eq ((← t.q1 "select count(*) n from task where review_of is not null").f "n") 0

def test_no_reviewers_done_as_before (t : T) : IO Unit := do
  setup t; cfg t
  t.sw_ "a" ["task", "done", "1", "--evidence", ← rev t t.repo]
  eq (← state t 1) "completed"
  eq ((← t.q1 "select count(*) n from task where review_of is not null").f "n") 0

def test_lander_done_files_a_review (t : T) : IO Unit := do
  setup t; on t
  let sha ← rev t t.repo
  t.sw_ "b" ["role", "lander for premerge"]
  t.sw_ "a" ["task", "land", "1", "--sha", sha]
  has (← t.sw "b" ["task", "done", "1", "--evidence", sha]).stdout "fresh reviewer checks it (#2, round 1)"
  eq (← state t 1) "in_review"; eq (← col t 2 "review_of") "1"
  -- the communicator's done still closes it, and cancels the review
  t.sw_ "comms" ["task", "done", "1", "--evidence", sha]
  eq (← state t 1) "completed"; eq (← state t 2) "cancelled"

def test_request_kept_for_older_tasks (t : T) : IO Unit := do
  setup t; on t
  t.q_ "update task set spec=null where id=1"
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  eq (← col t 1 "spec") "Done when:\n- it is fixed"
  staff t 2 "r"
  t.sw_ "r" ["task", "verdict", "1", "changes", "--why", "y.lean:9 is wrong"] { hc := some "hc1" }
  t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  eq ((((← col t 3 "body").getStr?.toOption.getD "").splitOn "y.lean:9").length) 1

def test_lost_reviewer_reserved_again (t : T) : IO Unit := do
  setup t; on t
  t.sw_ "a" ["task", "done", "1", "--evidence", ← rev t t.repo]
  staff t 2 "r"
  t.sw_ "r" ["task", "release", "2"] { hc := some "hc1" }
  eq (← state t 2) "ready"; eq (← col t 2 "owner") Json.null
  t.sw_ "comms" ["limits", "--reviewers", "0"]
  t.tick
  eq (← col t 2 "owner") "reviewer"

def test_pass_frees_dependants (t : T) : IO Unit := do
  setup t; on t
  t.sw_ "comms" ["task", "add", "next", "--after", "1"]
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  hasnt (← t.sw "comms" ["queue"]).stdout "#2 startable"
  staff t 3 "r"
  t.sw_ "r" ["task", "verdict", "1", "pass"] { hc := some "hc1" }
  has (← t.sw "comms" ["queue"]).stdout "#2 startable"

def test_done_files_a_review (t : T) : IO Unit := do
  setup t; on t
  let sha ← rev t t.repo
  let out := (← t.sw "a" ["task", "done", "1", "--evidence", sha]).stdout
  has out "#1 In Review at"; has out "fresh reviewer checks it (#2, round 1)"
  eq (← state t 1) "in_review"
  eq (← col t 1 "land_sha") sha
  eq (← col t 2 "review_of") "1"; eq (← state t 2) "ready"; eq (← col t 2 "owner") "reviewer"
  eq (← col t 2 "model") "opus"
  let body := ((← col t 2 "body").getStr?.toOption.getD "")
  has body "Done when:\n- it is fixed"; has body sha; has body "swarm task measure 1"
  has body "Generality is judged on the tree"
  -- the request is kept as filed
  eq (← col t 1 "spec") "Done when:\n- it is fixed"
  -- no auto-spawn takes it: it is reserved for a reviewer
  has (← t.sw "comms" ["board"]).stdout "[review #2, waiting for a reviewer]"
  -- the implementer can't close or give it back, nor can a lander
  t.sw_ "b" ["role", "lander for premerge"]
  for who in ["a", "b"] do
    has (← t.sw who ["task", "done", "1", "--evidence", sha] { ok := false }).stderr "under review (#2)"
    has (← t.sw who ["task", "unland", "1", "--why", "x"] { ok := false }).stderr "under review (#2)"
  eq (← state t 1) "in_review"

def test_mechanical_skips_review (t : T) : IO Unit := do
  t.q_ "update swarm set comms='comms' where name='t'"
  for n in ["a", "comms"] do t.agent n
  on t
  t.sw_ "comms" ["task", "add", "regen", "--label", "mechanical"]
  t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "a" ["task", "done", "1", "--evidence", ← rev t t.repo]
  eq (← state t 1) "completed"

def test_pass (t : T) : IO Unit := do
  setup t; on t
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  -- only the reviewer holding the review (or those in charge) may give the verdict
  has (← t.sw "b" ["task", "verdict", "1", "pass"] { ok := false }).stderr "review"
  staff t 2 "r"
  t.sw_ "r" ["task", "verdict", "1", "pass"] { hc := some "hc1" }
  eq (← state t 1) "completed"
  has ((← col t 1 "evidence").getStr?.toOption.getD "") "review passed"
  eq (← state t 2) "completed"

def test_changes_requeue_then_new_round (t : T) : IO Unit := do
  setup t; on t
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  staff t 2 "r"
  has (← t.sw "r" ["task", "verdict", "1", "changes"] { ok := false, hc := some "hc1" }).stderr "--why"
  t.sw_ "r" ["task", "verdict", "1", "changes", "--why", "x.lean:3 keeps the special case"] { hc := some "hc1" }
  -- its implementer a is live: reserved for it
  eq (← state t 1) "ready"; eq (← col t 1 "owner") "a"
  eq (← col t 1 "priority") 2
  has ((← col t 1 "body").getStr?.toOption.getD "") "x.lean:3 keeps the special case"
  eq (← col t 1 "spec") "Done when:\n- it is fixed"
  has (← t.sw "comms" ["queue"]).stdout "1. #1"
  eq (← state t 2) "completed"
  -- round 2 is a new review task, fresh by default: no earlier items in its body
  has (← t.sw "b" ["task", "claim", "1"] { ok := false }).stderr "assigned to a"
  t.sw_ "a" ["task", "claim", "1"]
  has (← t.sw "a" ["task", "done", "1", "--evidence", sha]).stdout "(#3, round 2)"
  let body := ((← col t 3 "body").getStr?.toOption.getD "")
  eq ((body.splitOn "x.lean:3").length) 1

/-- A --why over 2,000 characters with newlines, as a reviewer's blocking items are. -/
def longWhy : String :=
  "Blocking items (review round 1):\n" ++ "\n".intercalate ((List.range 30).map fun i =>
    s!"{i + 1}. x.lean:{i} keeps the special case the request asks to remove; the rule: one general path, no case by name.")

def test_changes_keeps_whole_why (t : T) : IO Unit := do
  setup t; on t [("rounds", toJson "checklist")]
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  staff t 2 "r"
  t.sw_ "r" ["task", "verdict", "1", "changes", "--why", longWhy] { hc := some "hc1" }
  if longWhy.length ≤ 2000 then throw (IO.userError "longWhy is short")
  has ((← col t 1 "body").getStr?.toOption.getD "") longWhy
  -- the next round's checklist has every item too
  t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  has ((← col t 3 "body").getStr?.toOption.getD "") "30. x.lean:29 keeps"
  -- the review's evidence holds the items; on the board its lines are continuations, none a line of its own
  let b := (← t.sw "comms" ["board", "--all"]).stdout
  eq ((splitlines b).filter (·.startsWith "2. x.lean")).length 0

def test_cap_keeps_whole_why (t : T) : IO Unit := do
  setup t; on t [("cap", toJson 1)]
  t.sw_ "a" ["task", "done", "1", "--evidence", ← rev t t.repo]
  staff t 2 "r"
  t.sw_ "r" ["task", "verdict", "1", "changes", "--why", longWhy] { hc := some "hc1" }
  has ((← col t 1 "body").getStr?.toOption.getD "") longWhy

def test_checklist_rounds (t : T) : IO Unit := do
  setup t; on t [("rounds", toJson "checklist")]
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  staff t 2 "r"
  t.sw_ "r" ["task", "verdict", "1", "changes", "--why", "item one"] { hc := some "hc1" }
  t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  has ((← col t 3 "body").getStr?.toOption.getD "") "item one"

def test_cap_goes_to_comms (t : T) : IO Unit := do
  setup t; on t [("cap", toJson 1)]
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  staff t 2 "r"
  -- the cap's round: straight to the communicator, no further implementation round
  has (← t.sw "r" ["task", "verdict", "1", "changes", "--why", "z.lean:1 no"] { hc := some "hc1" }).stdout "In Review for the communicator"
  eq (← state t 1) "in_review"; eq (← col t 1 "lander") "comms"
  has ((← col t 1 "body").getStr?.toOption.getD "") "z.lean:1 no"
  eq (← state t 2) "completed"
  eq ((← t.q1 "select count(*) n from task where review_of is not null").f "n") 1
  has ((← t.q1 "select body from msg where dest='comms' order by id desc").f "body").compress "#2"
  t.sw_ "comms" ["task", "done", "1", "--evidence", sha]
  eq (← state t 1) "completed"

def lastTo (t : T) (n : String) : IO Json := return (← t.q1 "select body, urgent from msg where dest=? order by id desc limit 1" [.text n])

/-- #2375: a task back from review goes first to its implementer while that agent is live, beside a claim it holds. -/
def test_changes_reserved_for_live_owner (t : T) : IO Unit := do
  setup t; on t
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  t.sw_ "comms" ["task", "add", "next in the series"]
  t.sw_ "a" ["task", "claim", "3"]
  staff t 2 "r"
  has (← t.sw "r" ["task", "verdict", "1", "changes", "--why", "x.lean:3 no"] { hc := some "hc1" }).stdout "reserved for a"
  eq (← state t 1) "ready"; eq (← col t 1 "owner") "a"; eq (← col t 1 "priority") 2
  has (← t.sw "comms" ["queue"]).stdout "1. #1"
  let m ← lastTo t "a"
  has (m.f "body").compress "reserved for you"; eq (m.f "urgent") 1
  has (← t.sw "b" ["task", "claim", "1"] { ok := false }).stderr "assigned to a"
  t.sw_ "a" ["task", "claim", "1"]
  eq (← state t 1) "in_progress"; eq (← state t 3) "in_progress"

/-- #2375: with its implementer ended, the task is free at the front; the communicator is told when auto-spawn is 0. -/
def test_changes_owner_ended (t : T) : IO Unit := do
  setup t; on t
  t.sw_ "comms" ["limits", "--min", "0", "--max", "4"]
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  t.sw_ "a" ["leave"]
  staff t 2 "r"
  t.sw_ "r" ["task", "verdict", "1", "changes", "--why", "x.lean:3 no"] { hc := some "hc1" }
  eq (← state t 1) "ready"; eq (← col t 1 "owner") Json.null
  has ((← lastTo t "comms").f "body").compress "a, its implementer, has ended"
  t.sw_ "b" ["task", "claim", "1"]
  -- with auto-spawn on, staffing takes it and the communicator hears nothing
  t.sw_ "b" ["task", "done", "1", "--evidence", sha]
  t.sw_ "comms" ["limits", "--min", "2"]
  t.sw_ "b" ["leave"]
  let n ← t.q1 "select count(*) n from msg where dest='comms'"
  staff t 3 "r2"
  t.sw_ "r2" ["task", "verdict", "1", "changes", "--why", "y.lean:1 no"] { hc := some "hc1" }
  eq (← col t 1 "owner") Json.null
  eq (← t.q1 "select count(*) n from msg where dest='comms'") n

/-- #2375: the reservation lapses once the implementer ends, or after RESERVE_TTL unclaimed. -/
def test_reservation_lapses (t : T) : IO Unit := do
  setup t; on t
  t.sw_ "comms" ["limits", "--min", "0", "--max", "4"]
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  staff t 2 "r"
  t.sw_ "r" ["task", "verdict", "1", "changes", "--why", "x.lean:3 no"] { hc := some "hc1" }
  eq (← col t 1 "owner") "a"
  -- within the TTL and a live: kept
  t.tick
  eq (← col t 1 "owner") "a"
  -- past the TTL: free, the communicator told
  t.q_ "update event set ts=ts-700 where kind='review-reserve'"
  t.tick
  eq (← col t 1 "owner") Json.null
  has ((← lastTo t "comms").f "body").compress "did not claim it in 10 min"
  -- a communicator's assignment after it is not undone
  t.sw_ "comms" ["task", "assign", "1", "a"]
  t.tick
  eq (← col t 1 "owner") "a"
  -- round 2: the implementer ends before claiming
  t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  staff t 3 "r2"
  t.sw_ "r2" ["task", "verdict", "1", "changes", "--why", "y.lean:1 no"] { hc := some "hc1" }
  eq (← col t 1 "owner") "a"
  t.sw_ "a" ["leave"]
  t.sw_ "comms" ["watchd", "--once"]
  eq (← col t 1 "owner") Json.null
  has ((← lastTo t "comms").f "body").compress "a, its implementer, has ended"

def test_comms_closes_and_cancels_review (t : T) : IO Unit := do
  setup t; on t
  let sha ← rev t t.repo
  t.sw_ "a" ["task", "done", "1", "--evidence", sha]
  t.sw_ "comms" ["task", "done", "1", "--evidence", sha]
  eq (← state t 1) "completed"; eq (← state t 2) "cancelled"

def test_proposal_verdicts (t : T) : IO Unit := do
  t.q_ "update swarm set comms='comms' where name='t'"
  for n in ["a", "r", "comms"] do t.agent n
  on t
  t.sw_ "comms" ["task", "add", "big"] { proposes := true }
  for x in ["p1", "p2", "p3", "p4"] do t.sw_ "a" ["task", "add", x] { proposes := true }
  for i in [2, 3, 4, 5] do eq (← state t i) "proposed"
  t.sw_ "r" ["task", "verdict", "2", "ready"] { ok := false }
  t.sw_ "comms" ["task", "verdict", "2", "ready"]
  eq (← state t 2) "ready"
  put (t.d ++ "/b.md") "the general form"
  t.sw_ "comms" ["task", "verdict", "3", "rewrite", "--body-file", t.d ++ "/b.md", "--why", longWhy]
  eq (← col t 3 "body") "the general form"; eq (← col t 3 "spec") "the general form"; eq (← state t 3) "ready"
  has (← t.sw "comms" ["task", "show", "3"]).stdout "The proposal review rewrote the body"
  has (← t.sw "comms" ["task", "show", "3", "--json"]).stdout "30. x.lean:29 keeps"
  t.sw_ "comms" ["task", "verdict", "4", "fold", "--into", "1", "--why", longWhy]
  has (← t.sw "comms" ["task", "show", "1", "--json"]).stdout "30. x.lean:29 keeps"
  eq (← state t 4) "duplicate"; eq (← col t 4 "dup_of") 1
  t.sw_ "comms" ["task", "verdict", "5", "reject", "--why", longWhy]
  eq (← state t 5) "cancelled"
  has (← t.sw "comms" ["task", "show", "5", "--json"]).stdout "30. x.lean:29 keeps"

def test_reviewers_knob (t : T) : IO Unit := do
  t.q_ "update swarm set comms='comms' where name='t'"
  for n in ["a", "comms"] do t.agent n
  has (← t.sw "a" ["limits", "--reviewers", "2"] { ok := false }).stderr "only the communicator"
  has (← t.sw "comms" ["limits"]).stdout "reviewers: 0"
  has (← t.sw "comms" ["limits", "--reviewers", "2"]).stdout "reviewers: up to 2"
  eq ((← t.q1 "select count(*) n from meta where k='review_since'").f "n") 1

def test_watchd_files_and_staffs (t : T) : IO Unit := do
  t.fakes
  t.q_ "update swarm set comms='comms' where name='t'"
  for n in ["a", "comms"] do t.agent n
  on t
  t.sw_ "comms" ["limits", "--min", "0", "--max", "4", "--reviewers", "1"]
  t.sw_ "a" ["task", "add", "an idea"] { proposes := true }
  t.tick
  eq (← col t 2 "review_of") "1"
  has (← col t 2 "title").compress "Review proposals #1"
  eq (← state t 2) "in_progress"
  has (← col t 2 "owner").compress "rev1"
  has (← IO.FS.readFile (t.d ++ "/launch.log")) "opus"
  -- one reviewer at a time with --reviewers 1
  t.sw_ "a" ["task", "add", "another"] { proposes := true }
  t.tick
  eq ((← t.q1 "select count(*) n from task where review_of is not null and state='in_progress'").f "n") 1

def tests : List Case := [
  ("test_review_off_done_as_before", test_review_off_done_as_before),
  ("test_done_files_a_review", test_done_files_a_review),
  ("test_no_reviewers_done_as_before", test_no_reviewers_done_as_before),
  ("test_lander_done_files_a_review", test_lander_done_files_a_review),
  ("test_request_kept_for_older_tasks", test_request_kept_for_older_tasks),
  ("test_lost_reviewer_reserved_again", test_lost_reviewer_reserved_again),
  ("test_pass_frees_dependants", test_pass_frees_dependants),
  ("test_mechanical_skips_review", test_mechanical_skips_review),
  ("test_pass", test_pass),
  ("test_changes_requeue_then_new_round", test_changes_requeue_then_new_round),
  ("test_changes_keeps_whole_why", test_changes_keeps_whole_why),
  ("test_cap_keeps_whole_why", test_cap_keeps_whole_why),
  ("test_changes_reserved_for_live_owner", test_changes_reserved_for_live_owner),
  ("test_changes_owner_ended", test_changes_owner_ended),
  ("test_reservation_lapses", test_reservation_lapses),
  ("test_checklist_rounds", test_checklist_rounds),
  ("test_cap_goes_to_comms", test_cap_goes_to_comms),
  ("test_comms_closes_and_cancels_review", test_comms_closes_and_cancels_review),
  ("test_proposal_verdicts", test_proposal_verdicts),
  ("test_reviewers_knob", test_reviewers_knob),
  ("test_watchd_files_and_staffs", test_watchd_files_and_staffs)]

end SwarmLean.Tests.Cli.Review
