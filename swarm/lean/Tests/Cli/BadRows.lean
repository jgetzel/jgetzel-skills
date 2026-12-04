import Tests.Cli.Lifecycle

/-! Board #2402: a row that does not decode is that row's problem. watchd's passes skip it and handle the other rows,
never write it, and its swarm's communicator is told once per row and refusal (not again after a restart); a command
that names it refuses it, naming the row, the column and the value. -/

namespace SwarmLean.Tests.Cli.BadRows
open SwarmLean.Tests.Cli SwarmLean.Tests.Cli.Lifecycle
open SwarmLean.Sqlite (Val)
open Lean (Json toJson)

/-- Agent x1's row, skipped. -/
def x1 : Skipped := { table := "agent", keyCols := ["name"], key := [.text "x1"], name := "agent x1", err := "e" }

-- a plan writes a skipped row when it updates or deletes it by its key, or inserts its key
#guard (Row.put ({ name := "x1" } : Agent)).writes x1
#guard (Row.ins ({ name := "x1" } : Agent)).writes x1
#guard (Stmt.del "agent" ["name"] [.text "x1"]).writes x1
#guard !(Row.put ({ name := "x2" } : Agent)).writes x1
#guard !(Row.put ({ id := 1 } : Task)).writes x1

/-- The rows of `sql`, every column. -/
def rows (t : T) (sql : String) : IO Json := return toJson (← t.q sql)

/-- The notices to `who` about skipped rows. -/
def told (t : T) (who : String) : IO (List String) := do
  return (← t.q "select body from msg where dest=? and body like 'watchd skips a row%' order by id" [.text who]).toList.filterMap
    (·.f "body" |>.s?)

/-- Swarm t's `commsTick`: with two live swarms, a command is told which. -/
def tick (t : T) : IO Unit :=
  t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] { env := [("SWARM", some "t")] }

def test_watchd_skips_rows_that_do_not_decode (t : T) : IO Unit := do
  -- swarm t: e's claim on #1 lapsed (the tick reopens it), and four rows that do not decode
  idle t "e" [("wt", t.wt), ("stay", "reviews")]
  t.sw_ "e" ["task", "add", "good"]; t.sw_ "e" ["task", "claim", "1"]
  t.q_ "update task set lease_until=1 where id=1"
  t.q_ "insert into task(title, state, priority) values('text in an integer column', 'ready', 'High')"
  t.q_ "insert into task(title, state) values('a state misfit', 'duplicate')"
  t.q_ "insert into agent(name, status, last_active) values('x1', 'idle', 'yesterday')"
  t.q_ "insert into agent(name, status) values('x2', 'sleeping')"
  -- x1 holds a lock and a claim whose lease lapsed: a row that does not decode is not a gone agent
  t.q_ "insert into task(title, state, owner, lease_until) values('x1''s', 'in_progress', 'x1', 1)"
  t.q_ "insert into lock(path, agent, since, lease_until) values('a.txt', 'x1', 0, 9999999999)"
  -- h's claim and k's lock do not decode: they are held all the same, so neither is ended; z holds nothing and is
  idle t "h"; idle t "k"; idle t "z"
  t.q_ "insert into task(title, state, owner, lease_until, created_at) values('h''s', 'in_progress', 'h', 9999999999, 'x')"
  t.q_ "insert into lock(path, agent, since, lease_until) values('b.txt', 'k', 'x', 9999999999)"
  -- swarm u: another repo's, with its own communicator
  t.q_ "insert into swarm(name, comms, created) values('u', 'ucomms', 0)"
  t.q_ "insert into agent(name, swarm, status) values('ucomms', 'u', 'idle')"
  let bad := "select * from task where id in (2, 3, 4, 5) order by id"
  let badLock := "select * from lock where agent = 'k'"
  let badAgents := "select * from agent where name in ('x1', 'x2') order by name"
  let (b0, a0, l0) := (← rows t bad, ← rows t badAgents, ← rows t badLock)
  tick t
  tick t  -- a second watchd process: a restart
  -- the other rows are handled: #1 reopened, z ended; x1's claim and lock kept, h and k not ended
  eq ((← t.q1 "select state from task where id=1").f "state") "ready"
  ok (← ended t "z") "an idle agent holding nothing is ended"
  ok (!(← ended t "h")) "a claim that does not decode is held"
  ok (!(← ended t "k")) "a lock that does not decode is held"
  eq ((← t.q1 "select count(*) n from lock where agent='x1'").f "n") 1
  -- the skipped rows, byte for byte as they were
  eq (← rows t bad) b0 "a skipped task row is never written"
  eq (← rows t badAgents) a0 "a skipped agent row is never written"
  eq (← rows t badLock) l0 "a skipped lock row is never written"
  -- the communicator of t told once per row, naming row, column and value; u's never
  let l ← told t "comms"
  eq l.length 6 s!"once per row: {l}"
  ok (l.any (subIn · "task #2: priority: not an integer: 'High'")) s!"{l}"
  ok (l.any (subIn · "task #3: duplicate with no dup_of")) s!"{l}"
  ok (l.any (subIn · "agent x1: last_active: not an integer: 'yesterday'")) s!"{l}"
  ok (l.any (subIn · "agent x2: status: unknown agent status 'sleeping'")) s!"{l}"
  ok (l.any (subIn · "task #5: created_at: not an integer: 'x'")) s!"{l}"
  ok (l.any (subIn · "b.txt: since: not an integer: 'x'")) s!"{l}"
  eq (← told t "ucomms") ([] : List String)
  eq ((← t.q1 "select count(*) n from meta where scope='t' and k like 'skipped_row %'").f "n") 6
  -- a skipped row is no tick error
  eq ((← t.q1 "select count(*) n from event where kind='watchd-tick-error' and (data like '%task #2%' or data like '%agent x1%')").f "n") 0
  ok ((← t.q1 "select v from meta where k='watchd_up'").f "v" != .null) "the tick finished: watchd_up is set"
  -- a command that names the row refuses it, with the row, the column and the value
  has (← t.sw "a" ["task", "show", "2"] { ok := false, env := [("SWARM", some "t")] }).stderr "task #2: priority: not an integer: 'High'"
  has (← t.sw "a" ["task", "show", "3"] { ok := false, env := [("SWARM", some "t")] }).stderr "task #3: duplicate with no dup_of"
  -- repaired, it is forgotten; broken again the same way, it is told again
  t.q_ "update task set priority=2 where id=2"
  tick t
  eq ((← t.q1 "select count(*) n from meta where k='skipped_row task #2'").f "n") 0
  eq ((← t.q1 "select count(*) n from event where kind='skipped-row-fixed' and path='task #2'").f "n") 1
  t.q_ "update task set priority='High' where id=2"
  tick t
  eq (← told t "comms").length 7

-- the repairs swarm/SKILL.md names, by the communicator, on rows that decode
def test_repairs_named_in_the_docs (t : T) : IO Unit := do
  t.agent "comms"
  t.q_ "update swarm set comms='comms' where name='t'"
  for x in ["one", "two", "three"] do t.sw_ "comms" ["task", "add", x]
  t.sw_ "comms" ["task", "priority", "1", "high"]
  eq ((← t.q1 "select priority from task where id=1").f "priority") 2
  let sha := strip (← t.git t.repo ["rev-parse", "HEAD"])
  t.sw_ "comms" ["task", "claim", "2"]; t.sw_ "comms" ["task", "done", "2", "--evidence", sha]
  eq ((← t.q1 "select state, typeof(done_at) ty from task where id=2").f "state") "completed"
  eq ((← t.q1 "select typeof(done_at) ty from task where id=2").f "ty") "integer"
  t.sw_ "comms" ["task", "drop", "3", "--duplicate-of", "1"]
  eq ((← t.q1 "select state, dup_of from task where id=3").f "dup_of") 1

def tests : List Case := [
  ("test_watchd_skips_rows_that_do_not_decode", test_watchd_skips_rows_that_do_not_decode),
  ("test_repairs_named_in_the_docs", test_repairs_named_in_the_docs)]

end SwarmLean.Tests.Cli.BadRows
