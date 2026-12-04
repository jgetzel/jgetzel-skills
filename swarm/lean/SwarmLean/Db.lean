import SwarmLean.Db.Rows

namespace SwarmLean

/-- The whole database: every table of the schema as its rows (in rowid or key order, as loaded), and the id the next
insert into each AUTOINCREMENT table gets. A command loads only the tables it reads (`Table`); the others stay empty
here and only gain the rows it inserts. `swarm` is the swarm whose view it is (the store's scope; `''` for a repo's or
the machine's), which `@all` and a reader's inbox name. -/
structure Db where
  agents : List Agent := []
  msgs : List Msg := []
  cursors : List Cursor := []
  tasks : List Task := []
  locks : List Lock := []
  conflicts : List Conflict := []
  pairkeys : List Pairkey := []
  metas : List Meta := []
  events : List Event := []
  workspaces : List Workspace := []
  cis : List Ci := []
  taskNext : Nat := 1
  msgNext : Nat := 1
  eventNext : Nat := 1
  swarm : String := ""
  /-- the rows the read skipped because they do not decode (watchd's reads only, `Store.skipped`), as (table, key
  cells as text): they are there, unread; nothing may take one for gone -/
  bad : List (String × String) := []
  /-- the agents a skipped task, lock or worktree row names: kept as if they held it (nothing ends them for want of it) -/
  held : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- A table of the schema. -/
inductive Table
  | agent | msg | cursor | task | lock | conflict | pairkey | «meta» | event | workspace | ci
  deriving DecidableEq, Repr

/-- The table named `t` in the schema. -/
def Table.ofName : String → Option Table
  | "agent" => some .agent | "msg" => some .msg | "cursor" => some .cursor | "task" => some .task | "lock" => some .lock
  | "conflict" => some .conflict | "pairkey" => some .pairkey | "meta" => some .«meta» | "event" => some .event
  | "workspace" => some .workspace | "ci" => some .ci | _ => none

/-- Whether the read skipped row `key` of table `t`: it is in the db but does not decode. -/
def Db.skips (db : Db) (t key : String) : Bool := db.bad.contains (t, key)

/-- The keys of the rows of table `t` the read skipped. -/
def Db.skipped (db : Db) (t : String) : List String := db.bad.filterMap fun (x, k) => if x == t then some k else none

/-- The task with id `i`. -/
def Db.find (db : Db) (i : Int) : Option Task := db.tasks.find? (fun t => (t.id : Int) == i)

/-- `db` with `f` applied to the task with id `i`. -/
def Db.set (db : Db) (i : Int) (f : Task → Task) : Db :=
  { db with tasks := db.tasks.map fun t => if (t.id : Int) = i then f t else t }

/-- The agent row named `n`. -/
def Db.agent (db : Db) (n : String) : Option Agent := db.agents.find? (·.name == n)

/-- `db` with `f` applied to the agent row named `n`. -/
def Db.setAgent (db : Db) (n : String) (f : Agent → Agent) : Db :=
  { db with agents := db.agents.map fun a => if a.name = n then f a else a }

/-- The meta row with key `k`. -/
def Db.getMeta (db : Db) (k : String) : Option Meta := db.metas.find? (·.k == k)

/-- `db` with meta `k` set to `v` (insert or replace). -/
def Db.setMeta (db : Db) (k : String) (v : Option String) : Db :=
  if db.metas.any (·.k == k) then { db with metas := db.metas.map fun m => if m.k = k then { m with v } else m }
  else { db with metas := db.metas ++ [{ k, v }] }

/-- `db` with an event appended to the log (db.log). -/
def Db.log (db : Db) (ts : Int) (agent : Option String) (kind : String) (path data : Option String) : Db :=
  { db with events := db.events ++ [{ id := db.eventNext, ts, agent, kind, path, data }], eventNext := db.eventNext + 1 }

/-- The cursor row of agent `n`. -/
def Db.cursor (db : Db) (n : String) : Option Cursor := db.cursors.find? (·.agent == n)

end SwarmLean
