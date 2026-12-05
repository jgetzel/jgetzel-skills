import Tests.Cli.Fixture
import SwarmLean.Cmd.Watchd

/-! watchd_spec.lua: watchd races (a peer writes between a read and the write that depends on it, and the write must
not clobber it), end_agent's re-checks and cgroup kill, auto-spawn's lost race, board #91's pool re-read, board #84's
per-pass guard and the loop's guard.

The Lua patched c.all (racing), tasks.pool, proc.run, launch_agent, hc_terminals, reap and ci_poll. Here the passes run
in `TM`, App with a hook before and after each transaction (the peer's write lands between transactions, through its
own connection, `t.q_`), a hook on `Proc.output` and `Git.git`, hc always failing (hc_terminals nil, proc.run nil for
hc kill), and the SWARM_/HC_ variables only as the test sets them. -/

namespace SwarmLean.Tests.Spec.Watchd
open SwarmLean.Tests.Cli
open SwarmLean
open Lean (Json toJson)

/-- What the test monad hooks. -/
structure Hooks where
  /-- the SWARM_* and HC_* variables the passes see (others are the process's) -/
  vars : List (String × String)
  /-- runs before each transaction, with the tables it loads; may throw -/
  before : IO.Ref (List Table → IO Unit)
  /-- runs after each transaction commits: the peer -/
  after : IO.Ref (List Table → IO Unit)
  /-- a fake for a subprocess: some answer, or none to run it -/
  proc : IO.Ref (List String → IO (Option (Option ProcOut)))
  /-- runs before each git call (args, cwd); may throw -/
  git : IO.Ref (List String → Option String → IO Unit)

abbrev TM := ReaderT Hooks App

/-- The tables a transaction reads first, as the hooks see a `Store.run`: none when it starts with a write. -/
def firstReads {α : Type} : Txn α → List Table
  | .read ss _ _ => (ss.map (·.table)).eraseDups
  | _ => []

instance : Store TM where
  run t := do
    let h ← read
    (← h.before.get) (firstReads t)
    let a ← (Store.run t : App _)
    (← h.after.get) (firstReads t)
    pure a
  view ss f := do
    let h ← read
    let ts := (ss.map (·.table)).eraseDups
    (← h.before.get) ts
    let a ← (Store.view ss f : App _)
    (← h.after.get) ts
    pure a
  skipped := (Store.skipped : App _)

instance : Clock TM where
  now := (Clock.now : App _)
  hhmm t := (Clock.hhmm t : App _)

instance : Env TM where
  var k := do
    if k.startsWith "SWARM_" || k.startsWith "HC_" || k.startsWith "CLAUDE_CODE_" then return (← read).vars.lookup k
    (Env.var k : App _)
  out s := (Env.out s : App _)
  err s := (Env.err s : App _)
  stdin := (Env.stdin : App _)
  cwd := (Env.cwd : App _)

instance : Fs TM where
  read p := (Fs.read p : App _)
  list p := (Fs.list p : App _)
  write p s := (Fs.write p s : App _)

instance : Proc TM where
  output argv cwd env := do
    if argv.head? == some "hc" then return (← (← (← read).proc.get) argv).getD none  -- never the real hc
    match ← (← (← read).proc.get) argv with
    | some r => pure r
    | none => (Proc.output argv cwd env : App _)
  exec argv := (Proc.exec argv : App _)
  launcherDir := (Proc.launcherDir : App _)

instance : Git TM where
  git args cwd := do
    (← (← read).git.get) args cwd
    (Git.git args cwd : App _)

instance : Sys TM where
  getpid := (Sys.getpid : App _)
  getppid := (Sys.getppid : App _)
  pidAlive p := (Sys.pidAlive p : App _)
  sleep ms := (Sys.sleep ms : App _)
  nowF := (Sys.nowF : App _)
  date f t := (Sys.date f t : App _)
  hostname := (Sys.hostname : App _)
  environ := (Sys.environ : App _)
  setenv k v := (Sys.setenv k v : App _)
  realpath p := (Sys.realpath p : App _)
  readlink p := (Sys.readlink p : App _)
  kind p f := (Sys.kind p f : App _)
  mtime p := (Sys.mtime p : App _)
  mkdirp p := (Sys.mkdirp p : App _)
  link a b := (Sys.link a b : App _)
  remove p := (Sys.remove p : App _)
  exec argv o := (Sys.exec argv o : App _)
  sqlAt p s stmts ro := (Sys.sqlAt p s stmts ro : App _)
  udsSend p d := (Sys.udsSend p d : App _)

instance : Scoped TM where
  within sc x := do let h ← read; (Scoped.within sc (x.run h) : App _)

instance : Guard TM where
  guard x := do let h ← read; (Guard.guard (x.run h) : App _)

/-- Hooks that do nothing, with SWARM_DB and SWARM_NAME=a, and `vars`. -/
def hooks (t : T) (vars : List (String × String) := []) : IO Hooks := do
  return { vars := vars ++ [("SWARM_DB", t.db), ("SWARM_NAME", "a")]
           before := ← IO.mkRef fun _ => pure ()
           after := ← IO.mkRef fun _ => pure ()
           proc := ← IO.mkRef fun _ => pure none
           git := ← IO.mkRef fun _ _ => pure () }

/-- Runs an action of the test monad on its own connection; an exit fails the test. -/
def run (h : Hooks) (act : TM α) : IO α := do
  match ← (act.run h).run.run (← Ctx.new) with
  | .ok a => pure a
  | .error e => fail s!"exited {e.code}"

/-- The Lua's setup: the db, and the cwd in the repo. -/
def setup (t : T) : IO Unit := do
  Shim.setenv "SWARM_DB" t.db
  IO.Process.setCurrentDir t.repo
  t.q_ "update swarm set comms='t-comms' where name='t'"

def now : IO Int := return (← Sqlite.now).toNat

/-- `fn` once, right after the first transaction whose tables pass `p` (racing: a peer acting in between); the check
that it ran. -/
def racing (h : Hooks) (p : List Table → Bool) (fn : IO Unit) : IO (IO Unit) := do
  let armed ← IO.mkRef true
  h.after.set fun ts => do
    if (← armed.get) && p ts then armed.set false; fn
  return do if ← armed.get then fail "the peer never ran"

/-- `fn` once, right after auto_spawn's own read of the pool: the first task-only read (`poolNow`) after its read of the
agents and meta (the Lua's second tasks.pool call); the check that it ran. -/
def afterSpawnRead (h : Hooks) (fn : IO Unit) : IO (IO Unit) := do
  let st ← IO.mkRef 0
  h.after.set fun ts => do
    match ← st.get with
    | 0 => if ts == [.agent, .«meta»] then st.set 1
    | 1 => if ts == [.task] then st.set 2; fn
    | _ => pure ()
  return do if (← st.get) != 2 then fail "the peer never ran"

/-- What `swarm join` then `task add` + `task claim` leave. -/
def claim (t : T) (name title : String) : IO Unit := do
  let n ← now
  t.q_ "insert or ignore into agent(name,cwd,status,last_active,started,hc) values(?,?,'idle',?,?,?)"
    [.text name, .text t.repo, .int n, .int n, .null]
  t.q_ "insert into task(title,state,owner,lease_until) values(?,'in_progress',?,?)" [.text title, .text name, .int (n + 7200)]

/-- The tables of reap's one read of the scope, before its transactions per task, lock and agent. -/
def reapRead : List Table := [.agent, .task, .lock]

def task1 (t : T) : IO Json := t.q1 "select state, owner from task where id=1"

/-- A row exists (the Lua's truthy peer:one). -/
def exists_ (t : T) (sql : String) : IO Unit := do
  if (← t.q sql).isEmpty then fail s!"no row: {sql}"

/-- An agent row as the pass reads it. -/
def agentRow (h : Hooks) (n : String) : IO Agent := do
  let some a ← run h (Store.view [Sels.agent n] fun db => db.agent n) | fail s!"no agent {n}"
  return a

/-- watchd_tick({ min_free_gib = 0 }) (swarm t's communicator is t-comms): its error, none when every pass ran clean. -/
def tick (h : Hooks) : IO (Option String) :=
  return (← run h (Cmd.Watchd.tick { minFreeGib := 0 } {})).2

-- reap judged a dead from hc ls (bound to t1, only t2 live), but a takeover rebound it to t2 since: spared
def reap_spares_a_rebound_terminal (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  claim t "a" "t"
  t.q_ "update agent set hc='t1'"
  -- the peer acts after reap's one read of the scope
  let ran ← racing h (· == reapRead) (t.q_ "update agent set hc='t2' where name='a'")
  let (out, _) ← run h (Watchd.reap (some ["t2"]) (← now) none)
  ran
  eq out.length 0 (",".intercalate out)
  let a ← t.q1 "select hc, ended from agent"
  eq (a.f "hc") "t2"; eq (a.f "ended") Json.null
  eq ((← task1 t).f "state") "in_progress"

-- an end stopped before its hc kill: reap kills the ended row's terminal hc still lists, not a live row's
def reap_kills_an_ended_rows_terminal (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  claim t "a" "t"
  t.q_ "insert into agent(name, started, hc, ended, status) values('b', 1, 't1', 1, 'ended'), ('c', 1, 't2', 1, 'ended')"
  t.q_ "update agent set hc='t2' where name='a'"
  -- (the test monad drops every hc call: `out` names the terminals reap killed)
  let (out, _) ← run h (Watchd.reap (some ["t1", "t2"]) (← now) none)
  eq out ["terminal b"]

-- a sweep stopped between its worktree remove and the branch delete: the branch sweep deletes an ended agent's
-- merged branch, not its unmerged one nor a live agent's
def sweep_branches_deletes_an_ended_agents_merged_branch (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  let g (args : List String) : IO Unit := discard <| t.git (some t.repo) args
  g ["branch", "x/1"]; g ["branch", "y/1"]
  g ["checkout", "-q", "-b", "x/2"]; g ["commit", "-q", "--allow-empty", "-m", "x2"]; g ["checkout", "-q", "main"]
  run h (Watchd.sweepBranches t.repo ["x"] [])
  let bs := ((← t.git (some t.repo) ["for-each-ref", "--format=%(refname:short)", "refs/heads/"]).splitOn "\n").filter (· != "")
  eq (bs.contains "x/1") false; eq (bs.contains "x/2") true; eq (bs.contains "y/1") true

-- a renew after reap's select of expired leases keeps the task; a fresh lock after its lock select keeps the lock
def reap_keeps_a_renewed_lease_and_a_fresh_lock (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  claim t "a" "t1"
  t.q_ "insert into lock(path,agent,since,lease_until) values('a.txt','a',1,?)" [.int ((← now) + 3600)]
  t.q_ "update task set lease_until=1"
  t.q_ "update agent set ended=1"
  let ran ← racing h (· == reapRead) do t.q_ "update task set lease_until=? where id=1" [.int ((← now) + 3600)]
  let (out, _) ← run h (Watchd.reap none (← now) none)
  ran
  eq out.length 0 (",".intercalate out)
  eq ((← task1 t).f "state") "in_progress"
  t.q_ "update lock set lease_until=1"
  let ran ← racing h (· == reapRead) do t.q_ "update lock set lease_until=?" [.int ((← now) + 3600)]
  let (out, _) ← run h (Watchd.reap none (← now) none)
  ran
  eq out.length 0 (",".intercalate out)
  eq (← t.q "select * from lock").size 1

-- done/renew/block/release by a after its task was reaped and reclaimed by b: refused, b keeps it
-- (each is one transaction in Lean: no peer gets between its read and its write, so b's re-claim comes first)
def done_renew_block_release_by_a_reaped_owner_are_refused (t : T) : IO Unit := do
  setup t
  claim t "a" "t1"
  let acts := [("done", ["--evidence", "e"]), ("renew", ["--lease", "1h"]), ("block", ["q"]), ("release", [])]
  for (act, more) in acts do
    t.q_ "update task set owner='b' where id=1"
    let r ← t.sw "a" (["task", act, "1"] ++ more) { ok := false }
    unless r.code ≠ 0 do fail s!"{act}: not refused"
    let x ← task1 t
    eq (x.f "state") "in_progress" act; eq (x.f "owner") "b" act
    t.q_ "update task set owner='a'"

-- end_agent re-checks what lifecycle judged: e claimed a task since, so it is neither ended nor cleaned
def end_agent_rechecks_a_claim_since (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('e',?,'idle',1,1)" [.text t.repo]
  let row ← agentRow h "e"
  t.q_ "insert into task(title,state,owner,lease_until) values('t','in_progress','e',?)" [.int ((← now) + 3600)]
  discard <| run h (Lifecycle.endAgent row false none)
  eq ((← t.q1 "select ended from agent where name='e'").f "ended") Json.null
  eq ((← task1 t).f "owner") "e"

-- end_agent re-checks stay: e ran `swarm stay` between lifecycle's judgment and the end, so it is kept
def end_agent_rechecks_stay (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('e',?,'idle',1,1)" [.text t.repo]
  let row ← agentRow h "e"
  t.q_ "update agent set stay='reviews' where name='e'"
  discard <| run h (Lifecycle.endAgent row false none)
  eq ((← t.q1 "select ended from agent where name='e'").f "ended") Json.null

-- end_agent kills what the agent left in its cgroup scope (machine.PROC and CGROUP: SWARM_PROC and SWARM_CGROUP)
def end_agent_kills_its_cgroup_scope (t : T) : IO Unit := do
  setup t
  let h ← hooks t [("SWARM_PROC", t.d ++ "/proc"), ("SWARM_CGROUP", t.d ++ "/cg")]
  let scope := t.d ++ "/cg/u/swarm-agent-e-1.scope"
  IO.FS.createDirAll (t.d ++ "/proc/77"); IO.FS.createDirAll scope
  let job := t.d ++ "/cg/u/swarm-job-e-j4.scope"; IO.FS.createDirAll job  -- the agent's job scope, a sibling
  let other := t.d ++ "/cg/u/swarm-job-f-j4.scope"; IO.FS.createDirAll other
  put (t.d ++ "/proc/77/cgroup") "0::/u/swarm-agent-e-1.scope\n"
  put (scope ++ "/memory.peak") "1048576\n"
  t.q_ "insert into agent(name,cwd,status,last_active,started,claude_pid) values('e',?,'idle',1,1,77)" [.text t.repo]
  let row ← agentRow h "e"
  discard <| run h (Lifecycle.endAgent row false none)
  unless (← t.q1 "select ended from agent where name='e'").f "ended" != Json.null do fail "e not ended"
  eq (← slurp (scope ++ "/cgroup.kill")) "1"
  eq (← slurp (job ++ "/cgroup.kill")) "1"
  eq (← (other ++ "/cgroup.kill" : System.FilePath).pathExists) false

/-- hc faked: each call's argv logged, `hc ls` of `ls`'s labels answering `terms`, every other `hc` exit 0 with no output. -/
def fakeHc (h : Hooks) (ls : List String) (terms : String) : IO (IO.Ref (Array (List String))) := do
  let calls ← IO.mkRef #[]
  h.proc.set fun argv => do
    if argv.head? != some "hc" then return none
    calls.modify (·.push argv)
    return some (some { code := 0, stdout := if argv == ls then terms else "", stderr := "" })
  return calls

/-- board #212: ending an agent kills and removes its job terminals on other machines (not its own terminal or a local one) and
gives each of its jobs without a job-end one, lost. -/
def end_agent_kills_its_remote_job_terminals (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  let calls ← fakeHc h ["hc", "ls", "--json", "--label", "swarm-agent=e"]
    "{\"terminals\":[{\"address\":\"desktop/t9\",\"state\":\"live\"},{\"address\":\"t5\",\"state\":\"live\"}]}"
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('e',?,'idle',1,1)" [.text t.repo]
  let ts ← now
  t.q_ "insert into event(ts,agent,kind,path,data) values(?,'e','job-start','7','{\"machine\":\"desktop\",\"hc\":\"desktop/t9\"}')" [.int ts]
  let row ← agentRow h "e"
  discard <| run h (Lifecycle.endAgent row false none)
  let cs := (← calls.get).toList
  unless cs.contains ["hc", "kill", "desktop/t9"] && cs.contains ["hc", "rm", "desktop/t9"] do fail s!"not killed and removed: {cs}"
  if cs.contains ["hc", "kill", "t5"] then fail "a local terminal killed"
  let en := ((← t.q1 "select data from event where kind='job-end' and path='7'").f "data").s?.getD ""
  unless (en.splitOn "\"lost\"").length > 1 && (en.splitOn "agent ended").length > 1 do fail s!"no lost job-end: {en}"

/-- board #212: watchd's sweep ends a remote job whose `swarm run` pid is dead (terminal killed, job-end lost) and leaves one with a
live pid alone. -/
def gone_tick_ends_a_job_whose_submitter_is_gone (t : T) : IO Unit := do
  setup t
  let h ← hooks t [("HC_TERMINAL_ID", "t1")]
  let calls ← fakeHc h ["hc", "ls", "--json"] "{\"terminals\":[]}"
  let ts ← now
  let live := (← IO.Process.getPID)
  for (id, pid) in [("1", 2000000000), ("2", live.toNat)] do
    t.q_ s!"insert into event(ts,agent,kind,path,data) values(?,'e','job-start','{id}','{"{"}\"machine\":\"desktop\",\"hc\":\"desktop/t{id}\",\"pid\":{pid},\"claim\":\"c{id}\"{"}"}')" [.int ts]
  run h (SwarmLean.Run.goneTick ts none false)
  let cs := (← calls.get).toList
  unless cs.contains ["hc", "kill", "desktop/t1"] do fail s!"dead submitter's terminal not killed: {cs}"
  if cs.contains ["hc", "kill", "desktop/t2"] then fail "a live submitter's job killed"
  let en := ((← t.q1 "select data from event where kind='job-end' and path='1'").f "data").s?.getD ""
  unless (en.splitOn "submitter gone").length > 1 do fail s!"no lost job-end: {en}"
  eq ((← t.q1 "select count(*) as n from event where kind='job-end'").f "n") (Json.num 1)

/-- board #2378: a whole-machine claim with a ticket queued behind it is reported once its wait passes the knob, to its
submitter and to the waiter's communicator, once; nothing is ended. The ledger is the real script's, on the fixture's
scratch state (an idle 8-core machine). -/
def claim_wait_tick_reports_a_long_claim_once (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  let dir := (← IO.getEnv "SWARM_COMPUTE_DIR").getD (t.d ++ "/.state/swarm-compute")
  let t0 := (← now) - 10000
  let pid := (← IO.Process.getPID).toNat
  IO.FS.createDirAll s!"{dir}/claims"; IO.FS.createDirAll s!"{dir}/queue"
  put s!"{dir}/claims/c1" s!"8 16777216 p{pid} {t0} e batch.sh\n"
  put s!"{dir}/queue/q1" s!"{t0} 4 2097152 b\n"
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('e',?,'working',1,1)" [.text t.repo]
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('b',?,'working',1,1)" [.text t.repo]
  t.q_ s!"insert into event(ts,agent,kind,path,data) values(?,'e','job-start','9','{"{"}\"claim\":\"c1\",\"pid\":{pid},\"detached\":true{"}"}')" [.int (← now)]
  let msgs : IO (Array Json) := t.q "select dest, body from msg order by id"
  run h (SwarmLean.Run.claimWaitTick (t0 + 1800) 1800)
  eq (← msgs).size 0
  run h (SwarmLean.Run.claimWaitTick (t0 + 1801) 1800)
  let ms ← msgs
  eq (ms.toList.map (·.f "dest")) [Json.str "e", Json.str "t-comms"]
  has ((ms[0]?).map (·.f "body") |>.getD .null) "claim wait on this machine: job j9 (e, the whole machine) has held 30m while others wait behind it: b (4 cores 2.0G, 30m)"
  eq ((← t.q1 "select path from event where kind='claim-wait'").f "path") "here/c1"
  run h (SwarmLean.Run.claimWaitTick (t0 + 1900) 1800)
  eq (← msgs).size 2
  -- a report only: the claim and the ticket are still there
  unless (← System.FilePath.pathExists s!"{dir}/claims/c1") && (← System.FilePath.pathExists s!"{dir}/queue/q1") do fail "the claim or the ticket went"

/-- The launch script (SWARM_LAUNCH) faked: each call's argv logged, `onLaunch n` run on the nth, stdout `hc<n>`. -/
def fakeLaunch (h : Hooks) (launch : String) (onLaunch : Nat → IO Unit := fun _ => pure ()) :
    IO (IO.Ref (Array (List String))) := do
  let launched ← IO.mkRef #[]
  h.proc.set fun argv => do
    if argv.head? != some launch then return none
    launched.modify (·.push argv)
    let n := (← launched.get).size
    onLaunch n
    return some (some { code := 0, stdout := s!"hc{n}", stderr := "" })
  return launched

/-- Hooks with the launch script and the swarm/ dir (brief.md, settings.template.json) set. -/
def spawnHooks (t : T) : IO Hooks := do
  hooks t [("SWARM_LAUNCH", t.d ++ "/launch"), ("SWARM_HERE", ← swarmDir)]

-- auto-spawn: a peer claims the task between pool() and the reserve; nothing launches, the peer keeps it
def auto_spawn_loses_the_race_for_a_task (t : T) : IO Unit := do
  setup t
  let h ← spawnHooks t
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('t-comms',?,'working',1,1)" [.text t.repo]
  t.q_ "insert into task(title) values('do it')"
  let launched ← fakeLaunch h (t.d ++ "/launch")
  -- after auto_spawn's own read (the reserve's check runs in its write transaction: no peer gets in)
  let ran ← afterSpawnRead h do
    t.q_ "insert into agent(name,cwd,status,last_active,started) values('t-1',?,'working',1,1)" [.text t.repo]
    t.q_ "update task set state='in_progress', owner='t-1', lease_until=strftime('%s','now')+7200 where id=1"
  -- cap 2: with t-1 live there is room for t-2, so the spawn is tried and its reserve loses (cap 1 would stop before it)
  t.q_ "insert or replace into meta(k,v) values('agent_min','2')"
  eq (← tick h) Json.null
  ran
  eq (← launched.get).size 0
  eq ((← task1 t).f "owner") "t-1"
  eq (← t.q "select 1 from agent where name='t-2'").size 0
  eq (← t.q "select 1 from msg where dest='t-comms'").size 0  -- a lost race is no launch failure

-- board #91: a task freed while auto-spawn launches (its last dependency done) is staffed before lower-priority ones
-- of the pool lifecycle read. X (#1) is claimed, L1 (#2) and L2 (#3) are open at P2, H (#4, P0) waits on X; X goes
-- done during L1's launch. Room for two: they go to L1 and H, not L1 and L2.
def board91_a_task_freed_during_a_launch_is_staffed_first (t : T) : IO Unit := do
  setup t
  let h ← spawnHooks t
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('t-comms',?,'working',1,1)" [.text t.repo]
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('t-1',?,'working',1,1)" [.text t.repo]
  t.q_ "insert into task(title,state,owner,lease_until) values('X','in_progress','t-1',?)" [.int ((← now) + 7200)]
  t.q_ "insert into task(title,qpos) values('L1',2)"
  t.q_ "insert into task(title,qpos) values('L2',3)"
  t.q_ "insert into task(title,deps,qpos) values('H','1',1)"  -- first in Ready
  t.q_ "insert or replace into meta(k,v) values('agent_min','3')"
  let launched ← fakeLaunch h (t.d ++ "/launch") fun n => do
    if n == 1 then t.q_ "update task set state='completed', lease_until=null where id=1"
  eq (← tick h) Json.null
  let st := (← t.q "select id, state from task order by id").map fun r => (r.f "id", r.f "state")
  let state (i : Int) : Json := ((st.find? (·.1 == toJson i)).map (·.2)).getD .null
  eq (← launched.get).size 2 (repr (toJson st.toList))
  eq (state 2) "in_progress"; eq (state 4) "in_progress"; eq (state 3) "ready"

-- board #91, and in the claim's own transaction: X done after auto_spawn's read of the pool, before the reserve
def board91_a_task_freed_before_the_reserve_is_staffed_first (t : T) : IO Unit := do
  setup t
  let h ← spawnHooks t
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('t-comms',?,'working',1,1)" [.text t.repo]
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('t-1',?,'working',1,1)" [.text t.repo]
  t.q_ "insert into task(title,state,owner,lease_until) values('X','in_progress','t-1',?)" [.int ((← now) + 7200)]
  t.q_ "insert into task(title,qpos) values('L',2)"
  t.q_ "insert into task(title,deps,qpos) values('H','1',1)"  -- first in Ready
  t.q_ "insert or replace into meta(k,v) values('agent_min','2')"
  discard <| fakeLaunch h (t.d ++ "/launch")
  let ran ← afterSpawnRead h (t.q_ "update task set state='completed', lease_until=null where id=1")  -- right after auto_spawn's read
  eq (← tick h) Json.null
  ran
  eq ((← t.q1 "select state from task where id=3").f "state") "in_progress"
  eq ((← t.q1 "select state from task where id=2").f "state") "ready"

-- board #84: each pass under its own pcall: reap failing ends reap alone; the notices still run, and the tick raises it
-- (reap fails at its one read of the scope, the closest seam to the Lua's patched reap; the tick returns its errors)
def board84_reap_failing_ends_reap_alone (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  -- x is the swarm's: comms hears only its own agents' questions (board #135)
  t.q_ "insert into agent(name,cwd,status,last_active,started) values('x',?,'working',1,1)" [.text t.repo]
  t.q_ "insert into task(title,state,owner,question,lease_until) values('q','needs_input','x','which way?',4000000000)"
  let armed ← IO.mkRef true
  h.before.set fun ts => do
    if (← armed.get) && ts == reapRead then armed.set false; throw (IO.userError "boom")
  let err ← tick h
  has (err.getD "") "reap: boom"
  exists_ t "select 1 from msg where dest='t-comms' and body like '%is blocked on #1%'"
  exists_ t "select 1 from event where kind='task-blocked' and path='1'"

-- the whole iteration is under pcall: an error in a pass that was not wrapped (ci_poll) used to end watchd, and so did
-- one in the loop's own read of the record
-- (the tick error's memory is the loop's St, so the two failing ticks run in one loop, the second taking the record
-- away so it ends; Lean's loop returns only why, so up is read as meta watchd_up)
def the_whole_iteration_is_under_pcall (t : T) : IO Unit := do
  setup t
  let h ← hooks t
  t.q_ "insert or replace into meta(k,v) values('watchd','me')"
  -- ci_poll raises: its gh call is the seam (swarm t's `ci` knob on)
  t.q_ "insert into meta(scope,k,v) values('t','ci','on')"
  let booms ← IO.mkRef 0
  h.proc.set fun argv => do
    if argv.take 2 == ["gh", "api"] then
      booms.modify (· + 1)
      t.q_ "delete from meta where k='ci_polled'"  -- polled again on the next tick
      if (← booms.get) == 2 then t.q_ "delete from meta where k='watchd'"
      throw (IO.userError "boom")
    return none
  let opts : SwarmLean.Watchd.Opts := { minFreeGib := 0, once := false, interval := 0 }
  eq (← run h (Cmd.Watchd.loop "me" opts)) ": its record is gone"
  eq (← booms.get) 2
  eq (← t.q1 "select v from meta where k='watchd_up'") Json.null  -- up false
  eq (← t.q "select 1 from event where kind='watchd-tick-error'").size 1  -- once per distinct message
  h.proc.set fun _ => pure none
  t.q_ "insert or replace into meta(k,v) values('watchd','me')"
  eq (← run h (Cmd.Watchd.loop "me" { opts with once := true })) Json.null
  eq ((← t.q1 "select v from meta where k='watchd_up'").f "v") "me"
  h.before.set fun _ => throw (IO.userError "database is locked")
  eq (← run h (Cmd.Watchd.loop "me" { opts with once := true })) Json.null

def tests : List Case := [
  ("reap_spares_a_rebound_terminal", reap_spares_a_rebound_terminal),
  ("reap_kills_an_ended_rows_terminal", reap_kills_an_ended_rows_terminal),
  ("sweep_branches_deletes_an_ended_agents_merged_branch", sweep_branches_deletes_an_ended_agents_merged_branch),
  ("reap_keeps_a_renewed_lease_and_a_fresh_lock", reap_keeps_a_renewed_lease_and_a_fresh_lock),
  ("done_renew_block_release_by_a_reaped_owner_are_refused", done_renew_block_release_by_a_reaped_owner_are_refused),
  ("end_agent_rechecks_a_claim_since", end_agent_rechecks_a_claim_since),
  ("end_agent_rechecks_stay", end_agent_rechecks_stay),
  ("end_agent_kills_its_cgroup_scope", end_agent_kills_its_cgroup_scope),
  ("end_agent_kills_its_remote_job_terminals", end_agent_kills_its_remote_job_terminals),
  ("gone_tick_ends_a_job_whose_submitter_is_gone", gone_tick_ends_a_job_whose_submitter_is_gone),
  ("claim_wait_tick_reports_a_long_claim_once", claim_wait_tick_reports_a_long_claim_once),
  ("auto_spawn_loses_the_race_for_a_task", auto_spawn_loses_the_race_for_a_task),
  ("board91_a_task_freed_during_a_launch_is_staffed_first", board91_a_task_freed_during_a_launch_is_staffed_first),
  ("board91_a_task_freed_before_the_reserve_is_staffed_first", board91_a_task_freed_before_the_reserve_is_staffed_first),
  ("board84_reap_failing_ends_reap_alone", board84_reap_failing_ends_reap_alone),
  ("the_whole_iteration_is_under_pcall", the_whole_iteration_is_under_pcall)]

end SwarmLean.Tests.Spec.Watchd
