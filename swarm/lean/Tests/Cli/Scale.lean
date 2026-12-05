import Tests.Cli.Fixture

/-! cli_scale_spec: the write commands stay fast on a big db (board #138: a write-back quadratic in a table's rows made
hook post-tool take 82 s on 12.6k events, holding the write lock), and so does each view of state --json (board #139),
on 20k events, 500 tasks (2000 for state), 400 agents. A command's cost is its best of three in CPU time (swarm-lean's
and the children it reaped), not wall time, so the run queue and the host's process table (the fakes' ps lists a fixed
table) are out of it; a wall ceiling 10x the CPU bound stays beside it, so a wait on the lock or a sleep still fails.
Load still moves CPU time: with 2 x nproc busy loops beside it, SMT and a lower clock make a run 3-4x the CPU.
CPU in ms, quiet / under 2 x nproc busy loops, on a 24-thread Linux laptop (2026-12-04), and the bound (about 2x the loaded):
hook post-tool 0-10 / 30 (100), post 20 / 90 (200), task claim 10-20 / 70 (200), watchd --once 90-100 / 380 (800),
state --json 30-190 / 100-670 by view (1200). With state scanning the events once per task (board #139's bug) its views but
summary take 1.6-3.6 s quiet, 8-16 s loaded. SCALE_SHOW=1 prints each cost. swarm-tests runs this spec last, each test alone. -/

namespace SwarmLean.Tests.Cli.Scale
open SwarmLean.Tests.Cli

def now : IO Int := return ((← SwarmLean.Sqlite.now).toNat : Int)

/-- `n` rows of `select` (over `i`, 1..n) inserted into `into`. -/
def gen (t : T) (n : Nat) (into select : String) : IO Unit :=
  t.q_ s!"with recursive c(i) as (select 1 union all select i+1 from c where i<{n}) insert into {into} {select} from c"

/-- The db of a long-running swarm, with `a` joined. -/
def big (t : T) : IO Unit := do
  t.agent "a"
  let n ← now
  gen t 400 "agent(name, status, last_active, cwd)" s!"select 'ag'||i, case when i%2 then 'idle' else 'working' end, {n}-i, '/w/'||i"
  gen t 500 "task(title, body, state, owner, lease_until, created_by)"
    s!"select 'task '||i, 'body of task '||i, case when i%5=0 then 'in_progress' when i%5=1 then 'ready' else 'completed' end, case when i%5=0 then 'ag'||i else null end, case when i%5=0 then {n}+3600 else null end, 'a'"
  gen t 600 "msg(ts, frm, dest, body, kind)" s!"select {n}-i, 'ag'||(i%400), 'ag'||((i+1)%400), 'message '||i, 'msg'"
  gen t 340 "workspace(path, branch, agent)" "select '/w/'||i, 'ag'||i||'/1', 'ag'||i"
  gen t 20000 "event(ts, agent, kind, path, data)" s!"select {n}-20000+i, 'ag'||(i%400), 'tool', '/w/'||(i%340)||'/f.lean', 'event '||i"

/-- The CPU time, in clock ticks, of the children this process has reaped: cutime + cstime, fields 16 and 17 of
`/proc/self/stat` (the 14th and 15th words after the last `)`); none where the file cannot be read or parsed. -/
def childTicks : IO (Option Nat) := do
  let some s ← (try some <$> IO.FS.readFile "/proc/self/stat" catch _ => pure none) | return none
  let w := (((s.splitOn ")").getLastD "").splitOn " ").filter (· ≠ "")
  return do (← w[13]?.bind String.toNat?) + (← w[14]?.bind String.toNat?)

/-- Clock ticks a second (`getconf CLK_TCK`, else 100). -/
def clkTck : IO Nat := do
  let o ← try some <$> IO.Process.output { cmd := "getconf", args := #["CLK_TCK"] } catch _ => pure none
  return ((o.bind fun o => (o.stdout.trimAscii.toString).toNat?).filter (· > 0)).getD 100

/-- A run's cost in ms: the CPU of the children it reaped (none where /proc/self/stat cannot be read), and wall time. -/
structure Cost where
  cpu : Option Nat
  wall : Nat

/-- The best of three runs of `act` (load on the machine slows a run, never speeds one), each of CPU and wall. -/
def best3 (act : Nat → IO Unit) : IO Cost := do
  let tck ← clkTck
  let mut c : Option Nat := some 1000000
  let mut w := 1000000
  for i in [0:3] do
    let c0 ← childTicks
    let t0 ← IO.monoMsNow
    act i
    let t1 ← IO.monoMsNow
    let c1 ← childTicks
    w := min w (t1 - t0)
    c := match c, c0, c1 with
      | some b, some a, some z => some (min b ((z - a) * 1000 / tck))
      | _, _, _ => none
  return { cpu := c, wall := w }

/-- Fails when `what` took `ms` or more of CPU (wall, where CPU cannot be read), or 10x `ms` of wall time. -/
def under (what : String) (ms : Nat) (c : Cost) : IO Unit := do
  if (← IO.getEnv "SCALE_SHOW").isSome then IO.println s!"{what}: cpu {c.cpu} ms, wall {c.wall} ms"
  match c.cpu with
  | some cpu => if cpu ≥ ms then fail s!"{what} took {cpu} ms of CPU on a big db (best of three; bound {ms})"
  | none => if c.wall ≥ ms then fail s!"{what} took {c.wall} ms on a big db (best of three; bound {ms})"
  if c.wall ≥ 10 * ms then fail s!"{what} took {c.wall} ms of wall time on a big db (best of three; ceiling {10 * ms})"

def test_write_commands_fast_on_a_big_db (t : T) : IO Unit := do
  big t
  t.fakes
  under "hook post-tool" 100 (← best3 fun _ => discard <| t.hook "a" "post-tool")
  under "post" 200 (← best3 fun i => t.sw_ "a" ["post", "@all", s!"hi {i}"])
  let opens ← t.q "select id from task where state='ready' order by id limit 3"
  under "task claim" 200 (← best3 fun i => t.sw_ "a" ["task", "claim", toString ((opens[i]!.f "id").i)])
  -- watchd's reap: a lapsed claim of an agent that is gone is reopened
  under "watchd --once (reap)" 800 (← best3 fun i => do
    let id := (opens[i]!.f "id").i
    t.q_ "update task set owner='gone', lease_until=1 where id=?" [.int id]
    t.tick
    eq ((← t.q1 "select state from task where id=?" [.int id]).f "state") "ready" "the lapsed claim was not reaped")

-- board #139: state --json, which the panel runs every 3 s, scanned the events once per task and per agent (2-4 s on a
-- db this size); each view's best of three is under 1.2 s of CPU
def test_state_fast_on_a_big_db (t : T) : IO Unit := do
  big t
  t.fakes
  let n ← now
  -- each task's life in events (what task timing reads), and half the agents ended
  gen t 6000 "event(ts, agent, kind, data)"
    s!"select {n}-6000+i, 'ag'||(i%400), case i%3 when 0 then 'task-add' when 1 then 'claim' else 'done' end, '#'||(i%500+1)"
  t.q_ s!"update agent set ended={n}-60 where name like 'ag%' and rowid%2=0"
  -- more open tasks, so a scan per task costs well over what load adds to a clean run
  gen t 1500 "task(title, body, state, created_by)" "select 'more '||i, 'body of more '||i, case when i%2 then 'ready' else 'completed' end, 'a'"
  for v in [[], ["--view", "summary"], ["--view", "board"], ["--view", "overview"], ["--view", "agents"], ["--view", "board", "--task", "7"]] do
    under s!"state --json {" ".intercalate v}" 1200 (← best3 fun _ => t.sw_ "a" (["state", "--json"] ++ v))

def tests : List Case := [("write_commands_fast_on_a_big_db", test_write_commands_fast_on_a_big_db),
  ("state_fast_on_a_big_db", test_state_fast_on_a_big_db)]

end SwarmLean.Tests.Cli.Scale
