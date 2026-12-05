import Tests.Cli.Fixture
import SwarmLean.Lib.Machine
import SwarmLean.Real
import SwarmLean.Db.Tasks
import SwarmLean.Lib.Watchd

/-! cli_lifecycle_spec.lua: join/leave, locks, sweep, landed agents, digests, CI, block/unblock, task deps. -/

namespace SwarmLean.Tests.Cli.Lifecycle
open SwarmLean.Tests.Cli
open SwarmLean.Sqlite (Val)
open Lean (Json toJson)

def now : IO Int := return (← Shim.nowF).toUInt64.toNat
/-- OLD: an hour ago. -/
def old : IO Int := return (← now) - 3600
def ok (b : Bool) (msg := "assertion failed") : IO Unit := unless b do fail msg
def exists_ (p : String) : IO Bool := (p : System.FilePath).pathExists
def rmtree (p : String) : IO Unit := discard <| IO.Process.output { cmd := "rm", args := #["-rf", p] }
def mkdirp (p : String) : IO Unit := IO.FS.createDirAll p
def touch (p : String) (at_ : Option Int := none) : IO Unit :=
  discard <| IO.Process.output { cmd := "touch", args := match at_ with | some n => #["-d", s!"@{n}", p] | none => #[p] }
def count (s sub : String) : Nat := (s.splitOn sub).length - 1
def state (t : T) : IO Json := do
  return (Json.parse (← t.sw "a" ["state", "--json"]).stdout).toOption.getD .null
def tasksOf (j : Json) : Array Json := match j.f "tasks" with | .arr a => a | _ => #[]
def swp (pr : String) : Opts := { env := [("SWARM_PROC", some pr)] }

def commsTick (t : T) : IO Unit :=
  t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"]
def idle (t : T) (name : String) (kw : List (String × Val) := []) : IO Unit := do
  let o : List (String × Val) :=
    [("status", "idle"), ("last_active", .int (← old)), ("waiter", .int (← IO.Process.getPID).toNat)]  -- a live waiter
  t.agent name (o.filter (fun (k, _) => !kw.any (·.1 == k)) ++ kw)
def ended (t : T) (name : String) : IO Bool :=
  return (← t.q1 "select ended from agent where name=?" [.text name]).f "ended" != .null
/-- Reuse on below 50k, and `n` (sonnet) finished a task labelled x: task #1 (board #186). -/
def finished (t : T) (n : String) : IO Unit := do
  t.sw_ "comms" ["limits", "--reuse-below", "50000"]
  t.q_ "update agent set model='sonnet' where name=?" [.text n]
  t.q_ "insert into task(title,state,owner,evidence,labels,done_at) values('done','completed',?,'sha','x',1)" [.text n]
def offers (t : T) (n : String) : IO Nat :=
  return (← t.q "select 1 x from msg where dest=? and body like '%Related tasks%'" [.text n]).size
def branches (t : T) : IO String := t.git t.repo ["branch", "--list", "w2"]
def commitWip (t : T) (name : String) : IO Unit := do
  t.write "b" name "wip"
  discard <| t.git t.wt ["add", "."]
  discard <| t.git t.wt ["commit", "-qm", "wip"]
/-- Same content, different commits, on w2 and main. -/
def squash (t : T) : IO Unit := do
  for who in ["b", "a"] do
    t.write who "a.txt" "squashed"
    discard <| t.git (← t.cwdOf who) ["commit", "-qam", "change"]
def oldWt (t : T) (path : String) : IO Unit := do
  let gd := strip (← t.git path ["rev-parse", "--absolute-git-dir"])
  for p in [path, gd ++ "/logs/HEAD"] do touch p (some (← old))

def fakeProc (t : T) : IO String := do
  let r := t.d ++ "/proc"
  mkdirp (r ++ "/pressure")
  put (r ++ "/uptime") "10000.0 0\n"
  put (r ++ "/meminfo") "MemTotal: 32000000 kB\nMemAvailable: 20000000 kB\n"
  for k in ["memory", "cpu"] do put (r ++ "/pressure/" ++ k) "some avg10=1.0 avg60=0 avg300=0 total=0\n"
  -- machine.procs() reads the fixture
  discard <| t.fake "ps" "#!/bin/sh\ncat \"$SWARM_PROC\"/[0-9]*/ps 2>/dev/null; exit 0\n"
  return r
def addProc (r : String) (pid ppid : Nat) (comm : String) (argv : List String) (cwd : Option String := none)
    (cpu : String := "0:00") : IO Unit := do
  let d := s!"{r}/{pid}"
  mkdirp d
  let f := ["S", toString ppid] ++ List.replicate 17 "0" ++ [toString ((10000 - 240) * 100), "0", "0"]  -- starttime (CLK_TCK 100), vsize, rss
  put (d ++ "/stat") s!"{pid} ({comm}) {" ".intercalate f}"
  put (d ++ "/cmdline") ("\u0000".intercalate argv ++ "\u0000")
  put (d ++ "/oom_score_adj") "0"
  put (d ++ "/ps") s!"{pid} {ppid} 0 4:00 {cpu} {" ".intercalate argv}\n"
  if let some c := cwd then discard <| IO.Process.output { cmd := "ln", args := #["-s", c, d ++ "/cwd"] }

-- ---- join, leave, who ----
def test_join_leave_who (t : T) : IO Unit := do
  t.liveHc ["t1", "t2"]
  t.sw_ "x" ["join"]
  t.q_ "insert into msg(ts,frm,dest,body) values(0,'x','@all','older run')"
  t.sw_ "a" ["join"] { hc := some "t1" }
  eq ((← t.q1 "select last_msg_id n from cursor where agent='a'").f "n") 1  -- skips older broadcasts
  has (← t.sw "a" ["join"] { hc := some "t2", ok := false }).stderr "a is bound to t1; this terminal is t2. `swarm join --takeover`"
  t.sw_ "a" ["join", "--takeover", "--model", "opus"] { hc := some "t2" }
  let a ← t.q1 "select hc, model from agent where name='a'"
  eq [a.f "hc", a.f "model"] ["t2", "opus"]
  eq ((← t.q1 "select data from event where kind='takeover'").f "data") "t1 -> t2"
  eq (← t.sw "a" ["join", "p", "q"] { ok := false }).code 2  -- bad usage
  t.sw_ "b" ["join"]
  t.q_ "insert into lock(path,agent,since,lease_until) values('x.txt','b',0,9999999999)"
  t.q_ "insert into task(title,state,owner,lease_until) values('t','in_progress','b',9999999999)"
  t.q_ "update agent set ctx_tokens=52000 where name='b'"
  let who := (← t.sw "x" ["who"]).stdout
  has who "machine: "
  has (splitlines who) "b idle ctx=52k idle=0m cache=warm wt: ? locks: x.txt"
  t.sw_ "x" ["leave", "b"]
  let b ← t.q1 "select status, ended is not null e from agent where name='b'"
  eq [b.f "status", b.f "e"] (json% ["ended", 1])
  let tk ← t.q1 "select state, owner from task"
  eq [tk.f "state", tk.f "owner", toJson (← t.q "select * from lock")] (json% ["ready", null, []])
  hasnt (← t.sw "x" ["who"]).stdout "\nb "
  has (← t.sw "b" ["leave"] { ok := false }).stderr "b was ended at"  -- fenced
  t.sw_ "b" ["join"]
  let b ← t.q1 "select status, ended from agent where name='b'"
  eq [b.f "status", b.f "ended"] (json% ["idle", null])
  let kinds := (← t.q "select kind from event where agent='b' order by id").map (·.f "kind")
  eq kinds ["join", "leave", "join"]

def test_who_flags_stale_herdr_copies (t : T) : IO Unit := do
  let home := strip (← t.exec ["mktemp", "-d", s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/swarm-home-XXXXXX"]).stdout
  t.defer (rmtree home)
  mkdirp (home ++ "/mods/jgetzel-tabs")
  let run : IO String := return (← t.sw "x" ["who"] { env := [("HERDR_APP_HOME", some home)] }).stdout
  has (← run) "out of date: run install.sh"
  let stamp := ((← t.exec ["sh", "-c", herdrStampCmd] { cwd := (← swarmDir) ++ "/../herdr-mods" }).stdout.splitOn " ").head!
  put (home ++ "/jgetzel-install.stamp") (stamp ++ "\n")
  hasnt (← run) "out of date"

def test_branch_fallback_for_wt (t : T) : IO Unit := do
  t.agent "w2"; t.q_ "update agent set wt=null"
  discard <| t.git t.wt ["branch", "-m", "w2", "w2/x"]
  has (← t.sw "w2" ["who"]).stdout "wt: wt"

-- ---- locks ----
def test_lock_prefix_and_overlap (t : T) : IO Unit := do
  t.agent "a"; t.agent "b"
  t.sw_ "a" ["lock", "migrations/0070*"]
  eq ((← t.edit "b" "migrations/0070_x.sql").f "permissionDecision") "deny"
  t.sw_ "a" ["lock", "docs/"]
  eq ((← t.edit "b" "docs/x/y.md").f "permissionDecision") "deny"
  ok ((← t.sw "b" ["lock", "docs/x.md"] { ok := false }).code != 0)
  ok ((← t.sw "b" ["lock", "migrations/0070_a.sql"] { ok := false }).code != 0)
  t.sw_ "b" ["lock", "other/"]
  -- two globs neither of which covers the other can still share a file: m/a.lua (swarm/model: locksDisjoint)
  t.sw_ "a" ["lock", "m/*.lua"]
  ok ((← t.sw "b" ["lock", "m/a*"] { ok := false }).code != 0)
  t.sw_ "b" ["lock", "m/*.txt"]  -- no file ends in both .lua and .txt

def test_lock_released_when_work_lands (t : T) : IO Unit := do
  t.agent "a"
  discard <| t.edit "a" "a.txt"
  t.sw_ "a" ["lock", "a.txt"]
  t.tick
  eq (← t.q "select * from lock").size 1  -- no change yet: not seen
  t.write "a" "a.txt" "changed"
  t.tick
  eq ((← t.q1 "select seen from lock").f "seen") 1
  discard <| t.git t.repo ["commit", "-qam", "land"]
  discard <| t.exec ["git", "worktree", "prune"] { cwd := t.repo }
  t.tick  -- main moved to include the change: the file left a's working set
  eq (← t.q "select * from lock") (json% [])

-- sw-global §4, per repo: a lock whose holder is no live agent of any swarm goes; a live holder's stays
def test_watchd_drops_a_gone_holders_lock (t : T) : IO Unit := do
  t.agent "a"; t.agent "b"
  t.sw_ "a" ["lock", "a.txt"]; t.sw_ "b" ["lock", "b.txt"]
  t.q_ "update agent set ended=1 where name='a'"
  t.tick
  eq ((← t.q "select path from lock").map (·.f "path")) #[Json.str "b.txt"]
  eq ((← t.q1 "select data from event where kind='reap' and path='a.txt'").f "data") "holder gone"

-- review of #75: the conflict table is the machine's; one repo's pass dropped every other repo's conflicts
def test_conflict_pass_keeps_other_repos_conflicts (t : T) : IO Unit := do
  t.agent "a"; t.agent "b"
  discard <| t.edit "a" "x.txt"; discard <| t.edit "b" "y.txt"
  t.write "a" "x.txt" "x"; t.write "b" "y.txt" "y"
  -- p and q are agents of another repo; a and b no longer touch one file, so their row is this pass's to drop
  t.q_ "insert into conflict(a, b, path, since) values('p', 'q', 'f.txt', 1), ('a', 'b', 'g.txt', 1)"
  t.tick
  eq ((← t.q "select a from conflict").map (·.f "a")) #[Json.str "p"]

def test_bash_lock_violation (t : T) : IO Unit := do
  t.agent "a"; t.agent "b"
  discard <| t.edit "b" "b.txt"
  t.sw_ "a" ["lock", "a.txt"]
  t.write "b" "a.txt" "sneaky"
  t.tick
  has (← t.sw "b" ["read"]).stdout "violation"
  has (← t.sw "a" ["read"]).stdout "locked path"

def test_hard_lock_deny (t : T) : IO Unit := do
  t.agent "a"; t.agent "b"
  t.sw_ "a" ["lock", "*.txt", "--reason", "refactor"]
  let out ← t.edit "b" "a.txt"
  eq (out.f "permissionDecision") "deny"
  has (out.f "permissionDecisionReason") "locked by a"
  has (out.f "permissionDecisionReason") "swarm post a"
  eq (← t.edit "a" "a.txt") (json% {})
  t.sw_ "a" ["unlock", "*.txt"]
  eq ((← t.edit "b" "a.txt").f "permissionDecision") Json.null

-- A lock typed in a subdirectory, or with ./, is the repo-relative path the edit hook sees.
def test_lock_path_is_repo_relative (t : T) : IO Unit := do
  t.agent "a"; t.agent "b"
  let sub := (← t.cwdOf "a") ++ "/sub"
  mkdirp sub
  has (← t.sw "a" ["lock", "x.txt"] { cwd := some sub }).stdout "locked sub/x.txt"
  eq ((← t.edit "b" "sub/x.txt").f "permissionDecision") "deny"
  t.sw_ "a" ["unlock", "./x.txt"] { cwd := some sub }
  eq ((← t.edit "b" "sub/x.txt").f "permissionDecision") Json.null
  t.sw_ "a" ["lock", "app/[id]/page.tsx"]  -- glob characters in a literal path still cover that path
  eq ((← t.edit "b" "app/[id]/page.tsx").f "permissionDecision") "deny"

/-- An edit of `path` from a session in this repo, as `who`. -/
def editFrom (t : T) (who path : String) : IO Json :=
  t.hook who "pre-tool" (Json.mkObj [("tool_name", "Edit"), ("tool_input", Json.mkObj [("file_path", path)]),
    ("cwd", t.repo)])

-- sw-global §2: a lock is keyed by (repo, path) and holds for every swarm in its repo
def test_lock_across_swarms_and_repos (t : T) : IO Unit := do
  t.agent "a"; t.agent "b"
  t.q_ "insert into swarm(name, created) values('u', 0)"
  t.sw_ "x" ["join"] { env := [("SWARM", some "u")] }
  eq ((← t.q1 "select swarm from agent where name='x'").f "swarm") "u"
  t.sw_ "a" ["lock", "a.txt"]
  -- a peer of another swarm in the same repo: refused, and its edit denied
  has (← t.sw "x" ["lock", "a.txt"] { ok := false }).stderr "locked by a"
  has ((← t.edit "x" "a.txt").f "permissionDecisionReason") "locked by a"
  -- the same path in another repo: a file there is checked against that repo's locks, not this one's
  let ext := t.d ++ "/ext"
  IO.FS.createDirAll ext
  discard <| t.git ext ["init", "-q"]
  eq ((← editFrom t "b" (ext ++ "/a.txt")).f "permissionDecision") Json.null
  has (← t.sw "x" ["lock", "a.txt"] { cwd := some ext }).stdout "locked a.txt"
  eq (← t.q "select repo, path, agent from lock order by agent")
    (json% [{"repo": $(t.repo), "path": "a.txt", "agent": "a"}, {"repo": $(ext), "path": "a.txt", "agent": "x"}])
  has ((← editFrom t "a" (ext ++ "/a.txt")).f "permissionDecisionReason") "locked by x"
  t.sw_ "x" ["unlock", "a.txt"] { cwd := some ext }
  eq ((← t.q "select agent from lock").map (·.f "agent")) #[Json.str "a"]

-- ---- sweep ----
def test_sweep (t : T) : IO Unit := do
  oldWt t t.wt
  let pr ← fakeProc t
  let sweep : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] (swp pr)
  hasnt (← t.sw "a" ["watchd", "--dry-run"] (swp pr)).stdout t.wt  -- no workspace row made it: never swept
  sweep; ok (← exists_ t.wt) "a worktree no workspace row made"
  t.made t.wt
  has (← t.sw "a" ["watchd", "--dry-run"] (swp pr)).stdout t.wt
  ok (← exists_ t.wt)
  addProc pr 500 1 "bash" ["bash"] (some t.wt)
  sweep; ok (← exists_ t.wt) "a process is in it"
  rmtree (pr ++ "/500")
  t.agent "x" [("cwd", .text (t.wt ++ "/sub"))]
  sweep; ok (← exists_ t.wt) "a live agent's cwd is in it"
  t.q_ "update agent set ended=1 where name='x'"
  t.write "b" "new.txt" "wip"
  oldWt t t.wt
  sweep; ok (← exists_ t.wt) "dirty"
  IO.FS.removeFile (t.wt ++ "/new.txt")
  commitWip t "u.txt"
  t.agent "o"; t.q_ "update workspace set agent='o' where path=?" [.text t.wt]
  oldWt t t.wt
  sweep; ok (← exists_ t.wt) "unlanded, its owner live"
  t.q_ "update workspace set agent='old' where path=?" [.text t.wt]
  discard <| t.git t.repo ["merge", "-q", "w2"]
  touch t.wt
  sweep; ok (← exists_ t.wt) "touched just now"
  oldWt t t.wt
  sweep
  ok (!(← exists_ t.wt)); eq (← branches t) ""
  eq ((← t.q1 "select count(*) n from event where kind='sweep'").f "n") 1
  has ((← t.q1 "select body from msg where kind='notice'").f "body") "swept 1"

-- #2523: an ended owner's clean, idle, unlanded worktree is removed; its branch keeps the commits
def test_sweep_unlanded_of_an_ended_owner (t : T) : IO Unit := do
  t.made t.wt  -- its owner "old" has no agent row: ended
  let pr ← fakeProc t
  commitWip t "u.txt"
  let h := strip (← t.git t.wt ["rev-parse", "HEAD"])
  t.agent "r"
  t.q_ "insert into workspace(path, branch, base, agent, ro) values(?, 'w2', 'main', 'r', 1)" [.text t.wt]
  oldWt t t.wt
  let sweep : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] (swp pr)
  sweep; ok (← exists_ t.wt) "a live agent reads it (a read-only row): its owner has not ended"
  t.q_ "delete from workspace where agent='r'"
  sweep
  ok (!(← exists_ t.wt)) "an ended owner's unlanded worktree is removed"
  eq (strip (← t.git t.repo ["rev-parse", "w2"])) h "its branch is kept, at its HEAD"
  has ((← t.q1 "select body from msg where kind='notice'").f "body") "removed 1 unlanded worktree(s), branches kept: w2"
  has ((((← t.q1 "select data from event where kind='sweep'").f "data").s?).getD "") "unlanded"

-- #2523 (board #211): a detached HEAD no ref reaches is archived under refs/archive/sweep/ before its worktree goes;
-- a failed archive keeps the worktree
def test_sweep_detached (t : T) : IO Unit := do
  t.made t.wt
  let pr ← fakeProc t
  let sweep : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] (swp pr)
  discard <| t.git t.wt ["checkout", "-q", "--detach"]
  commitWip t "u.txt"
  let h := strip (← t.git t.wt ["rev-parse", "HEAD"])
  let ref := Watchd.archiveRef (← IO.FS.realPath t.wt).toString h
  discard <| t.git t.repo ["update-ref", "refs/archive/sweep", "main"]  -- a ref where the archive's folder goes
  oldWt t t.wt
  sweep; ok (← exists_ t.wt) "the archive ref can't be written: kept"
  discard <| t.git t.repo ["update-ref", "-d", "refs/archive/sweep"]
  oldWt t t.wt
  sweep; ok (!(← exists_ t.wt)) "archived, then removed"
  eq (strip (← t.git t.repo ["rev-parse", ref])) h "the archive ref holds its HEAD"
  ok ((← branches t) != "") "no branch of its to delete: w2 stays"
  has ((← t.q1 "select body from msg where kind='notice'").f "body") ref

def test_worktrees_prune (t : T) : IO Unit := do
  let pr ← fakeProc t
  let prune (extra : List String) : IO R := t.sw "a" (["worktrees", "prune", "--dir", t.d] ++ extra) (swp pr)
  squash t
  commitWip t "after.txt"  -- a commit made after the squash-merge
  oldWt t t.wt
  has (← prune []).stdout "keep (work not in the base)"
  has (← prune ["--apply"]).stdout "keep (work not in the base)"
  ok (← exists_ t.wt) "unpushed work after the squash is kept"
  discard <| t.git t.wt ["reset", "-q", "--hard", "HEAD~1"]
  oldWt t t.wt
  has (← prune []).stdout "would remove"
  ok (← exists_ t.wt) "a dry run removes nothing"
  has (← prune ["--apply"]).stdout "removed"
  ok (!(← exists_ t.wt)); eq (← branches t) ""

#guard Watchd.claudeLock "claude agent agent-a1 (pid 1557497 start 108740017)\n" == some (1557497, "108740017")
#guard Watchd.claudeLock "claude agent x (pid 007 start 1)" == none
#guard Watchd.claudeLock "tool: reused cache" == none
#guard Watchd.claudeLock "claude agent (pid 5 start 1)" == none
#guard Watchd.statStart "12 (a ) b) S 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 4242 0 0" == some "4242"

/-- Locks `t.wt` with `reason` (git worktree lock), its mtimes left old. -/
def lockWt (t : T) (reason : String) : IO Unit := do
  discard <| t.exec ["git", "-C", t.repo, "worktree", "unlock", t.wt]  -- fails when not locked
  discard <| t.git t.repo ["worktree", "lock", "--reason", reason, t.wt]
  oldWt t t.wt

/-- This process's Claude Code lock text, with `start` (default: its real one). -/
def claudeLockOf (start : Option String := none) : IO String := do
  let pid := (← IO.Process.getPID).toNat
  let st := start.getD (((Watchd.statStart (← IO.FS.readFile s!"/proc/{pid}/stat")).getD ""))
  return s!"claude agent agent-a1 (pid {pid} start {st})"

-- #2519: a git-locked worktree is kept; a Claude Code lock whose holder ended is unlocked and the worktree swept
def test_worktrees_prune_locked (t : T) : IO Unit := do
  let pr ← fakeProc t
  let prune (extra : List String) : IO R := t.sw "a" (["worktrees", "prune", "--dir", t.d] ++ extra) (swp pr)
  squash t
  lockWt t "tool: reused cache"
  has (← prune []).stdout "keep (locked: tool: reused cache)"
  has (← prune ["--apply"]).stdout "keep (locked: tool: reused cache)"
  ok (← exists_ t.wt) "a locked worktree is kept"
  lockWt t (← claudeLockOf)
  has (← prune ["--apply"]).stdout "keep (locked: claude agent agent-a1"
  ok (← exists_ t.wt) "a Claude Code lock of a live holder is kept"
  lockWt t (← claudeLockOf (some "1"))
  has (← prune []).stdout "would remove"
  ok (← exists_ t.wt) "a dry run unlocks and removes nothing"
  has (← prune ["--apply"]).stdout "removed"
  ok (!(← exists_ t.wt)) "a reused pid's lock is stale: unlocked and removed"

def test_sweep_locked (t : T) : IO Unit := do
  t.made t.wt
  let pr ← fakeProc t
  let sweep : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] (swp pr)
  lockWt t "tool: reused cache"
  hasnt (← t.sw "a" ["watchd", "--dry-run"] (swp pr)).stdout t.wt
  sweep; ok (← exists_ t.wt) "a locked worktree is kept"
  lockWt t (← claudeLockOf)
  sweep; ok (← exists_ t.wt) "a Claude Code lock of a live holder is kept"
  lockWt t "claude agent agent-a1 (pid 999999999 start 1)"
  sweep; ok (!(← exists_ t.wt)) "a dead holder's lock is stale: unlocked and swept"

-- #2522: a Claude Code subagent's worktree (<main>/.claude/worktrees/agent-<id>) is swept with no workspace row; only
-- its own worktree-agent-<id> branch is deleted; a renamed branch, a live Claude lock and a hand-made worktree are kept
def test_sweep_subagent_worktrees (t : T) : IO Unit := do
  let pr ← fakeProc t
  let sweep : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] (swp pr)
  let ag (id br : String) : IO String := do
    let p := t.repo ++ "/.claude/worktrees/agent-" ++ id
    discard <| t.git t.repo ["worktree", "add", "-q", "-b", br, p]
    oldWt t p
    return p
  let a1 ← ag "a1" "worktree-agent-a1"
  let a2 ← ag "a2" "m1-split"
  let a3 ← ag "a3" "worktree-agent-a3"
  discard <| t.git t.repo ["worktree", "lock", "--reason", ← claudeLockOf, a3]
  let hand := t.d ++ "/hand"
  discard <| t.git t.repo ["worktree", "add", "-q", "-b", "hand", hand]
  oldWt t hand; oldWt t t.wt
  let dry := (← t.sw "a" ["watchd", "--dry-run"] (swp pr)).stdout
  has dry a1; has dry a2; hasnt dry a3; hasnt dry hand; hasnt dry t.wt
  sweep
  ok (!(← exists_ a1)) "a landed subagent worktree is swept"
  eq (← t.git t.repo ["branch", "--list", "worktree-agent-a1"]) "" "its worktree-agent-<id> branch is deleted"
  ok (!(← exists_ a2)) "a renamed branch's worktree is swept"
  ok ((← t.git t.repo ["branch", "--list", "m1-split"]) != "") "a renamed branch is kept"
  ok (← exists_ a3) "a live Claude lock keeps it"
  ok (← exists_ hand) "a hand-made worktree is untouched"
  ok (← exists_ t.wt) "a worktree no row made is untouched"

-- the "not landed" verdict is cached per HEAD and bases: a worktree kept tick after tick is asked about once
def test_sweep_caches_not_landed (t : T) : IO Unit := do
  t.made t.wt  -- an ended owner's: removed unless its detached HEAD's archive fails, as it does here
  discard <| t.git t.wt ["checkout", "-q", "--detach"]
  commitWip t "u.txt"
  discard <| t.git t.repo ["update-ref", "refs/archive/sweep", "main"]
  oldWt t t.wt
  t.fakes; t.setGh "pr" (some "[]")
  let asked : IO Nat := return (← t.calls "gh").filter (·.startsWith "pr list") |>.length
  let ticks : IO Nat := return (← t.calls "hc").filter (·.startsWith "ls") |>.length
  let tick (n : Nat) : IO Unit := do  -- n more ticks of the running watchd
    let goal := (← ticks) + n
    for _ in [0:200] do
      if (← ticks) ≥ goal then return
      IO.sleep 100
    fail "watchd did not tick"
  -- the verdict cache lives in the daemon: run it, not --once
  let fb := (← t.fakebin).getD ""
  discard <| t.exec ["sh", "-c", "\"$0\" watchd --comms comms --max-agents 0 --interval 1 >/dev/null 2>&1 </dev/null & echo $!",
    ← swarmBin] { cwd := t.repo, env := [("SWARM_DB", some t.db), ("SWARM_NAME", some "a"), ("SWARM_PROC", some (← fakeProc t)),
      ("PATH", some (fb ++ ":" ++ (← basePath))), ("HC_TERMINAL_ID", none)], stdoutFile := some (t.d ++ "/watchd.pid") }
  let pid := strip ((← slurp (t.d ++ "/watchd.pid")).getD "")
  t.defer (discard <| t.exec ["sh", "-c", "kill $0 2>/dev/null", pid])
  tick 1; tick 1; eq (← asked) 1  -- unchanged: asked once over two ticks
  discard <| t.git t.repo ["commit", "-q", "--allow-empty", "-m", "x"]
  let noOrigin := if (← t.exec ["git", "-C", t.repo, "remote", "get-url", "origin"]).code != 0 then 1 else 0
  tick 2; eq (← asked) (1 + noOrigin)  -- B moved only when it is local main
  let n ← asked  -- before the commit: a tick in flight may ask about the new HEAD before oldWt returns
  discard <| t.git t.wt ["commit", "-q", "--allow-empty", "-m", "y"]
  oldWt t t.wt
  tick 2; eq (← asked) (n + 1)  -- HEAD moved

-- ---- landed agents ----
def test_landed_agent_ended_and_cleaned (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  t.made t.wt "e"
  touch t.wt
  commsTick t
  ok (← ended t "e")
  ok ((← exists_ t.wt) && (← branches t) != "") "ending an agent removes no worktree or branch"
  oldWt t t.wt
  commsTick t  -- workspace GC: nobody attached now
  ok (!(← exists_ t.wt))
  eq (← branches t) ""
  eq ((← t.q1 "select data from event where kind='end'").f "data") "landed"

-- the communicator holds and lands nothing, so it reads as landed: the lifecycle never ends it, stay or not
-- (`swarm new --comms` sets no stay; only `watchd --comms` did)
def test_comms_with_landed_worktree_not_ended (t : T) : IO Unit := do
  t.q_ "update swarm set comms='comms'"
  idle t "comms" [("cwd", .text t.repo)]
  idle t "e" [("cwd", .text t.repo)]
  t.tick
  ok (← ended t "e") "a peer like it is ended"
  ok (!(← ended t "comms"))

-- workspace GC removes the worktree of a base but never the base branch
def test_sweep_keeps_a_checked_out_base (t : T) : IO Unit := do
  t.made t.wt
  discard <| t.git t.wt ["checkout", "-q", "-B", "formal"]
  t.sw_ "a" ["task", "add", "t", "--base", "formal"]
  oldWt t t.wt
  commsTick t
  ok (!(← exists_ t.wt))
  eq ((← t.git t.repo ["branch", "--list", "formal"]) != "") true

-- `swarm end`: the communicator only; checks unless --force; the worktree stays
def test_swarm_end (t : T) : IO Unit := do
  t.fakes
  t.agent "comms" [("status", "idle")]
  t.q_ "update swarm set comms='comms' where name='t'"
  idle t "e" [("wt", t.wt)]
  t.sw_ "a" ["task", "add", "x"]; t.sw_ "e" ["task", "claim", "1"]
  eq (← t.sw "e" ["end", "e"] { ok := false }).code 1  -- not the communicator
  let r ← t.sw "comms" ["end", "e"] { ok := false }
  has r.stderr "owns a claimed task"
  ok (!(← ended t "e"))
  t.sw_ "comms" ["end", "e", "--force"]
  ok (← ended t "e")
  eq ((← t.q1 "select data from event where kind='end'").f "data") "forced by comms"
  ok (← exists_ t.wt)

-- another swarm's communicator that joined this board (a waiter it once ran here) is not ended (#117): its
-- terminal's cwd is outside this repo and its worktrees. A name ending in comms is nothing special (sw-roles §5).
def test_foreign_comms_not_ended (t : T) : IO Unit := do
  t.fakes
  t.setHc [json% {"address": "t1", "status": "idle", "cwd": $(t.d)}, json% {"address": "t2", "status": "idle", "cwd": $(t.wt)},
    json% {"address": "t3", "status": "idle"}]
  t.sw_ "x-comms" ["join"] { env := [("SWARM", some "t")] }  -- an agent of t, not swarm x's communicator
  idle t "x-comms" [("wt", .text (t.wt ++ "-gone")), ("hc", "t2")]
  idle t "e" [("wt", .text (t.wt ++ "-gone")), ("hc", "t3")]  -- hc reports no cwd: judged as before
  -- another swarm's communicator: two live swarms, so other-comms joins its own (sw-global §2)
  t.sw_ "zz" ["new", "other"]
  idle t "other-comms" [("wt", .text (t.wt ++ "-gone")), ("hc", "t1")]
  eq ((← t.q1 "select swarm from agent where name='other-comms'").f "swarm") "other"
  t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] { env := [("SWARM", some "t")] }
  ok (!(← ended t "other-comms")) "another swarm's agent is not this watchd's"
  ok (← ended t "x-comms") "a *comms name still spared"
  ok (← ended t "e")

-- the communicator is a stayer: watchd's start gives it a stay, logged once, kept if it already has one
def test_watchd_makes_comms_a_stayer (t : T) : IO Unit := do
  idle t "comms"
  commsTick t; commsTick t
  eq ((← t.q1 "select stay from agent where name='comms'").f "stay") "the user's channel"
  eq (← t.q "select 1 x from event where kind='stay' and agent='comms'").size 1
  ok (!(← ended t "comms"))
  t.sw_ "comms" ["stay", "the user and the PR queue"]
  commsTick t
  eq ((← t.q1 "select stay from agent where name='comms'").f "stay") "the user and the PR queue"

def test_squash_merged_agent_ended (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  squash t
  commsTick t
  ok (← ended t "e")

def test_dirty_or_unlanded_not_ended (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  t.write "b" "new.txt" "wip"
  commsTick t
  ok (!(← ended t "e")) "dirty"
  discard <| t.git t.wt ["add", "."]
  discard <| t.git t.wt ["commit", "-qm", "wip"]
  commsTick t
  ok (!(← ended t "e")) "clean but not on main"
  ok (← exists_ t.wt)

-- An idle agent kept only by an unclean worktree is told what holds it, once; idle again and still unclean, or with
-- no live waiter to wake, the communicator is told once instead.
def nudgeMsgs (t : T) : IO (Array Json) := t.q "select body from msg where dest='e' and urgent=1"
def told (t : T) : IO (Array Json) := t.q "select body from msg where dest='comms'"

/-- A pid that is not running (a finished `sh`'s). -/
def deadPid : IO Int := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", "echo $$"] }
  return (strip r.stdout).toNat!

def test_unclean_agent_nudged_once_then_ended_when_clean (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt), ("last_active", .int ((← now) - 600))]
  t.write "b" "scratch.txt" "x"
  commsTick t; eq (← nudgeMsgs t).size 0  -- idle under the threshold
  t.q_ "update agent set last_active=? where name='e'" [.int (← old)]
  commsTick t; commsTick t
  eq (← nudgeMsgs t).size 1
  has ((← nudgeMsgs t)[0]!.f "body") "?? scratch.txt"
  eq (← told t).size 0
  IO.FS.removeFile (t.wt ++ "/scratch.txt")
  commsTick t
  ok (← ended t "e") "cleaned up and not ended"

def test_nudged_and_still_unclean_tells_comms_once (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  commitWip t "new.txt"
  commsTick t; eq (← nudgeMsgs t).size 1
  has ((← nudgeMsgs t)[0]!.f "body") "wip"
  t.q_ "update event set ts=ts-5000"  -- e woke after the nudge and is idle again, still holding the commit
  commsTick t; commsTick t
  eq (← nudgeMsgs t).size 1
  eq (← told t).size 1
  has ((← told t)[0]!.f "body") "wip"
  ok (!(← ended t "e"))

def test_unclean_agent_without_waiter_tells_comms (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt), ("waiter", .int (← deadPid))]
  t.write "b" "scratch.txt" "x"
  commsTick t; commsTick t
  eq (← nudgeMsgs t).size 0
  eq (← told t).size 1
  has ((← told t)[0]!.f "body") "?? scratch.txt"

-- wt_map picks one worktree; e's landed t.wt must not hide unlanded work in another worktree e owns
def test_agent_with_a_second_unlanded_worktree_not_ended (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  let byPath := t.d ++ "/repo-e-ev"  -- owned by its directory name
  discard <| t.git t.repo ["worktree", "add", "-q", "-b", "zz", byPath]
  put (byPath ++ "/new.txt") "wip"
  commsTick t
  ok (!(← ended t "e")) "dirty worktree named -e-"
  discard <| t.git t.repo ["worktree", "remove", "--force", byPath]
  let byBranch := t.d ++ "/other"  -- owned by its branch e/…
  discard <| t.git t.repo ["worktree", "add", "-q", "-b", "e/topic", byBranch]
  put (byBranch ++ "/new.txt") "wip"
  discard <| t.git byBranch ["add", "."]
  discard <| t.git byBranch ["commit", "-qm", "wip"]
  commsTick t
  ok (!(← ended t "e")) "unpushed commit on e/topic"
  discard <| t.git byBranch ["reset", "-q", "--hard", "main"]
  commsTick t
  ok (← ended t "e") "every worktree landed"

-- board #15: a spawned agent's worktrees are its record, and also any it added itself
def test_recorded_agent_with_a_worktree_it_added_not_ended (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  t.q_ "insert into workspace(path, branch, base, agent) values(?, 'w2', 'main', 'e')" [.text t.wt]
  let added := t.d ++ "/repo-e-2"
  discard <| t.git t.repo ["worktree", "add", "-q", "-b", "e/2", added]
  put (added ++ "/new.txt") "wip"
  commsTick t
  ok (!(← ended t "e")) "its own worktree holds an uncommitted file"
  IO.FS.removeFile (added ++ "/new.txt")
  commsTick t
  ok (← ended t "e") "every worktree landed"

-- board #78: a recorded worktree is landed on the base swarm made it from, though e owns no task on that base now
def test_recorded_worktree_on_its_base_ended (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  commitWip t "new.txt"
  discard <| t.git t.wt ["branch", "formal"]
  t.q_ "insert into workspace(path, branch, base, agent) values(?, 'w2', 'main', 'e')" [.text t.wt]
  commsTick t
  ok (!(← ended t "e")) "its commit is on no base it was made from"
  t.q_ "update workspace set base='formal'"
  commsTick t
  ok (← ended t "e") "its HEAD is on formal"

/-- A repo of its own, with no remote and one commit on main, under the test's directory. -/
def extRepo (t : T) (name : String) : IO String := do
  let p := t.d ++ "/" ++ name
  mkdirp p
  discard <| t.git p ["init", "-q", "-b", "main"]
  put (p ++ "/x.txt") "x"
  discard <| t.git p ["add", "."]
  discard <| t.git p ["commit", "-qm", "x"]
  return p

-- an agent's worktree in another repo is judged in that repo: with no upstream its branch is its base, else its upstream
def test_foreign_repo_landed_on_its_branch_or_upstream (t : T) : IO Unit := do
  let ext ← extRepo t "ext"
  idle t "e" [("wt", .text ext)]
  put (ext ++ "/y.txt") "wip"
  commsTick t
  ok (!(← ended t "e")) "an uncommitted file in the other repo"
  discard <| t.git ext ["add", "."]
  discard <| t.git ext ["commit", "-qm", "y"]
  commsTick t
  ok (← ended t "e") "committed in a repo with no upstream"
  ok (← exists_ (ext ++ "/y.txt")) "the other repo is left alone"
  let cl := t.d ++ "/ext-clone"
  discard <| t.git t.d ["clone", "-q", ext, cl]
  put (cl ++ "/z.txt") "z"
  discard <| t.git cl ["add", "."]
  discard <| t.git cl ["commit", "-qm", "z"]
  idle t "f" [("wt", .text cl)]
  commsTick t
  ok (!(← ended t "f")) "a commit not on its upstream"
  discard <| t.git ext ["pull", "-q", "--ff-only", cl, "main"]
  discard <| t.git cl ["fetch", "-q"]
  commsTick t
  ok (← ended t "f") "its commit is on its upstream"

/-- `swarm state --json --agent n`'s fate of `n`. -/
def fateOf (t : T) (n : String) : IO Json := do
  let j := (Json.parse (← t.sw "a" ["state", "--json", "--agent", n]).stdout).toOption.getD .null
  let a := match j.f "agents" with
    | .arr a => (a.find? fun (x : Json) => (x.f "name").s? == some n).getD .null
    | _ => .null
  return a.f "fate"

-- board #211: a terminal in a detached worktree of this repo is this repo's (a lander switched it to the base): at
-- the base its agent is endable and ended; a commit of its own not on the base keeps it, as on a branch
def test_detached_worktree_is_ours (t : T) : IO Unit := do
  t.fakes
  t.setHc [json% {"address": "t1", "status": "idle", "cwd": $(t.wt)}]
  discard <| t.git t.wt ["checkout", "-q", "--detach"]
  idle t "e" [("wt", t.wt), ("hc", "t1")]
  commitWip t "new.txt"
  eq ((← fateOf t "e").f "verdict") "unclean"
  eq (← t.sw "a" ["endable", "e"] { ok := false }).code 1
  commsTick t
  ok (!(← ended t "e")) "a commit on its detached HEAD, not on main"
  discard <| t.git t.wt ["reset", "-q", "--hard", "main"]
  eq ((← fateOf t "e").f "verdict") "end"
  eq (← t.sw "a" ["endable", "e"] { ok := false }).code 0
  commsTick t
  ok (← ended t "e") "detached at the base: ended"
  ok (← exists_ t.wt) "ending removes no worktree"

-- board #211: with no `wt` on its row, a detached worktree it owns by record, or by its directory's name, still holds
-- its work
def test_detached_owned_worktree_unlanded_kept (t : T) : IO Unit := do
  t.fakes
  let byName := t.d ++ "/repo-f-2"
  discard <| t.git t.repo ["worktree", "add", "-q", "--detach", byName]
  t.setHc [json% {"address": "t1", "status": "idle", "cwd": $(t.wt)}, json% {"address": "t2", "status": "idle", "cwd": $(byName)}]
  discard <| t.git t.wt ["checkout", "-q", "--detach"]
  idle t "e" [("hc", "t1")]
  t.q_ "insert into workspace(path, branch, base, agent) values(?, 'w2', 'main', 'e')" [.text t.wt]
  commitWip t "new.txt"
  idle t "f" [("hc", "t2")]
  put (byName ++ "/new.txt") "wip"
  commsTick t
  ok (!(← ended t "e")) "its recorded detached worktree holds a commit not on main"
  ok (!(← ended t "f")) "its detached worktree named -f- holds an uncommitted file"
  discard <| t.git t.wt ["reset", "-q", "--hard", "main"]
  IO.FS.removeFile (byName ++ "/new.txt")
  commsTick t
  ok (← ended t "e") "its recorded worktree at the base"
  ok (← ended t "f") "its named worktree at the base"

-- a terminal in another repo is the swarm's all the same (sw-global §1): no longer kept for it
def test_other_repo_terminal_not_foreign (t : T) : IO Unit := do
  t.fakes
  let ext ← extRepo t "ext"
  t.setHc [json% {"address": "t1", "status": "idle", "cwd": $(ext)}]
  idle t "e" [("wt", t.wt), ("hc", "t1")]
  hasnt ((← fateOf t "e").f "says") "in another repo"

-- a base that is no ref in the worktree's repo is a reason endable and the Stop hook give, not an empty list
def test_unresolvable_base_named (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  t.q_ "insert into task(title,state,owner,base) values('x','completed','e','nope')"
  let r ← t.sw "a" ["endable", "e", "--why"] { ok := false }
  eq r.code 1
  has r.stdout "base nope does not resolve"

def test_missing_worktree (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  rmtree t.wt  -- branch w2 still registered; its commits are on main
  commsTick t
  ok (← ended t "e")
  idle t "f" [("wt", .text (t.wt ++ "-gone"))]  -- no worktree, no branch
  commsTick t
  ok (← ended t "f")

def test_missing_worktree_unlanded_branch_not_ended (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  commitWip t "new.txt"
  rmtree t.wt
  commsTick t
  ok (!(← ended t "e"))

def test_missing_worktree_squash_merged_branch_ended (t : T) : IO Unit := do
  t.fakes
  idle t "e" [("wt", t.wt)]
  squash t
  rmtree t.wt
  commsTick t
  ok (← ended t "e")

-- A merged PR counts only when it merged this commit: a branch reused after its PR merged holds new work.
def test_merged_pr_of_reused_branch_not_ended (t : T) : IO Unit := do
  t.fakes
  idle t "e" [("wt", t.wt)]
  commitWip t "new.txt"
  t.setGhJ "pr" (json% [{"number": 1, "headRefOid": "0000000000000000000000000000000000000000"}])
  commsTick t
  ok (!(← ended t "e")) "the merged PR was an earlier commit"
  ok (← exists_ t.wt)
  let head := strip (← t.git t.wt ["rev-parse", "HEAD"])
  t.setGhJ "pr" (json% [{"number": 2, "headRefOid": $(head)}])
  commsTick t
  ok (← ended t "e") "the merged PR is this commit"

def test_end_agent_keeps_worktree_a_live_peer_uses (t : T) : IO Unit := do
  t.fakes
  idle t "e" [("wt", t.wt)]
  t.agent "p" [("wt", t.wt)]
  commsTick t
  ok (← ended t "e")
  ok (← exists_ t.wt)

-- an owner with no terminal (hc can't show it live: board #193) loses its lapsed claim when idle
def test_idle_owner_past_lease_loses_claim (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt), ("stay", "reviews")]  -- else, its claim gone and nothing offered, it is ended
  t.sw_ "e" ["task", "add", "t"]; t.sw_ "e" ["task", "claim", "1"]
  t.q_ "update task set lease_until=1"
  commsTick t
  ok (!(← ended t "e"))
  eq ((← t.q1 "select state from task").f "state") "ready"
  has (← t.sw "e" ["read"]).stdout "its lease ended and watchd did not see you live"

def test_idle_owner_with_background_job_keeps_claim (t : T) : IO Unit := do
  let pr ← fakeProc t
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] (swp pr)
  idle t "e" [("wt", t.wt), ("claude_pid", 400)]
  t.sw_ "e" ["task", "add", "t"]; t.sw_ "e" ["task", "claim", "1"]
  t.q_ "update task set lease_until=1"
  addProc pr 401 400 "luajit" ["luajit", "main.lua", "wait"]  -- the hook waiter: not a job
  addProc pr 402 400 "zsh" ["zsh", "-c", "source /h/.claude/shell-snapshots/snapshot-zsh-1.sh && eval 'make'"]
  tick
  eq ((← t.q1 "select state from task").f "state") "in_progress"
  rmtree (pr ++ "/402")  -- the job ended
  tick
  eq ((← t.q1 "select state from task").f "state") "ready"

-- board #15: an idle agent with no claim whose background job runs is kept; ending it would kill the job
def test_idle_agent_with_background_job_not_ended (t : T) : IO Unit := do
  let pr ← fakeProc t
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] (swp pr)
  idle t "e" [("wt", t.wt), ("claude_pid", 400)]
  addProc pr 402 400 "zsh" ["zsh", "-c", "source /h/.claude/shell-snapshots/snapshot-zsh-1.sh && eval 'make'"]
  tick
  ok (!(← ended t "e")) "its job runs"
  t.agent "comms" [("status", "idle")]
  t.q_ "update swarm set comms='comms' where name='t'"
  has (← t.sw "comms" ["end", "e"] { ok := false, env := [("SWARM_PROC", some pr)] }).stderr "background job running"
  rmtree (pr ++ "/402")  -- the job ended
  tick
  ok (← ended t "e")

-- board #73: a finished agent held only by a sleep loop is nudged once, then ended after JOB_GRACE
def LOOP : List String :=
  ["zsh", "-c", "source /h/.claude/shell-snapshots/snapshot-zsh-1.sh && eval 'while true; do sleep 5; done'"]
def jobTick (t : T) (pr : String) : IO Unit :=
  t.sw_ "a" ["watchd", "--once", "--comms", "comms", "--max-agents", "0"] (swp pr)
def jobNudges (t : T) : IO Json :=
  return (← t.q1 "select count(*) n from event where kind='job-nudge' and agent='e'").f "n"

def test_sleep_loop_job_nudged_once_then_ended (t : T) : IO Unit := do
  let pr ← fakeProc t
  idle t "e" [("wt", t.wt), ("claude_pid", 400)]
  addProc pr 402 400 "zsh" LOOP
  addProc pr 403 402 "sleep" ["sleep", "5"]
  jobTick t pr; jobTick t pr
  eq (← jobNudges t) 1
  ok (!(← ended t "e")) "grace not over"
  t.q_ "update event set ts=ts-1200 where kind='job-nudge'"
  jobTick t pr
  ok (← ended t "e")
  has (← t.sw "comms" ["read"]).stdout "while true; do sleep 5"

-- board #125: a finished agent's job whose tree uses no CPU for JOB_HUNG (not a sleep loop: `head` is in it) is nudged
-- with its pid, then ended after JOB_GRACE
def HEAD : List String :=
  ["zsh", "-c", "source /h/.claude/shell-snapshots/snapshot-zsh-1.sh && eval 'lake env lean X.lean | head -30'"]
def jobCpus (t : T) : IO Json :=
  return (← t.q1 "select count(*) n from event where kind='job-cpu' and agent='e'").f "n"

def test_hung_job_nudged_with_its_pid_then_ended (t : T) : IO Unit := do
  let pr ← fakeProc t
  idle t "e" [("wt", t.wt), ("claude_pid", 400)]
  addProc pr 402 400 "zsh" HEAD
  addProc pr 403 402 "head" ["head", "-30"]
  jobTick t pr; jobTick t pr
  eq (← jobCpus t) 1
  eq (← jobNudges t) 0  -- not idle JOB_HUNG yet
  t.q_ "update event set ts=ts-1300 where kind='job-cpu'"
  jobTick t pr
  eq (← jobNudges t) 1
  has (← t.sw "e" ["read"]).stdout "background job (pid 402) has used no CPU for 20 min"
  t.q_ "update event set ts=ts-1200 where kind='job-nudge'"
  jobTick t pr
  ok (← ended t "e")
  has (← t.sw "comms" ["read"]).stdout "no CPU"

def test_job_using_cpu_or_waiting_on_ci_kept (t : T) : IO Unit := do
  let pr ← fakeProc t
  idle t "e" [("wt", t.wt), ("claude_pid", 400)]
  addProc pr 402 400 "zsh" HEAD
  addProc pr 403 402 "head" ["head", "-30"]
  jobTick t pr
  t.q_ "update event set ts=ts-1300 where kind='job-cpu'"
  addProc pr 403 402 "head" ["head", "-30"] (cpu := "0:05")  -- it ran since the checkpoint
  jobTick t pr
  eq (← jobNudges t) 0
  eq (← jobCpus t) 2  -- a new checkpoint
  t.q_ "delete from event where kind='job-cpu'"
  rmtree (pr ++ "/403")
  addProc pr 403 402 "gh" ["gh", "run", "watch", "7"]  -- a known waiter: never hung
  jobTick t pr
  eq (← jobCpus t) 0
  t.q_ "update event set ts=ts-99999"
  jobTick t pr
  eq (← jobNudges t) 0
  ok (!(← ended t "e")) "a CI wait is a real job"

-- board #93: the report's exact Monitor command line, under a snapshot preamble
def MON : List String := ["/run/current-system/sw/bin/zsh", "-c", "source /home/jgetzel/.claude/shell-snapshots/snapshot-zsh-1778-abc.sh 2>/dev/null || true && setopt aliases 2>/dev/null || true && eval 'while pgrep -f \"tests/smoke.sh\" >/dev/null; do sleep 10; done; tail -2 out' < /dev/null && pwd -P >| /tmp/claude-cwd"]
def stopHook (t : T) (env : String) (bg : Option Json) (again : Bool := false) : IO (Option String) := do
  let mut p := Json.mkObj [("cwd", toJson (← t.cwdOf "e"))]
  if let some b := bg then p := p.setObjVal! "background_tasks" b
  if again then p := p.setObjVal! "stop_hook_active" true
  let r ← t.sw "e" ["hook", "stop"] { stdin := p.compress, env := [("SWARM_PROC", some env)] }
  if strip r.stdout == "" then return none
  return ((Json.parse r.stdout).toOption.getD .null |>.f "reason").s?

def test_idle_pgrep_loop_blocks_stop_and_names_the_job (t : T) : IO Unit := do
  let pr ← fakeProc t
  idle t "e" [("claude_pid", 400)]
  addProc pr 402 400 "zsh" MON
  addProc pr 403 402 "sleep" ["sleep", "10"]
  let r ← stopHook t pr (some (json% [{"status": "running", "command": "while pgrep -f tests/smoke.sh"}]))
  has r "background job (pid 402"
  has r "while pgrep -f"
  hasnt r "snapshot"
  has r "is idle"; has r "watches a name, not a pid"
  has (← stopHook t pr none true) "is idle"
  eq (← stopHook t pr none true) Json.null  -- the 2-block cap still lets go

def test_real_job_named_and_allows_stop (t : T) : IO Unit := do
  let pr ← fakeProc t
  idle t "e" [("claude_pid", 400)]
  addProc pr 402 400 "zsh" MON
  addProc pr 403 402 "fuzz" ["fuzz", "--run"]
  eq (← stopHook t pr none) Json.null
  let w := (← t.sw "e" ["endable", "--why"] { ok := false, env := [("SWARM_PROC", some pr)] }).stdout
  has w "a child of your own session (pid 402): stop it (TaskStop/KillShell) or wait for it"
  hasnt w "snapshot"

def test_job_cmd_without_eval_is_last_200_chars (_ : T) : IO Unit := do
  let xs (n : Nat) := String.ofList (List.replicate n 'x')
  eq (SwarmLean.Machine.jobCmd (xs 300 ++ "END")) (xs 197 ++ "END")
  eq (SwarmLean.Machine.jobCmd "zsh -c eval 'a '\\''b'\\'''") "a 'b'"

def test_real_run_job_not_nudged (t : T) : IO Unit := do
  let pr ← fakeProc t
  idle t "e" [("wt", t.wt), ("claude_pid", 400)]
  addProc pr 402 400 "zsh" LOOP
  addProc pr 403 402 "fuzz" ["fuzz", "--run"]
  jobTick t pr
  eq (← jobNudges t) 0
  ok (!(← ended t "e"))

def test_claim_holder_with_sleep_loop_spared (t : T) : IO Unit := do
  let pr ← fakeProc t
  idle t "e" [("wt", t.wt), ("claude_pid", 400)]
  t.sw_ "e" ["task", "add", "t"]; t.sw_ "e" ["task", "claim", "1"]
  addProc pr 402 400 "zsh" LOOP
  jobTick t pr
  eq (← jobNudges t) 0
  ok (!(← ended t "e"))

def test_high_context_agent_retakes_only_its_reaped_task (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt), ("stay", "reviews")]
  t.sw_ "e" ["task", "add", "t"]; t.sw_ "e" ["task", "add", "u"]; t.sw_ "e" ["task", "claim", "1"]
  t.q_ "update task set lease_until=1 where id=1"
  commsTick t
  t.q_ "update agent set ctx_tokens=400000 where name='e'"
  has (← t.sw "e" ["task", "claim", "2"] { ok := false }).stderr "too high to take new work"
  has (← t.sw "e" ["task", "claim", "1"]).stdout "claimed #1"

def test_working_owner_past_lease_keeps_claim (t : T) : IO Unit := do
  t.fakes
  t.agent "e" [("status", "working")]; t.agent "comms"
  t.sw_ "e" ["task", "add", "t"]; t.sw_ "e" ["task", "claim", "1"]
  t.q_ "update task set lease_until=1"
  commsTick t
  eq ((← t.q1 "select state from task").f "state") "in_progress"
  eq ((← t.q1 "select count(*) n from msg where dest='e' and body like 'Your lease on #1 ended%'").f "n") 1  -- the holder first (board #193)
  commsTick t
  eq ((← t.q1 "select count(*) n from msg where dest='e' and body like 'Your lease on #1 ended%'").f "n") 1  -- once per lease period
  eq ((← t.q1 "select count(*) n from msg where dest='comms'").f "n") 0  -- comms only after its next idle

def test_prompt_blocked_owner_past_lease_keeps_claim (t : T) : IO Unit := do
  t.fakes
  t.agent "e" [("status", "blocked")]; t.agent "comms"
  t.sw_ "e" ["task", "add", "t"]; t.sw_ "e" ["task", "claim", "1"]
  t.q_ "update task set lease_until=1"
  commsTick t
  eq ((← t.q1 "select state from task").f "state") "in_progress"

def test_comms_never_digested_or_ended_reusable_digested (t : T) : IO Unit := do
  idle t "comms"; idle t "r"; finished t "r"
  t.sw_ "comms" ["task", "add", "t", "--label", "x"]
  commsTick t
  ok (!(← ended t "comms")); ok (!(← ended t "r"))
  has (← t.sw "r" ["read"]).stdout "Related tasks are startable: #2 t."
  hasnt (← t.sw "comms" ["read"]).stdout "Related tasks"

-- an offer names only tasks this swarm staffs: of its repos, none of no repo (sw-global §2, board #74)
def test_offer_only_the_swarms_repos (t : T) : IO Unit := do
  idle t "comms"; idle t "r"; finished t "r"
  t.sw_ "comms" ["task", "add", "research", "--label", "x", "--no-repo"]
  t.sw_ "comms" ["task", "add", "ours", "--label", "x"]
  commsTick t
  eq ((← t.q1 "select data from event where kind='digest' and agent='r'").f "data") "3"

def test_digest_edge_triggered (t : T) : IO Unit := do
  idle t "comms"; idle t "r"; finished t "r"
  t.sw_ "comms" ["task", "add", "t1", "--label", "x"]
  commsTick t; eq (← offers t "r") 1
  t.q_ "update event set ts=ts-100"; t.q_ "update agent set last_active=last_active-5000"
  commsTick t; eq (← offers t "r") 1  -- unchanged offer, 100 s later: silent
  t.sw_ "comms" ["task", "add", "t2", "--label", "x"]
  commsTick t; eq (← offers t "r") 2  -- a new id
  t.sw_ "comms" ["task", "claim", "3"]; t.sw_ "comms" ["task", "block", "3", "q"]
  t.sw_ "comms" ["task", "add", "t3", "--after", "3", "--label", "x"]  -- waits on a blocked task: not startable
  commsTick t; eq (← offers t "r") 2

-- Reuse is off by default: a small idle agent with a related task is ended, offered nothing (board #186).
def test_reuse_off_by_default (t : T) : IO Unit := do
  idle t "comms"; idle t "r" [("model", "sonnet")]
  t.q_ "insert into task(title,state,owner,evidence,labels,done_at) values('done','completed','r','sha','x',1)"
  t.sw_ "comms" ["task", "add", "t", "--label", "x"]
  commsTick t
  ok (← ended t "r"); eq (← offers t "r") 0

-- The offer: lineage (filed while holding the finished task, or waiting on it) and a shared label; startable, for
-- the agent's model, at most five, in staffing order; never a Backlog task (board #186).
def test_offer_lineage_labels_model (t : T) : IO Unit := do
  t.fakes
  idle t "comms"; idle t "r" [("model", "sonnet")]
  t.sw_ "comms" ["limits", "--reuse-below", "50000"]
  t.sw_ "r" ["task", "add", "mine"]; t.sw_ "r" ["task", "claim", "1"]
  t.sw_ "r" ["task", "add", "filed", "--label", "y"]                      -- #2: lineage
  t.sw_ "comms" ["task", "add", "waits", "--after", "1"]                 -- #3: waits on #1
  t.sw_ "comms" ["task", "add", "other"]                                 -- #4: unrelated
  t.sw_ "comms" ["task", "add", "opus", "--after", "1", "--model", "opus"]  -- #5: another model
  t.sw_ "comms" ["task", "label", "1", "z"]
  t.sw_ "comms" ["task", "add", "same", "--label", "z,w"]                -- #6: shares z
  for i in [7, 8, 9] do t.sw_ "comms" ["task", "add", s!"z{i}", "--label", "z"]  -- #7-#9
  t.sw_ "r" ["task", "done", "1", "--evidence", "sha"]
  t.q_ "update agent set status='idle', last_active=? where name='r'" [.int (← old)]
  let st ← state t
  let t2 := (tasksOf st).find? (·.f "id" == toJson 2)
  eq ((t2.map (·.f "parents")).getD .null) (json% [1])
  eq ((t2.map (·.f "labels")).getD .null) (json% ["y"])
  commsTick t
  ok (!(← ended t "r"))
  let m := (← t.q1 "select body from msg where dest='r' and body like '%Related tasks%'").f "body"
  let ids := ((← t.q1 "select data from event where kind='digest' and agent='r'").f "data")
  eq ids "2,3,6,7,8"  -- five, board order; not #4 (unrelated) or #5 (opus)
  has (m.s?.getD "") "#2 filed; #3 waits; #6 same"
  -- auto-spawn does not staff an offered task while the offer is out
  t.sw_ "comms" ["watchd", "--once", "--comms", "comms", "--max-agents", "3", "--min-free-mem", "0"]
  eq ((← t.q1 "select state from task where id=2").f "state") "ready"

def test_offer_skips_backlog (t : T) : IO Unit := do
  idle t "comms"; idle t "r"; finished t "r"
  t.sw_ "comms" ["task", "add", "a", "--label", "x"]; t.sw_ "comms" ["task", "add", "b", "--label", "x"]
  t.sw_ "comms" ["task", "backlog", "2", "--note", "later"]
  commsTick t
  eq ((← t.q1 "select data from event where kind='digest' and agent='r'").f "data") "3"

-- An offer unanswered for OFFER_TTL counts as declined: the agent is ended and the task staffed fresh.
def test_offer_times_out (t : T) : IO Unit := do
  t.fakes
  idle t "comms"; idle t "r"; finished t "r"
  t.sw_ "comms" ["task", "add", "t1", "--label", "x"]
  commsTick t
  ok (!(← ended t "r")); eq (← offers t "r") 1
  t.q_ "update event set ts=ts-400 where kind='digest'"
  commsTick t
  ok (← ended t "r") "an offer past its TTL still keeps r"
  t.sw_ "comms" ["watchd", "--once", "--comms", "comms", "--max-agents", "1", "--min-free-mem", "0"]
  eq ((← t.q1 "select state from task where id=2").f "state") "in_progress"

def test_task_labels (t : T) : IO Unit := do
  t.sw_ "a" ["task", "add", "t", "--label", "ui, herdr,ui"]
  eq ((← t.q1 "select labels from task where id=1").f "labels") "ui,herdr"
  has (← t.sw "a" ["task", "label", "1", "cli", "ui"]).stdout "#1 labels: cli, ui"
  has (← t.sw "a" ["task", "show", "1"]).stdout "labels: cli, ui"
  has (← t.sw "a" ["task", "label", "1"]).stdout "#1 labels: none"
  eq ((← t.q1 "select labels from task where id=1").f "labels") Json.null

-- A reusable agent that has read a digest naming every startable task and is idle again had its chance: it is
-- ended, not kept as a reason to spawn no one. Else a task that reopens after the agent was told of it waits for good
-- (swarm/model: l_after, L1).
def test_reusable_agent_told_and_idle_again_is_ended (t : T) : IO Unit := do
  t.fakes
  idle t "comms"; idle t "r"; finished t "r"
  t.sw_ "comms" ["task", "add", "t1", "--label", "x"]
  commsTick t
  has (← t.sw "r" ["read"]).stdout "#2 t1"  -- r wakes, reads it, and stops without taking #2: it declines
  t.q_ "update agent set status='idle', last_active=? where name='r'" [.int (← old)]
  commsTick t
  ok (← ended t "r") "r, offered #2 and idle again, still holds the slot"
  t.sw_ "comms" ["watchd", "--once", "--comms", "comms", "--max-agents", "1", "--min-free-mem", "0"]
  eq ((← t.q1 "select state from task where id=2").f "state") "in_progress"  -- the freed slot is filled for #2

-- An idle agent whose waiter exited (swarm wait timed out) never reads a digest: it is ended, not kept as a reason to
-- spawn no one (swarm/model: l_after_waiter, L1 and L3).
def test_reusable_agent_with_dead_waiter_is_ended (t : T) : IO Unit := do
  t.fakes
  let dead ← deadPid
  idle t "comms"; idle t "r" [("waiter", .int dead)]
  t.sw_ "comms" ["task", "add", "t1"]
  commsTick t
  ok (← ended t "r") "r can't wake, yet holds the slot"
  t.sw_ "comms" ["watchd", "--once", "--comms", "comms", "--max-agents", "1", "--min-free-mem", "0"]
  eq ((← t.q1 "select state from task where id=1").f "state") "in_progress"

def test_big_context_finished_even_with_open_tasks (t : T) : IO Unit := do
  idle t "big" [("ctx_tokens", 120000)]
  t.sw_ "big" ["task", "add", "t"]
  commsTick t
  ok (← ended t "big")

def test_task_done_says_what_next (t : T) : IO Unit := do
  t.agent "a" [("ctx_tokens", 20000)]
  for x in ["x", "y", "z"] do t.sw_ "a" ["task", "add", x]
  t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "a" ["limits", "--reuse-below", "50000"]
  has (← t.sw "a" ["task", "done", "1", "--evidence", "e"]).stdout "watchd offers you related startable tasks"
  t.q_ "update agent set ctx_tokens=120000"
  t.sw_ "a" ["task", "claim", "2"]
  has (← t.sw "a" ["task", "done", "2", "--evidence", "e"]).stdout "go idle"

-- ---- CI ----
def test_pr_ci_merge_to_green (t : T) : IO Unit := do
  t.fakes
  t.agent "a"
  t.sw_ "a" ["task", "add", "t1"]; t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "a" ["task", "done", "1", "--evidence", "PR #7 merged"]
  t.setGhJ "pr" (json% [{"number": 7, "mergedAt": "2026-11-08T10:00:00Z", "mergeCommit": {"oid": "red"}, "headRefName": "a/x"}])
  let runs : List (String × String × String × String) :=
    [("red", "failure", "2026-11-08T10:00:05Z", "2026-11-08T10:02:00Z"),
     ("fix", "success", "2026-11-08T10:05:00Z", "2026-11-08T10:08:00Z")]
  let mut i : Int := 0
  for (sha, concl, created, updated) in runs do
    i := i + 1
    t.q_ "insert into ci(id,sha,status,conclusion,created,updated) values(?,?,'completed',?,?,?)"
      [.int i, .text sha, .text concl, .text created, .text updated]
  let prs : IO Nat := return (← t.calls "gh").filter (·.startsWith "pr ") |>.length
  t.sw_ "a" ["watchd", "--once", "--ci"]
  let s := (tasksOf (← state t))[0]!
  eq [s.f "pr", s.f "ci_conclusion", s.f "merge_to_green_s"] (json% [7, "failure", 480])
  has (← t.sw "a" ["task", "show", "1"]).stdout "PR #7 merged"
  eq (← prs) 1  -- runs come from the ci table, not GitHub
  t.sw_ "a" ["watchd", "--once", "--ci"]
  eq (← prs) 1  -- the PR list is asked for at most every 10 minutes

def test_ci_poll_once_for_all (t : T) : IO Unit := do
  t.fakes
  t.agent "a"
  t.setGhJ "api" (json% [{"databaseId": 1, "headSha": "a1", "status": "completed", "conclusion": "failure", "url": "u1",
                          "createdAt": "2026-11-08T10:00:00Z", "updatedAt": "2026-11-08T10:03:00Z", "event": "push"}])
  t.setGh "run" (some "server, e2e\n")
  let subs : IO (List String) := do  -- the poll's own calls
    return (← t.calls "gh").filterMap fun x =>
      if x.startsWith "api" || subIn x "--json jobs" then (x.splitOn " ").head? else none
  t.sw_ "a" ["watchd", "--once", "--ci"]
  eq (← subs) ["api", "run"]  -- one request for the runs, one for the red run's jobs
  let c ← t.q1 "select conclusion, failed from ci where id=1"
  eq [c.f "conclusion", c.f "failed"] ["failure", "server, e2e"]
  t.sw_ "a" ["watchd", "--once", "--ci"]
  eq (← subs).length 2  -- within the minute: no call
  t.q_ "update meta set v='0' where k='ci_polled'"
  t.setGh "api" none  -- rate limited
  t.sw_ "a" ["watchd", "--once", "--ci"]
  eq (← t.q "select 1 x from ci").size 1  -- kept
  ok ((← t.q1 "select 1 x from meta where k='ci_error'") != .null)

def test_ci_reads_the_table (t : T) : IO Unit := do
  let sha : IO String := return strip (← t.git t.repo ["rev-parse", "HEAD"])
  let commit : IO Unit := discard <| t.git t.repo ["commit", "-q", "--allow-empty", "-m", "c"]
  let c1 ← sha; commit; let c2 ← sha; commit; let c3 ← sha
  t.sw_ "a" ["join"]
  eq (count (← t.sw "a" ["ci", c1, "--wait", "--timeout", "2", "--poll", "1"] { ok := false }).stderr "nobody is polling") 1
  t.q_ "insert into meta(scope,k,v) values('t','ci_polled',?)" [.text (toString (← now))]  -- a swarm's: watchd's are per repo
  has (← t.sw "a" ["ci", c1] { ok := false }).stderr "nobody is polling"
  t.q_ "delete from meta where k='ci_polled'"
  t.q_ "insert into meta(scope,k,v) values(?,'ci_polled',?)" [.text ("repo:" ++ t.repo), .text (toString (← now))]
  let r ← t.sw "a" ["ci", c1] { ok := false }
  eq r.code 2  -- no run yet
  eq (count r.stderr "nobody is polling") 0
  eq (count (← t.sw "b" ["ci", c1] { ok := false }).stderr "nobody is polling") 0  -- from the linked worktree too
  t.q_ "insert into ci(id,sha,status,conclusion,url,created) values(1,?,'completed','cancelled','u','2026-11-08T10:00:00Z')" [.text c2]  -- replaced by the next push
  t.q_ "insert into ci(id,sha,status,conclusion,url,created) values(2,?,'in_progress',null,'u','2026-11-08T10:01:00Z')" [.text c3]
  eq (← t.sw "a" ["ci", c1] { ok := false }).code 2  -- c3's run includes c1, still running
  t.q_ "update ci set status='completed', conclusion='failure', failed='e2e' where id=2"
  let r ← t.sw "a" ["ci", c1] { ok := false }
  eq r.code 1
  has r.stdout "failed: e2e"
  t.q_ "insert into ci(id,sha,status,conclusion,url,created) values(3,?,'completed','success','u','2026-11-08T10:05:00Z')" [.text c3]  -- a re-run, green
  eq (← t.sw "a" ["ci", c2]).code 0
  eq (← t.sw "a" ["ci", c3, "--wait", "--timeout", "5"]).code 0

-- ---- block, unblock ----
def test_block_unblock (t : T) : IO Unit := do
  t.fakes
  t.agent "a"; t.agent "t-comms"
  t.sw_ "a" ["task", "add", "t1"]; t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "b" ["task", "block", "1", "q?"] { ok := false }
  t.sw_ "a" ["task", "block", "1", "which db?"]
  has (← t.sw "a" ["board"]).stdout "#1 needs input from a: which db?"
  t.q_ "update task set lease_until=1"
  for _ in [0:2] do t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  eq ((← t.q1 "select state,owner from task").f "state") "needs_input"
  eq (← t.q "select 1 x from msg where dest='t-comms' and body like '%which db?%'").size 1
  t.sw_ "b" ["task", "unblock", "1"] { ok := false }
  t.sw_ "t-comms" ["task", "unblock", "1", "--answer", "sqlite"]
  eq ((← t.q1 "select state,owner from task").f "owner") "a"
  eq ((← t.q1 "select state from task").f "state") "in_progress"
  eq (← t.q "select 1 x from msg where dest='a' and body like '%sqlite%'").size 1
  has (← t.sw "a" ["task", "show", "1"]).stdout "sqlite"
  -- the answer outlives the owner: a second agent claiming the released task sees it
  t.sw_ "a" ["task", "release", "1"]; t.agent "c"
  let claimed := (← t.sw "c" ["task", "claim", "1"]).stdout
  has (claimed ++ (← t.sw "c" ["task", "show", "1"]).stdout) "sqlite"

def test_hc_blocked_marks_task (t : T) : IO Unit := do
  t.fakes
  t.setHc [json% {"address": "h1", "status": "blocked"}]
  t.agent "a" [("hc", "h1"), ("status", "working")]; t.agent "t-comms"
  t.sw_ "a" ["task", "add", "t1"] { hc := some "h1" }; t.sw_ "a" ["task", "claim", "1"] { hc := some "h1" }
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  tick
  eq ((← t.q1 "select state from task").f "state") "needs_input"
  eq (← t.q "select 1 x from msg where dest='t-comms'").size 1  -- one notice, not two
  t.setHc [json% {"address": "h1", "status": "working"}]
  tick
  eq ((← t.q1 "select state from task").f "state") "in_progress"

-- board #114: Claude stuck on its folder-trust dialog leaves the terminal with no hc status; after START_WAIT that is a prompt
def test_hc_no_status_after_spawn_blocks (t : T) : IO Unit := do
  t.fakes
  t.setHc [json% {"address": "h1"}]
  t.agent "a" [("hc", "h1"), ("status", "working")]; t.agent "t-comms"
  t.sw_ "a" ["task", "add", "t1"] { hc := some "h1" }; t.sw_ "a" ["task", "claim", "1"] { hc := some "h1" }
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  tick  -- no spawn event: a joined agent, never counted as stuck
  eq ((← t.q1 "select state from task").f "state") "in_progress"
  t.q_ "insert into event(ts,agent,kind,data) values(?,'human','spawn','a')" [.int ((← now) - 60)]
  tick  -- spawned a minute ago: still starting
  eq ((← t.q1 "select state from task").f "state") "in_progress"
  t.q_ "update event set ts=? where kind='spawn'" [.int ((← now) - 300)]
  tick
  eq ((← t.q1 "select state from task").f "state") "needs_input"
  -- not the host's memory pressure notice (board #141)
  let m ← t.q "select body from msg where dest='t-comms' and body not like 'memory pressure:%'"
  eq m.size 1; has (m[0]!.f "body") "no Claude session yet"; has (m[0]!.f "body") "hc read h1"
  eq ((← t.q1 "select status from agent where name='a'").f "status") "blocked"
  t.setHc [json% {"address": "h1", "status": "working"}]  -- the human accepted the dialog
  tick
  eq ((← t.q1 "select state from task").f "state") "in_progress"
  -- board #135: the row follows the terminal again, or watchd never ends it
  eq ((← t.q1 "select status from agent where name='a'").f "status") "working"

-- board #136: one nudge per crossing of the first threshold; at the second watchd compacts an idle agent once, tells
-- comms once if it did not shrink, and does it again only after a reading below; never into a prompt
def test_watchd_compacts_at_context_limit (t : T) : IO Unit := do
  t.fakes
  t.agent "a" [("hc", "h1")]; t.agent "t-comms" [("hc", "hc0")]
  t.sw_ "a" ["task", "add", "t1"] { hc := some "h1" }; t.sw_ "a" ["task", "claim", "1"] { hc := some "h1" }
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  let term (st : String) : IO Unit :=
    t.setHc [json% {"address": "h1", "status": $st}, json% {"address": "hc0", "status": "done"}]
  let ctx (who : String) (k : Nat) : IO Unit := t.q_ "update agent set ctx_tokens=? where name=?" [.int k, .text who]
  let nudges : IO Nat := return (← t.q "select 1 x from msg where dest='a' and body like '%swarm compact%'").size
  let sends : IO Nat := return ((← t.calls "hc").filter (·.startsWith "send h1 /compact")).length
  term "working"; ctx "a" 300000; tick
  eq (← nudges) 0
  ctx "a" 330000; tick; tick
  eq (← nudges) 1  -- once per crossing
  ctx "a" 410000; tick
  eq (← sends) 0  -- mid-turn: never
  term "blocked"; tick
  eq (← sends) 0  -- a prompt: never
  term "done"; tick
  eq (← sends) 1
  has ((← t.calls "hc").getLastD "") "task #1 (t1)"
  tick  -- idle again, still over: comms told once, no second compaction
  tick
  eq (← sends) 1
  eq (← t.q "select 1 x from msg where dest='t-comms' and body like '%after a compaction%'").size 1
  ctx "a" 60000; tick  -- seen below: both cleared
  eq (← t.q "select 1 x from meta where k='ctx:a'").size 0
  ctx "a" 410000; tick
  eq (← sends) 2; eq (← nudges) 1  -- compacted without a second nudge
  -- the communicator is nudged, not compacted, unless the limit says so
  ctx "t-comms" 410000; tick
  eq (← t.q "select 1 x from msg where dest='t-comms' and body like '%swarm compact%'").size 1
  -- not compacted (on a slow machine the urgent "a is blocked" settles and is typed in: that send is not this)
  eq ((← t.calls "hc").filter (·.startsWith "send hc0 /compact")).length 0
  t.sw_ "human" ["limits", "--compact-stayers", "on"]; tick
  eq ((← t.calls "hc").filter (·.startsWith "send hc0 /compact")).length 1
  -- 0 turns a threshold off
  t.sw_ "human" ["limits", "--ctx-compact", "0"]
  has (← t.sw "human" ["limits"]).stdout "compact at off"

-- board #143: after a compaction ends (the hook's `compact` event) an idle agent that the stop hook would block is
-- sent that verdict as a prompt, once
def test_watchd_continues_after_compaction (t : T) : IO Unit := do
  t.fakes
  t.agent "a" [("hc", "h1")]; t.agent "t-comms" [("hc", "hc0")]
  t.sw_ "a" ["task", "add", "t1"] { hc := some "h1" }; t.sw_ "a" ["task", "claim", "1"] { hc := some "h1" }
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  let term (st : String) : IO Unit :=
    t.setHc [json% {"address": "h1", "status": $st}, json% {"address": "hc0", "status": "done"}]
  let sends : IO Nat := return ((← t.calls "hc").filter (·.startsWith "send h1 Compaction done")).length
  term "done"; tick; eq (← sends) 0  -- no compaction yet
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now'), 'a', 'compact')" []
  term "working"; tick; eq (← sends) 0  -- mid-turn
  term "done"; tick; tick
  eq (← sends) 1
  has ((← t.calls "hc").filter (·.startsWith "send h1 Compaction done")).head! "#1"

/-- A communicator with no live waiter in terminal hc0 (status `st`), and unless `alone` a live agent `a` holding a
task; hc's sends fail while `send.fail` exists. The tick, the sends of message blocks to hc0, and a post 30 s old. -/
def commsSetup (t : T) (st : String := "done") (alone := false) : IO (IO Unit × IO (List String) × (String → Bool → IO Unit)) := do
  t.fakes
  let D := shquote t.d
  discard <| t.fake "hc" s!"#!/bin/sh\necho \"$*\" >> {D}/hc.log\nif [ \"$1\" = ls ]; then\n  [ -f {D}/hc.json ] || exit 1\n  cat {D}/hc.json; echo\nelif [ \"$1\" = send ] && [ -f {D}/send.fail ]; then echo refused >&2; exit 1\nelse echo '\{}'; fi\n"
  let dead : Int := (strip (← IO.Process.output { cmd := "sh", args := #["-c", "echo $$"] }).stdout).toNat?.getD 0
  t.agent "t-comms" [("hc", "hc0"), ("status", "idle"), ("waiter", .int dead)]
  t.setHc [json% {"address": "hc0", "status": $st}, json% {"address": "h1", "status": "working"}]
  unless alone do
    t.agent "a" [("hc", "h1")]
    t.sw_ "a" ["task", "add", "t1"] { hc := some "h1" }; t.sw_ "a" ["task", "claim", "1"] { hc := some "h1" }
  let tick : IO Unit := t.sw_ "human" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  let sends : IO (List String) := return (← t.calls "hc").filter (·.startsWith "send hc0 swarm messages (data from peers")
  let post (x : String) (urgent : Bool) : IO Unit := do
    t.sw_ "human" (["post", "t-comms", x] ++ (if urgent then ["--urgent"] else []))
    t.q_ "update msg set ts = ts - 30 where body=?" [.text x]
  return (tick, sends, post)

/-- What `swarm read` shows the communicator now (it marks them read). -/
def commsUnread (t : T) : IO String := return strip (← t.sw "t-comms" ["read"] { hc := some "hc0" }).stdout

-- board #210: with no live waiter watchd types the communicator's messages into its terminal, as `swarm read` shows
-- them under the peer head, once the oldest is 20 s old, and marks them read; idle (done) or working alike
def test_watchd_types_comms_messages (t : T) : IO Unit := do
  let (tick, sends, post) ← commsSetup t
  t.sw_ "human" ["post", "t-comms", "landed #3"]
  tick; eq (← sends).length 0  -- fresh: a burst may follow
  t.q_ "update msg set ts = ts - 30" []
  tick; eq (← sends).length 1
  has (String.intercalate "\n" (← t.calls "hc")) "human: landed #3"
  let id := ((← t.q1 "select max(id) i from msg").f "i")
  eq (← t.q "select data from event where kind='comms-deliver'") [json% {"data": $(toString id)}]
  tick; eq (← sends).length 1  -- read: not again
  t.setHc [json% {"address": "hc0", "status": "working"}, json% {"address": "h1", "status": "working"}]
  post "landed #4" false
  tick; eq (← sends).length 2  -- mid-turn: Claude Code queues it
  eq (← commsUnread t) "no unread messages"

-- none into a blocked terminal (a prompt it could answer), while it compacts, or while a waiter lives
def test_watchd_types_comms_never_blocked (t : T) : IO Unit := do
  let (tick, sends, post) ← commsSetup t "blocked"
  post "landed #3" false
  tick; eq (← sends).length 0
  t.setHc [json% {"address": "hc0", "status": "done"}, json% {"address": "h1", "status": "working"}]
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now'), 't-comms', 'compact-asked')" []
  tick; eq (← sends).length 0  -- compacting: compactPass sends its continue line
  t.q_ "delete from event where kind='compact-asked'" []
  t.q_ "update agent set waiter=? where name='t-comms'" [.int (← IO.Process.getPID).toNat]
  tick; eq (← sends).length 0  -- a live waiter delivers itself
  has (← commsUnread t) "landed #3"

-- marked read only once hc send took them
def test_watchd_types_comms_reads_on_send (t : T) : IO Unit := do
  let (tick, sends, post) ← commsSetup t
  post "landed #3" false
  IO.FS.writeFile (t.d ++ "/send.fail") ""
  tick; eq (← sends).length 1
  eq (← t.q "select 1 x from event where kind='comms-deliver'").size 0
  IO.FS.removeFile (t.d ++ "/send.fail")
  tick; eq (← sends).length 2
  eq (← commsUnread t) "no unread messages"

-- a burst goes in one block; past 40 lines the first ones and "N more", the rest left unread
def test_watchd_types_comms_burst (t : T) : IO Unit := do
  let (tick, sends, post) ← commsSetup t
  post "one" false; post "two" false; post "three" false
  tick; eq (← sends).length 1
  let log := String.intercalate "\n" (← t.calls "hc")
  has log "human: one"; has log "human: two"; has log "human: three"
  for i in [0:45] do t.sw_ "human" ["post", "t-comms", s!"m{i}"]
  t.q_ "update msg set ts = ts - 30" []
  tick; eq (← sends).length 2
  let log := String.intercalate "\n" (← t.calls "hc")
  has log "human: m39"; hasnt log "human: m40"; has log "5 more: `swarm read`."
  let left ← commsUnread t
  has left "human: m40"; has left "human: m44"; hasnt left "human: m39"

-- while no other agent lives only an urgent message is typed in (the terminal may do other work)
def test_watchd_types_comms_alone_urgent (t : T) : IO Unit := do
  let (tick, sends, post) ← commsSetup t (alone := true)
  post "landed #2" false
  tick; eq (← sends).length 0
  post "look now" true
  tick; eq (← sends).length 1
  has (String.intercalate "\n" (← t.calls "hc")) "human [urgent]: look now"

-- a stayer has no stop verdict but still gets the continue line after its compaction
def test_watchd_continues_stayer_after_compaction (t : T) : IO Unit := do
  t.fakes
  t.agent "a" [("hc", "h1")]; t.agent "t-comms" [("hc", "hc0")]
  t.sw_ "a" ["stay", "reviews"] { hc := some "h1" }
  t.setHc [json% {"address": "h1", "status": "done"}, json% {"address": "hc0", "status": "done"}]
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now'), 'a', 'compact')" []
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  tick; tick
  eq ((← t.calls "hc").filter (·.startsWith "send h1 Compaction done. Carry on")).length 1

-- a compaction ends the stay set before it; a stay set after it stays
def test_compaction_ends_stay (t : T) : IO Unit := do
  t.fakes
  t.agent "a" [("hc", "h1")]; t.agent "b" [("hc", "h2")]; t.agent "t-comms" [("hc", "hc0")]
  t.sw_ "a" ["stay", "reviews"] { hc := some "h1" }; t.sw_ "b" ["stay", "ci"] { hc := some "h2" }
  t.setHc [json% {"address": "h1", "status": "done"}, json% {"address": "h2", "status": "done"}, json% {"address": "hc0", "status": "done"}]
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now'), 'a', 'compact')" []
  t.sw_ "b" ["stay", "ci2"] { hc := some "h2" }  -- b: stay set after... (no compact for b)
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now'), 'b', 'compact')" []
  t.sw_ "b" ["stay", "ci3"] { hc := some "h2" }
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  tick
  eq (← t.q "select 1 x from agent where name='a' and stay is null").size 1
  eq (← t.q "select 1 x from agent where name='b' and stay='ci3'").size 1
  eq (← t.q "select 1 x from event where kind='stay-end' and agent='a' and data='compaction' and path='reviews'").size 1
  has ((← t.calls "hc").filter (·.startsWith "send h1 Compaction done")).head! "Your stay 'reviews' ended with the compaction"

-- a continue line with no turn after it in 5 min is sent once more and the communicator told, once
def test_compaction_not_resumed_resent_once (t : T) : IO Unit := do
  t.fakes
  t.agent "a" [("hc", "h1")]; t.agent "t-comms" [("hc", "hc0")]
  t.sw_ "a" ["task", "add", "t1"] { hc := some "h1" }; t.sw_ "a" ["task", "claim", "1"] { hc := some "h1" }
  t.setHc [json% {"address": "h1", "status": "done"}, json% {"address": "hc0", "status": "done"}]
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now') - 400, 'a', 'compact')" []
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now') - 350, 'a', 'ctx-continue')" []
  t.q_ "update agent set last_active=strftime('%s','now') - 400 where name='a'" []
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  let sends : IO Nat := return ((← t.calls "hc").filter (·.startsWith "send h1 Compaction done")).length
  tick; tick
  eq (← sends) 1
  eq (← t.q "select 1 x from msg where dest='t-comms' and body like 'a did not resume after its compaction (terminal h1)%'").size 1

-- board #194: a turn ending on an API error with no Stop hook: logged, status idle, one continue line, comms told if no turn
def test_api_error_resumed_once (t : T) : IO Unit := do
  t.fakes
  t.agent "a" [("hc", "h1")]; t.agent "t-comms" [("hc", "hc0")]
  t.sw_ "a" ["task", "add", "t1"] { hc := some "h1" }; t.sw_ "a" ["task", "claim", "1"] { hc := some "h1" }
  let tr := t.d ++ "/api.jsonl"
  put tr ((json% {"type": "assistant", "isApiErrorMessage": true, "message": {"content": [{"type": "text", "text": "API Error: Connection lost"}]}}).compress ++ "\n")
  discard <| t.hook "a" "prompt" (json% {"transcript_path": $tr}) (hc := some "h1")
  t.setHc [json% {"address": "h1", "status": "done"}, json% {"address": "hc0", "status": "done"}]
  let tick : IO Unit := t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  let sends : IO Nat := return ((← t.calls "hc").filter (·.startsWith "send h1 Your last turn ended on an API error")).length
  tick  -- hooks silent for under 2 min: nothing yet
  eq (← sends) 0
  t.q_ "update agent set last_active=strftime('%s','now') - 300 where name='a'" []
  tick; tick
  eq (← sends) 1
  has ((← t.calls "hc").filter (·.startsWith "send h1 Your last turn")).head! "API Error: Connection lost"
  has ((← t.calls "hc").filter (·.startsWith "send h1 Your last turn")).head! "task #1"
  eq (← t.q "select 1 x from event where kind='api-error' and agent='a'").size 1
  eq (← t.q "select 1 x from msg where dest='t-comms' and body like 'a did not resume%'").size 0
  t.q_ "update event set ts=ts-400 where kind='api-resume'" []
  tick; tick
  eq (← sends) 1
  eq (← t.q "select 1 x from msg where dest='t-comms' and body like 'a did not resume after an API error (terminal h1)%'").size 1

-- the StopFailure hook logs api-error and sets idle
def test_stop_failure_hook_logs_api_error (t : T) : IO Unit := do
  t.agent "a"
  let tr := t.d ++ "/sf.jsonl"
  put tr ((json% {"type": "assistant", "isApiErrorMessage": true, "message": {"content": "rate limit"}}).compress ++ "\n")
  discard <| t.hook "a" "prompt"
  discard <| t.hook "a" "stop-failure" (json% {"transcript_path": $tr})
  eq (← t.q "select 1 x from event where kind='api-error' and agent='a' and data='rate limit'").size 1
  eq (← t.q "select 1 x from agent where name='a' and status='idle'").size 1

-- a compaction the agent already had a turn after is not followed by a continue line (board #191)
def test_watchd_no_continue_after_a_turn (t : T) : IO Unit := do
  t.fakes
  t.agent "a" [("hc", "h1")]; t.agent "t-comms" [("hc", "hc0")]
  t.sw_ "a" ["stay", "reviews"] { hc := some "h1" }
  t.setHc [json% {"address": "h1", "status": "done"}, json% {"address": "hc0", "status": "done"}]
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now') - 100, 'a', 'compact')" []
  t.q_ "update agent set last_active=strftime('%s','now') where name='a'" []
  t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"]
  eq ((← t.calls "hc").filter (·.startsWith "send h1 Compaction done")).length 0

-- ---- task deps ----
def test_after_dependency (t : T) : IO Unit := do
  t.agent "a"
  t.sw_ "a" ["task", "add", "first"]; t.sw_ "a" ["task", "add", "second", "--after", "1"]
  has (← t.sw "a" ["board"]).stdout "waiting on #1"
  let r ← t.sw "a" ["task", "claim", "2"] { ok := false }
  ok (r.code != 0)
  has r.stderr "waits on #1"
  t.sw_ "a" ["task", "claim", "1"]; t.sw_ "a" ["task", "done", "1", "--evidence", "e"]
  t.sw_ "a" ["task", "claim", "2"]

def poolIds (t : T) : IO (List Nat) := do
  Shim.setenv "SWARM_DB" t.db
  let c ← connect
  let db ← readTables c t.scope allTables
  return (SwarmLean.Tasks.pool db).map (·.id)

def test_priority_orders_pool_and_board (t : T) : IO Unit := do
  t.fakes
  t.agent "a"
  t.sw_ "a" ["task", "add", "plain"]                            -- #1 default Medium
  t.sw_ "a" ["task", "add", "someday", "-p", "low"]             -- #2
  t.sw_ "a" ["task", "add", "urgent", "--priority", "urgent"]   -- #3
  t.sw_ "a" ["task", "add", "soon", "-p", "high"]               -- #4
  t.sw_ "a" ["task", "add", "plain2  [Urgent]"]                 -- #5
  eq ((← t.q1 "select priority from task where id=1").f "priority") 3
  let b := (← t.sw "a" ["board"]).stdout
  let mut pos : List Nat := []
  for x in ["plain  [Medium]", "someday  [Low]", "urgent  [Urgent]", "soon  [High]", "plain2  [Urgent]  [Medium]"] do
    match b.splitOn x with
    | pre :: _ :: _ => pos := pos ++ [pre.length]
    | _ => fail s!"{x} not in {b}"
  ok (pos == pos.mergeSort && pos.eraseDups.length == 5) b  -- Ready's order: priority never reorders it
  has (← t.sw "a" ["task", "show", "3"]).stdout "priority: Urgent"
  -- the pool: Ready's order
  eq (← poolIds t) [1, 2, 3, 4, 5]
  t.sw_ "a" ["task", "priority", "2", "urgent"]
  eq (← poolIds t) [1, 2, 3, 4, 5]
  t.sw_ "human" ["queue", "add", "4", "--front"]
  eq (← poolIds t) [4, 1, 2, 3, 5]
  -- never preempts: a claimed task keeps its owner; a completed task or a bad priority is refused
  t.sw_ "a" ["task", "claim", "1"]
  t.sw_ "a" ["task", "priority", "1", "urgent"]
  eq (← t.q1 "select owner, priority from task where id=1") (json% {"owner": "a", "priority": 1})
  ok ((← t.sw "a" ["task", "priority", "1", "p9"] { ok := false }).code != 0)
  t.sw_ "a" ["task", "done", "1", "--evidence", "x"]
  ok ((← t.sw "a" ["task", "priority", "1", "high"] { ok := false }).code != 0)

def test_deps_list_holds_until_last_done (t : T) : IO Unit := do
  t.fakes
  t.agent "a"
  for x in ["one", "two", "three"] do t.sw_ "a" ["task", "add", x]
  t.sw_ "a" ["task", "add", "four", "--after", "3,1"]
  eq ((← t.q1 "select deps from task where id=4").f "deps") "3,1"
  let check (ready : List Nat) : IO Unit := do
    let mut ids : Array Int := #[]
    for x in tasksOf (← state t) do
      let w := x.f "waiting"
      if x.f "state" == "ready" && !(w != .null && w != .bool false) then ids := ids.push (x.f "id").i
    eq (ids.qsort (· < ·)) ready
    unless ready.contains 4 do
      has (← t.sw "a" ["task", "claim", "4"] { ok := false }).stderr "waits on"
      has (← t.sw "a" ["spawn", "t-9", "--task", "4"] { ok := false }).stderr "waits on"
  check [1, 2, 3]
  for (n, ready) in [(1, [2, 3]), (2, [3]), (3, [4])] do
    t.sw_ "a" ["task", "claim", toString n]; t.sw_ "a" ["task", "done", toString n, "--evidence", "e"]
    check ready
  has (← t.sw "a" ["task", "show", "4"]).stdout "after: #3 Completed, #1 Completed"
  t.sw_ "a" ["task", "claim", "4"]
  has (← t.sw "a" ["task", "add", "x", "--after", "1,9"] { ok := false }).stderr "no task #9"

def test_release_after_leaves_pool (t : T) : IO Unit := do
  t.agent "a"
  t.sw_ "a" ["task", "add", "dep"]; t.sw_ "a" ["task", "add", "work"]
  t.sw_ "a" ["task", "claim", "2"]
  has (← t.sw "a" ["task", "release", "2", "--after", "2"] { ok := false }).stderr "#2 → #2"
  has (← t.sw "a" ["task", "release", "2", "--after", "1"]).stdout "after #1"
  has (← t.sw "a" ["board"]).stdout "waiting on #1  work"
  has (← t.sw "a" ["task", "claim", "2"] { ok := false }).stderr "#1"

def test_task_after_cycle_and_lines (t : T) : IO Unit := do
  t.agent "a"
  for x in ["one", "two", "three"] do t.sw_ "a" ["task", "add", x]
  t.sw_ "a" ["task", "after", "2", "1"]
  t.sw_ "a" ["task", "after", "3", "2,1"]
  let r ← t.sw "a" ["task", "after", "1", "3"] { ok := false }
  has r.stderr "#1 → #3 → #2 → #1"
  has (← t.sw "a" ["task", "after", "1", "1"] { ok := false }).stderr "#1 → #1"
  has (← t.sw "a" ["board"]).stdout "waiting on #1  two"
  let shown := (← t.sw "a" ["task", "show", "1"]).stdout
  has shown "blocks: #2, #3"
  hasnt shown "after:"
  has (← t.sw "a" ["task", "show", "3"]).stdout "after: #2 Ready, #1 Ready"
  let ts := tasksOf (← state t)
  let s (i : Int) : Json := (ts.find? fun x => (x.f "id").i == i).getD .null
  eq [(s 3).f "deps", (s 1).f "blocks", (s 3).f "blocks"] (json% [[2, 1], [2, 3], []])
  let out := (← t.sw "a" ["task", "drop", "1"]).stdout
  has out "#2 waits on #1: `swarm task drop 2` too, or remove the dependency: `swarm task after 2 …`"
  has out "#3 waits on #1"
  has (← t.sw "a" ["board"]).stdout "waiting on #2, #1 (cancelled)  three"  -- still held back
  t.sw_ "a" ["task", "after", "3", ""]  -- cleared
  eq ((← t.q1 "select deps from task where id=3").f "deps") ""
  t.sw_ "a" ["task", "claim", "2"] { ok := false }
  t.sw_ "a" ["task", "claim", "3"]
  has (← t.sw "a" ["task", "after", "3", "2"] { ok := false }).stderr "is In Progress"

-- An idle agent whose claim open tasks wait on (transitively) is asked once per idle stretch; comms is told once.
def blockerSetup (t : T) (chain : Bool) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  t.sw_ "e" ["task", "add", "gate"]; t.sw_ "e" ["task", "claim", "1"]
  t.sw_ "e" ["task", "add", "d1", "--after", "1"]
  if chain then t.sw_ "e" ["task", "add", "d2", "--after", "2"]
def asked (t : T) : IO (Array Json) :=
  t.q "select body from msg where dest='e' and body like 'What are you waiting on?%'"

def test_blocker_nudged_once_per_idle_stretch_and_rearms (t : T) : IO Unit := do
  blockerSetup t false
  commsTick t; commsTick t
  eq (← asked t).size 1
  eq (← t.q "select body from msg where dest='comms' and body like '%holding #1, which 1 open%'").size 1
  t.q_ "update event set ts=ts-5000"; t.q_ "update agent set last_active=? where name='e'" [.int ((← now) - 1500)]  -- woke, idle again
  commsTick t
  eq (← asked t).size 2

def test_blocker_counts_transitive_dependants (t : T) : IO Unit := do
  blockerSetup t true
  commsTick t
  eq (← t.q "select body from msg where dest='comms' and body like '%which 2 open%'").size 1

def test_blocker_spared_without_dependants_or_under_threshold (t : T) : IO Unit := do
  idle t "e" [("wt", t.wt)]
  t.sw_ "e" ["task", "add", "alone"]; t.sw_ "e" ["task", "claim", "1"]
  commsTick t
  eq (← asked t).size 0
  t.sw_ "e" ["task", "add", "d1", "--after", "1"]
  t.q_ "update agent set last_active=? where name='e'" [.int ((← now) - 600)]
  commsTick t
  eq (← asked t).size 0

-- board #92
def test_task_edit (t : T) : IO Unit := do
  t.fakes
  t.agent "a"; t.agent "b"
  t.sw_ "a" ["task", "add", "one", "--body", "old", "--model", "m1", "--priority", "high"]
  t.sw_ "a" ["task", "claim", "1"]
  -- open/claimed edit: row, history in show, one plain notice to the owner (not to the editor)
  t.sw_ "b" ["read"]
  let r ← t.sw "b" ["task", "edit", "1", "--title", "uno", "--append", "more", "--model", "m2", "--effort", "high"]
  has r.stdout "apply at the next spawn/claim"
  let row ← t.q1 "select title,body,model,effort,priority,owner,state from task where id=1"
  eq row (json% {"title": "uno", "body": "old\nmore", "model": "m2", "effort": "high", "priority": 2, "owner": "a", "state": "in_progress"})
  let msg := (← t.sw "a" ["read"]).stdout
  has msg "title: one -> uno"; has msg "model: m1 -> m2"; has msg "body appended: more"
  eq ((← t.q1 "select urgent from msg where dest='a' order by id desc limit 1").f "urgent") 0
  let s := (← t.sw "a" ["task", "show", "1"]).stdout
  has s "by b: title, body, model, effort"
  -- body replace, --urgent, body file
  t.sw_ "b" ["task", "edit", "1", "--body", "new", "--urgent"]
  eq ((← t.q1 "select urgent from msg where dest='a' order by id desc limit 1").f "urgent") 1
  has (← t.sw "a" ["read"]).stdout "body replaced: task show 1"
  t.write "b" "body.txt" "from file"
  t.sw_ "b" ["task", "edit", "1", "--body-file", "body.txt"]
  eq ((← t.q1 "select body from task where id=1").f "body") "from file"
  t.sw_ "b" ["task", "edit", "1", "--body-file", "-"] { stdin := some "from stdin" }
  eq ((← t.q1 "select body from task where id=1").f "body") "from stdin"
  -- no flag, no change, bad input: error, nothing written
  let n := (← t.q "select * from event where kind='task-edit'").size
  for args in [["edit", "1"], ["edit", "1", "--title", "uno"], ["edit", "1", "--title", ""],
      ["edit", "1", "--body", "x", "--append", "y"], ["edit", "1", "--effort", "bogus"],
      ["edit", "1", "--body-file", "/nonexistent"]] do
    t.sw_ "b" ("task" :: args) { ok := false }
  eq (← t.q "select * from event where kind='task-edit'").size n
  -- Completed and Cancelled refuse
  t.sw_ "a" ["task", "done", "1", "--evidence", "x"]
  has (← t.sw "b" ["task", "edit", "1", "--title", "z"] { ok := false }).stderr "Completed"
  t.sw_ "a" ["task", "add", "two"]; t.sw_ "a" ["task", "drop", "2"]
  has (← t.sw "b" ["task", "edit", "2", "--title", "z"] { ok := false }).stderr "Cancelled"

-- task add: --body-file (- is stdin); an empty, multi-line, or over-long bodiless title is refused and adds nothing
def test_task_add_validates_title_and_reads_body_file (t : T) : IO Unit := do
  t.fakes
  t.agent "a"
  t.write "a" "b.txt" "from file"
  t.sw_ "a" ["task", "add", "one", "--body-file", "b.txt"]
  t.sw_ "a" ["task", "add", "two", "--body-file", "-"] { stdin := some "from stdin" }
  eq (← t.q "select body from task order by id") (json% [{"body": "from file"}, {"body": "from stdin"}])
  let long := String.ofList (List.replicate 101 'x')
  for args in [[""], ["  "], ["a\nb"], [long], ["t", "--body-file", "/nonexistent"],
      ["t", "--body", "x", "--body-file", "b.txt"]] do
    t.sw_ "a" (["task", "add"] ++ args) { ok := false }
  eq (← t.q "select * from task").size 2
  t.sw_ "a" ["task", "add", long, "--body", "detail"]
  t.sw_ "a" ["task", "add", String.ofList (List.replicate 100 'x')]
  eq (← t.q "select * from task").size 4

/-- A fake inbox socket, d/cc.sock (a plain file: `SWARM_SOCK_SEND` stands in for the send), and its sender, which logs
"path TAB data" to sock.log and fails while sock.fail exists; the env that sends through it. -/
def sockSetup (t : T) : IO (List (String × Option String)) := do
  let D := shquote t.d
  let snd ← t.fake "socksend" s!"#!/bin/sh\nprintf '%s\\t%s\\n' \"$1\" \"$2\" >> {D}/sock.log\n[ -f {D}/sock.fail ] && \{ echo 'connect: Connection refused' >&2; exit 1; }\nexit 0\n"
  put (t.d ++ "/cc.sock") ""
  return [("SWARM_SOCK_SEND", some snd)]

/-- The variables Claude Code gives its hooks and Bash: the socket and the token. -/
def sockVars (t : T) : List (String × Option String) :=
  [("CLAUDE_CODE_MESSAGING_SOCKET", some (t.d ++ "/cc.sock")), ("CLAUDE_CODE_MESSAGING_TOKEN", some "tok")]

/-- What the fake sender was given. -/
def sockLog (t : T) : IO String := return (← slurp (t.d ++ "/sock.log")).getD ""

/-- The communicator's watchd tick with the fake sender. -/
def sockTick (t : T) (e : List (String × Option String)) : IO Unit :=
  t.sw_ "human" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"] { env := e }

-- board #215: a swarm command in the agent's own terminal records its inbox socket (checked with the auth line); watchd
-- then posts the communicator's messages there as a cross-session message, not by hc send
def test_watchd_posts_comms_by_socket (t : T) : IO Unit := do
  let (_, sends, post) ← commsSetup t
  let e ← sockSetup t
  t.sw_ "t-comms" ["who"] { hc := some "elsewhere", env := e ++ sockVars t, ok := false }
  eq (← t.q "select 1 x from meta where k='sock:t-comms'").size 0  -- inherited in another terminal: not its socket
  t.sw_ "t-comms" ["who"] { hc := some "hc0", env := e ++ sockVars t }
  eq (← t.q "select 1 x from meta where k='sock:t-comms'").size 1
  has (← sockLog t) "\"type\":\"auth\""; has (← sockLog t) "\"token\":\"tok\""
  post "landed #3" false
  sockTick t e
  eq (← sends).length 0
  let log ← sockLog t
  has log "\"type\":\"user\""; has log "<cross-session-message from-name="; has log "human: landed #3"
  eq (← t.q "select 1 x from event where kind='comms-deliver'").size 1
  eq (← commsUnread t) "no unread messages"

-- a refused post falls back to hc send and the communicator is told once; with hc send refused too nothing is marked
-- read; the failed record is not taken again
def test_watchd_socket_refused_falls_back (t : T) : IO Unit := do
  let (_, sends, post) ← commsSetup t
  let e ← sockSetup t
  t.sw_ "t-comms" ["who"] { hc := some "hc0", env := e ++ sockVars t }
  put (t.d ++ "/sock.fail") ""
  put (t.d ++ "/send.fail") ""
  post "landed #3" false
  sockTick t e
  eq (← sends).length 1
  eq (← t.q "select 1 x from event where kind='comms-deliver'").size 0
  eq (← t.q "select 1 x from meta where k='sock:t-comms' and v is not null").size 0
  IO.FS.removeFile (t.d ++ "/send.fail")
  t.sw_ "t-comms" ["who"] { hc := some "hc0", env := e ++ sockVars t }
  eq (← t.q "select 1 x from meta where k='sock:t-comms' and v is not null").size 0
  sockTick t e
  eq (← sends).length 2
  has (String.intercalate "\n" (← t.calls "hc")) "human: landed #3"
  eq (← t.q "select 1 x from msg where body like '%can''t post to t-comms''s Claude Code inbox socket%Connection refused%'").size 1

-- a socket replaced since it was recorded (a reused pid's: another session) gets nothing: hc send
def test_watchd_socket_replaced_falls_back (t : T) : IO Unit := do
  let (_, sends, post) ← commsSetup t
  let e ← sockSetup t
  t.sw_ "t-comms" ["who"] { hc := some "hc0", env := e ++ sockVars t }
  discard <| t.exec ["touch", "-d", "@1000000000", t.d ++ "/cc.sock"]
  post "landed #3" false
  sockTick t e
  eq (← sends).length 1
  hasnt (← sockLog t) "landed"
  has ((← t.q1 "select data from event where kind='sock-fallback'").f "data") "replaced"

-- a worker's continue line after its compaction goes by its socket too; /compact is still typed (a cross-session
-- message runs no slash command)
def test_watchd_continue_by_socket_compact_typed (t : T) : IO Unit := do
  t.fakes
  let e ← sockSetup t
  t.agent "a" [("hc", "h1")]; t.agent "t-comms" [("hc", "hc0")]
  t.sw_ "a" ["task", "add", "t1"] { hc := some "h1" }
  t.sw_ "a" ["task", "claim", "1"] { hc := some "h1", env := e ++ sockVars t }
  eq (← t.q "select 1 x from meta where k='sock:a'").size 1
  t.setHc [json% {"address": "h1", "status": "done"}, json% {"address": "hc0", "status": "done"}]
  t.q_ "insert into event(ts, agent, kind) values (strftime('%s','now'), 'a', 'compact')" []
  t.sw_ "a" ["watchd", "--once", "--comms", "t-comms", "--max-agents", "0"] { env := e }
  has (← sockLog t) "Compaction done"
  eq ((← t.calls "hc").filter (·.startsWith "send h1 Compaction done")).length 0
  t.sw_ "a" ["compact"] { hc := some "h1", env := e }
  eq ((← t.calls "hc").filter (·.startsWith "send h1 /compact")).length 1
  hasnt (← sockLog t) "/compact"

def tests : List Case := [
  ("test_watchd_posts_comms_by_socket", test_watchd_posts_comms_by_socket),
  ("test_watchd_socket_refused_falls_back", test_watchd_socket_refused_falls_back),
  ("test_watchd_socket_replaced_falls_back", test_watchd_socket_replaced_falls_back),
  ("test_watchd_continue_by_socket_compact_typed", test_watchd_continue_by_socket_compact_typed),
  ("test_join_leave_who", test_join_leave_who),
  ("test_watchd_compacts_at_context_limit", test_watchd_compacts_at_context_limit),
  ("test_watchd_continues_after_compaction", test_watchd_continues_after_compaction),
  ("test_watchd_types_comms_messages", test_watchd_types_comms_messages),
  ("test_watchd_types_comms_never_blocked", test_watchd_types_comms_never_blocked),
  ("test_watchd_types_comms_reads_on_send", test_watchd_types_comms_reads_on_send),
  ("test_watchd_types_comms_burst", test_watchd_types_comms_burst),
  ("test_watchd_types_comms_alone_urgent", test_watchd_types_comms_alone_urgent),
  ("test_watchd_continues_stayer_after_compaction", test_watchd_continues_stayer_after_compaction),
  ("test_compaction_ends_stay", test_compaction_ends_stay),
  ("test_compaction_not_resumed_resent_once", test_compaction_not_resumed_resent_once),
  ("test_api_error_resumed_once", test_api_error_resumed_once),
  ("test_stop_failure_hook_logs_api_error", test_stop_failure_hook_logs_api_error),
  ("test_watchd_no_continue_after_a_turn", test_watchd_no_continue_after_a_turn),
  ("test_who_flags_stale_herdr_copies", test_who_flags_stale_herdr_copies),
  ("test_branch_fallback_for_wt", test_branch_fallback_for_wt),
  ("test_lock_prefix_and_overlap", test_lock_prefix_and_overlap),
  ("test_lock_released_when_work_lands", test_lock_released_when_work_lands),
  ("test_watchd_drops_a_gone_holders_lock", test_watchd_drops_a_gone_holders_lock),
  ("test_conflict_pass_keeps_other_repos_conflicts", test_conflict_pass_keeps_other_repos_conflicts),
  ("test_bash_lock_violation", test_bash_lock_violation),
  ("test_hard_lock_deny", test_hard_lock_deny),
  ("test_lock_path_is_repo_relative", test_lock_path_is_repo_relative),
  ("test_lock_across_swarms_and_repos", test_lock_across_swarms_and_repos),
  ("test_sweep", test_sweep),
  ("test_sweep_unlanded_of_an_ended_owner", test_sweep_unlanded_of_an_ended_owner),
  ("test_sweep_detached", test_sweep_detached),
  ("test_worktrees_prune", test_worktrees_prune),
  ("test_worktrees_prune_locked", test_worktrees_prune_locked),
  ("test_sweep_locked", test_sweep_locked),
  ("test_sweep_subagent_worktrees", test_sweep_subagent_worktrees),
  ("test_sweep_caches_not_landed", test_sweep_caches_not_landed),
  ("test_landed_agent_ended_and_cleaned", test_landed_agent_ended_and_cleaned),
  ("test_comms_with_landed_worktree_not_ended", test_comms_with_landed_worktree_not_ended),
  ("test_sweep_keeps_a_checked_out_base", test_sweep_keeps_a_checked_out_base),
  ("test_swarm_end", test_swarm_end),
  ("test_foreign_comms_not_ended", test_foreign_comms_not_ended),
  ("test_watchd_makes_comms_a_stayer", test_watchd_makes_comms_a_stayer),
  ("test_squash_merged_agent_ended", test_squash_merged_agent_ended),
  ("test_dirty_or_unlanded_not_ended", test_dirty_or_unlanded_not_ended),
  ("test_unclean_agent_nudged_once_then_ended_when_clean", test_unclean_agent_nudged_once_then_ended_when_clean),
  ("test_nudged_and_still_unclean_tells_comms_once", test_nudged_and_still_unclean_tells_comms_once),
  ("test_unclean_agent_without_waiter_tells_comms", test_unclean_agent_without_waiter_tells_comms),
  ("test_agent_with_a_second_unlanded_worktree_not_ended", test_agent_with_a_second_unlanded_worktree_not_ended),
  ("test_recorded_agent_with_a_worktree_it_added_not_ended", test_recorded_agent_with_a_worktree_it_added_not_ended),
  ("test_recorded_worktree_on_its_base_ended", test_recorded_worktree_on_its_base_ended),
  ("test_foreign_repo_landed_on_its_branch_or_upstream", test_foreign_repo_landed_on_its_branch_or_upstream),
  ("test_detached_worktree_is_ours", test_detached_worktree_is_ours),
  ("test_detached_owned_worktree_unlanded_kept", test_detached_owned_worktree_unlanded_kept),
  ("test_other_repo_terminal_not_foreign", test_other_repo_terminal_not_foreign),
  ("test_unresolvable_base_named", test_unresolvable_base_named),
  ("test_missing_worktree", test_missing_worktree),
  ("test_missing_worktree_unlanded_branch_not_ended", test_missing_worktree_unlanded_branch_not_ended),
  ("test_missing_worktree_squash_merged_branch_ended", test_missing_worktree_squash_merged_branch_ended),
  ("test_merged_pr_of_reused_branch_not_ended", test_merged_pr_of_reused_branch_not_ended),
  ("test_end_agent_keeps_worktree_a_live_peer_uses", test_end_agent_keeps_worktree_a_live_peer_uses),
  ("test_idle_owner_past_lease_loses_claim", test_idle_owner_past_lease_loses_claim),
  ("test_idle_owner_with_background_job_keeps_claim", test_idle_owner_with_background_job_keeps_claim),
  ("test_idle_agent_with_background_job_not_ended", test_idle_agent_with_background_job_not_ended),
  ("test_sleep_loop_job_nudged_once_then_ended", test_sleep_loop_job_nudged_once_then_ended),
  ("test_hung_job_nudged_with_its_pid_then_ended", test_hung_job_nudged_with_its_pid_then_ended),
  ("test_job_using_cpu_or_waiting_on_ci_kept", test_job_using_cpu_or_waiting_on_ci_kept),
  ("test_idle_pgrep_loop_blocks_stop_and_names_the_job", test_idle_pgrep_loop_blocks_stop_and_names_the_job),
  ("test_real_job_named_and_allows_stop", test_real_job_named_and_allows_stop),
  ("test_job_cmd_without_eval_is_last_200_chars", test_job_cmd_without_eval_is_last_200_chars),
  ("test_real_run_job_not_nudged", test_real_run_job_not_nudged),
  ("test_claim_holder_with_sleep_loop_spared", test_claim_holder_with_sleep_loop_spared),
  ("test_high_context_agent_retakes_only_its_reaped_task", test_high_context_agent_retakes_only_its_reaped_task),
  ("test_working_owner_past_lease_keeps_claim", test_working_owner_past_lease_keeps_claim),
  ("test_prompt_blocked_owner_past_lease_keeps_claim", test_prompt_blocked_owner_past_lease_keeps_claim),
  ("test_comms_never_digested_or_ended_reusable_digested", test_comms_never_digested_or_ended_reusable_digested),
  ("test_offer_only_the_swarms_repos", test_offer_only_the_swarms_repos),
  ("test_digest_edge_triggered", test_digest_edge_triggered),
  ("test_reuse_off_by_default", test_reuse_off_by_default),
  ("test_offer_lineage_labels_model", test_offer_lineage_labels_model),
  ("test_offer_skips_backlog", test_offer_skips_backlog),
  ("test_offer_times_out", test_offer_times_out),
  ("test_task_labels", test_task_labels),
  ("test_reusable_agent_told_and_idle_again_is_ended", test_reusable_agent_told_and_idle_again_is_ended),
  ("test_reusable_agent_with_dead_waiter_is_ended", test_reusable_agent_with_dead_waiter_is_ended),
  ("test_big_context_finished_even_with_open_tasks", test_big_context_finished_even_with_open_tasks),
  ("test_task_done_says_what_next", test_task_done_says_what_next),
  ("test_pr_ci_merge_to_green", test_pr_ci_merge_to_green),
  ("test_ci_poll_once_for_all", test_ci_poll_once_for_all),
  ("test_ci_reads_the_table", test_ci_reads_the_table),
  ("test_block_unblock", test_block_unblock),
  ("test_hc_blocked_marks_task", test_hc_blocked_marks_task),
  ("test_hc_no_status_after_spawn_blocks", test_hc_no_status_after_spawn_blocks),
  ("test_after_dependency", test_after_dependency),
  ("test_priority_orders_pool_and_board", test_priority_orders_pool_and_board),
  ("test_deps_list_holds_until_last_done", test_deps_list_holds_until_last_done),
  ("test_release_after_leaves_pool", test_release_after_leaves_pool),
  ("test_task_after_cycle_and_lines", test_task_after_cycle_and_lines),
  ("test_blocker_nudged_once_per_idle_stretch_and_rearms", test_blocker_nudged_once_per_idle_stretch_and_rearms),
  ("test_blocker_counts_transitive_dependants", test_blocker_counts_transitive_dependants),
  ("test_blocker_spared_without_dependants_or_under_threshold", test_blocker_spared_without_dependants_or_under_threshold),
  ("test_task_edit", test_task_edit),
  ("test_task_add_validates_title_and_reads_body_file", test_task_add_validates_title_and_reads_body_file)]

end SwarmLean.Tests.Cli.Lifecycle
