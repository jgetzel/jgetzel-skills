import SwarmLean.Lib.Agents
import SwarmLean.Lib.Machine
import SwarmLean.Lib.Run
import SwarmLean.Lib.Workspaces
import SwarmLean.Db.Msgs
import SwarmLean.Db.Queue
import SwarmLean.Db.Reuse
import SwarmLean.Db.Sels

/-! watchd.lua's parts that `swarm end` and `swarm endable` run: whether an agent's work landed (landed_ref, landed,
unlanded, unclean_list), what keeps it (end_why, endable_reasons, over fate's reads of one agent), and the end itself
(end_agent). -/

namespace SwarmLean.Lifecycle
open Agents

variable {m : Type → Type} [Monad m]

/-- A command's exit code, 127 when it can't start. -/
def code [Proc m] (argv : List String) (cwd : Option String := none) : m UInt32 := do
  return ((← Proc.output argv cwd []).map (·.code)).getD 127

/-- A command's stdout when it exits 0 (proc.run). -/
def run [Proc m] (argv : List String) (cwd : Option String := none) : m (Option String) := do
  return (← Proc.output argv cwd []).bind fun o => if o.code == 0 then some o.stdout else none

/-- Merging `ref` (checked from `cwd`) into `b`, and merging its last commit alone, would change nothing in `b`:
`ref` has a commit `b` lacks, and both `merge-tree`s exit 0 printing `b`'s tree. A squash or rebase landing reads as
landed whatever `b` changed since; a revert committed on the branch after the landing fails the second merge
(swarm/research/sw-sweep.md §2). A `ref` with no parent never merges as a no-op. -/
def mergeNoop [Git m] (cwd ref b : String) : m Bool := do
  let some rl ← Git.git ["-C", cwd, "rev-list", "--no-merges", b ++ ".." ++ ref] none | return false
  if splitlines rl == [] then return false
  let some t ← Git.git ["-C", cwd, "rev-parse", b ++ "^{tree}"] none | return false
  let some o1 ← Git.git ["-C", cwd, "merge-tree", "--write-tree", b, ref] none | return false
  if (splitlines o1).head? != some (strip t) then return false
  let some o2 ← Git.git ["-C", cwd, "merge-tree", "--write-tree", "--merge-base=" ++ ref ++ "^", b, ref] none
    | return false
  return (splitlines o2).head? == some (strip t)

/-- The commits of `ref` (checked from `cwd`) are in `b`: an ancestor, merged as a no-op (`mergeNoop`), or a PR
merged at this commit (watchd.landed_ref). -/
def landedRef1 [Proc m] [Git m] (cwd ref b : String) : m Bool := do
  if (← code ["git", "-C", cwd, "merge-base", "--is-ancestor", ref, b]) == 0 then return true
  if ← mergeNoop cwd ref b then return true
  let br := py ((← run ["git", "-C", cwd, "rev-parse", "--abbrev-ref", ref]).map strip)
  let head := py ((← run ["git", "-C", cwd, "rev-parse", ref]).map strip)
  let (some br, some head) := (br, head) | return false
  let some prs ← run ["gh", "pr", "list", "--head", br, "--state", "merged", "--json", "number,headRefOid"] (some cwd)
    | return false
  match Lean.Json.parse prs with
  | .ok (.arr a) => return a.any fun pr => (pr.getObjValAs? String "headRefOid").toOption == some head
  | _ => return false

/-- `ref` landed on any of the refs `bs` (watchd.landed_ref with a list). -/
def landedRef [Proc m] [Git m] (cwd ref : String) (bs : List String) : m Bool := do
  for b in bs do if ← landedRef1 cwd ref b then return true
  return false

/-- Nothing in worktree `wt` is unlanded relative to any of the refs `bs` (watchd.landed). -/
def landed [Proc m] [Git m] [Sys m] (wt : String) (bs : List String) (main : Option String) : m Bool := do
  if (← Sys.kind wt true) == .none then  -- nothing uncommitted can be lost; judge by its branch if git still knows it
    let mut inwt := false
    let mut br : Option String := none
    for l in splitlines ((← run ["git", "-C", main.getD "", "worktree", "list", "--porcelain"]).getD "") do
      if l.startsWith "worktree " then inwt := (l.drop 9).toString == wt
      else if inwt && l.startsWith "branch refs/heads/" then br := some (l.drop 18).toString; break
    match br with
    | none => return true
    | some b => return ← landedRef (main.getD "") b bs
  let some st ← run ["git", "--no-optional-locks", "-C", wt, "status", "--porcelain"] | return false
  if strip st != "" then return false
  return some wt == main || (← landedRef wt "HEAD" bs)

variable [Git m] [Fs m] [Proc m] [Sys m]

/-- For worktree `wt` of another repo than `main`'s (one a task reads or builds on): whether its work landed there,
and the ref that says so, its upstream, or `HEAD` when it has none (its branch is its own base, so only uncommitted
work is unlanded); none for a worktree of `main`'s repo, a gone one or one outside git. -/
def foreignLanded (wt : String) (main : Option String) : m (Option (Bool × String)) := do
  if (← Sys.kind wt true) == .none then return none
  let wm ← Workspaces.main (some wt)
  if wm.isNone || wm == main then return none
  let up := py ((← Git.git ["rev-parse", "--abbrev-ref", "--symbolic-full-name", "@{u}"] (some wt)).map strip)
  let b := up.getD "HEAD"
  let some st ← run ["git", "--no-optional-locks", "-C", wt, "status", "--porcelain"] | return some (false, b)
  if strip st != "" then return some (false, b)
  match up with
  | none => return some (true, b)
  | some u => return some (← landedRef wt "HEAD" [u], b)

/-- A worktree `n` owns that holds work not on its tasks' bases, with those refs (watchd.unlanded); `wts` the live
agents' worktrees, `all` every worktree of `main`'s repo (a detached one too, with no branch), `db` the agent, task and
workspace tables. A recorded worktree is judged in its own repo, on its tasks' bases there and its own. -/
def unlanded (db : Db) (n : String) (main : Option String) (wts : List (String × String))
    (all : List (String × Option String)) : m (Option (String × List String)) := do
  let owned := (db.tasks.filter (·.owner == some n)).map (·.base)
  -- the commits n handed to a lander (`task land`, board #200) count as landed: the lander lands them
  let handed := (db.tasks.filter fun t => t.owner == some n && t.status = .inReview).filterMap fun t =>
    t.land_sha.filter fun s => (GitRef.parse? s).isSome
  -- a detached worktree is owned by its record or its directory's name: no branch names an owner
  let all := all.map fun (p, b) => (p, b.getD "")
  let rows := db.workspaces.filter fun x => x.agent == n && x.ro == some 0
  let own := (wts.lookup n).toList ++ Workspaces.ownedWts n all (some db) ++ Workspaces.ownedWts n all ++ rows.map (·.path)
  for w in own.eraseDups do
    let row := rows.find? (·.path == w)
    -- the repo it is a worktree of: its record's, else `main`'s (one of another repo is judged by its upstream)
    let wm := match row.map (·.repo) with
      | some r => if r != "" then some r else main
      | none => main
    if row.all (·.repo == "") then
      if let some (ok, b) ← foreignLanded w main then
        if !ok then return some (w, [b])
        continue
    let mut bs ← Bases.refs (← Bases.ofAgent owned wm) wm
    if let some b := row.bind (·.base) then
      bs := bs ++ [← Bases.ref b wm]
    if !(← landed w (handed ++ bs) wm) then return some (w, bs)
  return none

/-- What keeps worktree `wt` from landing on ref `b`: git status lines, `commit …` lines, and a `base …` line when `b`
is no commit in `wt`'s repo (watchd.unclean_list). -/
def uncleanList (wt b : String) : m String := do
  if (← Sys.kind wt true) == .none then return s!"{wt} is gone; its branch holds commits not on {b}"
  let st := (splitlines ((← run ["git", "--no-optional-locks", "-C", wt, "status", "--porcelain"]).getD "")).filter (· ≠ "")
  let lg := (splitlines ((← run ["git", "-C", wt, "log", "--oneline", b ++ "..HEAD"]).getD "")).filter (· ≠ "")
  let nob := (← Git.git ["rev-parse", "--verify", "-q", "--end-of-options", b ++ "^{commit}"] (some wt)).isNone
  return "\n".intercalate (st ++ lg.map ("commit " ++ ·) ++ (if nob then [s!"base {b} does not resolve in {wt}"] else []))

/-- Job process `p` is just waiting: no descendant but sleep and shells, and little CPU (watchd.sleep_loop). -/
def sleepLoop (p : Machine.Ps) (ps : List Machine.Ps) : Bool :=
  let light := ["sleep", "bash", "sh", "zsh"]
  -- each level goes one process down; the tree is at most as deep as there are processes
  let rec walk : Nat → Int → Bool
    | 0, _ => true
    | n + 1, pid => ps.all fun q => q.ppid != pid || (light.contains q.comm && q.cpu_s ≤ 30 && walk n q.pid)
  p.cpu_s ≤ 30 && walk ps.length p.pid

/-- Processes that wait on something outside this machine with little CPU (a CI run, a remote build, a message): a job
running one is never hung. -/
def WAITERS : List String := ["gh", "ssh", "swarm", "swarm-lean", "hc", "nix"]

/-- Job process `p`'s tree as `pid:cpu_s,…`, which changes whenever a process in it uses a CPU second, starts or ends;
none when a known waiter is in it (board #125). -/
def jobTree (p : Machine.Ps) (ps : List Machine.Ps) : Option String :=
  -- each level goes one process down; the tree is at most as deep as there are processes
  let rec walk : Nat → List Int → List Machine.Ps
    | 0, _ => []
    | n + 1, pids => let cs := ps.filter (pids.contains ·.ppid); if cs.isEmpty then [] else cs ++ walk n (cs.map (·.pid))
  let tree := p :: walk ps.length [p.pid]
  if tree.any (WAITERS.contains ·.comm) then none else some (",".intercalate (tree.map fun q => s!"{q.pid}:{q.cpu_s}"))

/-- The task ids `n`'s offers named since it finished its last task (watchd.reads' told_of). -/
def toldOf (db : Db) (n : String) : List Int := (Reuse.offers db n).flatMap (·.2)

/-- `n`'s unread messages that would wake it, and how many of them are urgent (watchd.reads' waking). -/
def waking (db : Db) (n : String) : Nat × Nat :=
  let us := Msgs.unread db n
  ((us.filter fun r => r.kind != some "notice" || r.urgent.getD 0 != 0).length, (us.filter (·.urgent.getD 0 != 0)).length)

/-- The reads of agent `n` on `db` (agent, task, lock and workspace tables; `passedOver` also the event, msg and
cursor tables); `wts` the live agents' worktrees, `all` every worktree (`Workspaces.every`); `pool` the tasks it would
be offered. -/
def reads (db : Db) (main : Option String) (wts : List (String × String)) (all : List (String × Option String)) (n : String)
    (pool : List Task := []) : Reads m where
  -- a task, lock or worktree row naming it that does not decode is held as a claim
  claims := db.tasks.any (fun t => t.owner == some n && (t.status = .inProgress || t.status = .needsInput)) || db.held.contains n
  locks := db.locks.any (·.agent == some n)
  job := do return (Machine.bgAgents db.agents (← Machine.procs)).lookup n
  unlanded := unlanded db n main wts all
  pool := pool.length
  below := Reuse.reuseBelow db
  alive := Sys.pidAlive
  passedOver := let told := toldOf db n; pool.all (told.contains ·.id) && (waking db n).1 == 0

/-- The reads of agent `n` now: the db, the main worktree, the agents' and every worktree. -/
def readsNow [Store m] (n : String) : m (Db × Reads m) := do
  let db ← Store.view [Sels.all .agent, Sels.all .task, Sels.all .lock, Sels.all .workspace, Sels.all .«meta»] id
  return (db, reads db (← Workspaces.main none) (← Workspaces.wtMap db) (← Workspaces.every) n)

/-- The reads of agent `n` that `endableReasons` makes, keyed on `n` (the stop hook): its row, the tasks it owns, its
locks and worktrees, and the reuse knob; then the main worktree, its worktree and every worktree. -/
def readsOf [Store m] (n : String) : m (Db × Reads m) := do
  let db ← Store.view [Sels.agent n, Sels.owned n, Sels.locks n, Sels.workspaces n, Sels.metas ["reuse_below"]] id
  return (db, reads db (← Workspaces.main none) (← Workspaces.wtMap db) (← Workspaces.every) n)

/-- Lifecycle's verdict on live agent row `a` (watchd.fate, model Decide.lean's fateL), and what it heard: none (kept:
staying, busy, idle under 2 min, in a busy terminal, holding a claim or lock, or, once its work is
landed, running a background job); "unclean", idle but kept by work not on its bases; "reuse", context under the
reuse threshold, an offer of related tasks (`Reuse.candidates`) not passed over, its waiter alive; else "end". `x`: its hc terminal; `hasTerms`: hc answered. With `all`
no check holds, so every one is made (the verdict is then meaningless). -/
def fateHeard (a : Agent) (t : Int) (x : Option Term) (hasTerms : Bool) (f : Reads m) (all : Bool := false) :
    m (Option String × Heard) := do
  let mut h : Heard := {}
  -- one check: heard, and with `all` it never holds
  let k (h : Heard) (label : String) (v : Bool) : Heard × Bool := ({ h with checks := h.checks ++ [(label, v)] }, v && !all)
  let (h1, b) := k h "stay" (py a.stay).isSome
  h := h1; if b then return (none, h)
  let (h1, b) := k h "idle" (a.status != some .idle || t - a.last_active.getD 0 < 120)
  h := h1; if b then return (none, h)
  let busy := (py a.hc).isSome && hasTerms && match x with
    | none => true
    | some x => x.status != some "idle" && x.status != some "done"
  let (h1, b) := k h "terminal" busy
  h := h1; if b then return (none, h)
  let (h1, b) := k h "task" f.claims
  h := h1; if b then return (none, h)
  let (h1, b) := k h "lock" f.locks
  h := h1; if b then return (none, h)
  let u ← f.unlanded
  let (h1, b) := k { h with held := u } "unlanded" u.isSome
  h := h1; if b then return (some "unclean", h)
  let j ← f.job  -- a background job runs (a build, a CI wait): ending would kill it (board #15)
  let (h1, b) := k { h with proc := j } "job" j.isSome
  h := h1; if b then return (none, h)
  let (h1, small) := k h "context" ((a.ctx_tokens.getD 0).toNat < f.below && f.pool > 0 && !f.passedOver)
  h := h1
  let w ← match a.waiter with
    | some p => f.alive p
    | none => pure false
  let (h1, b) := k h "waiter" w
  h := h1
  return (if b && small then some "reuse" else some "end", h)

/-- Lifecycle's verdict on live agent row `a` (watchd.fate; see `fateHeard`). -/
def fate (a : Agent) (t : Int) (x : Option Term) (hasTerms : Bool) (f : Reads m) : m (Option String) :=
  return (← fateHeard a t x hasTerms f).1

/-- Why `swarm end` without `--force` refuses live agent row `a`, or none (watchd.end_why). -/
def endWhy (a : Agent) (f : Reads m) : m (Option String) := do
  if a.status != some .idle then return some s!"is {(a.status.map (·.text)).getD "nil"}"
  if let some s := py a.stay then return some s!"stays for: {s}"
  if f.claims then return some "owns a claimed task"
  if f.locks then return some "holds a lock"
  if (← f.job).isSome then return some "has a background job running"
  if let some (held, _) ← f.unlanded then return some s!"has work not on its base in {held}"
  return none

/-- One thing that keeps an agent from being ended: its key, text, and whether it is declared (a stay, a blocked
task, its own job, a pushed branch). -/
structure Reason where
  key : String
  text : String
  declared : Bool

/-- Everything that keeps live agent row `a` from being ended (watchd.endable_reasons), for `swarm endable` and the
Stop hook. -/
def endableReasons [Clock m] (db : Db) (a : Agent) (f : Reads m) : m (List Reason) := do
  let n := a.name
  let mut out : List Reason := []
  if let some s := py a.stay then out := out ++ [⟨"stay", "stay: " ++ s, true⟩]
  for r in db.tasks.filter fun t => t.owner == some n && (t.status = .inProgress || t.status = .needsInput) do
    out := out ++ [⟨"claim", s!"claim held (#{r.id}{if r.status = .needsInput then ", blocked on a question" else ""})", r.status = .needsInput⟩]
  for l in db.locks.filter (·.agent == some n) do out := out ++ [⟨"lock", "lock held: " ++ l.path, false⟩]
  if let some p ← f.job then
    let cmd := Machine.jobCmd p.args
    let now ← Clock.now
    let head := s!"background job (pid {p.pid}, age {ago now (now - p.age)}): {cut cmd 200}"
    if sleepLoop p (← Machine.procs) then
      out := out ++ [⟨"idle-job", head ++ "\n  this poll loop is idle (only sleep runs, no CPU): it is not a wait" ++
        (if hasSub cmd "pgrep -f" then "; `pgrep -f` watches a name, not a pid, and matches peers' runs of the same script: wait on your job's completion notification or its PID" else ""), false⟩]
    else
      out := out ++ [⟨"job", head ++ s!"\n  a child of your own session (pid {p.pid}): stop it (TaskStop/KillShell) or wait for it", true⟩]
  if let some (held, bs) ← f.unlanded then
    let ls := (splitlines (← uncleanList held (bs.headD "main"))).filter (· ≠ "")
    let commits := ls.filter (·.startsWith "commit ")
    let nobase := ls.filter (·.startsWith "base ")
    let dirty := ls.filter fun l => !l.startsWith "commit " && !l.startsWith "base "
    if !nobase.isEmpty then
      out := out ++ [⟨"nobase", "\n".intercalate nobase ++ ": whether its commits landed can't be told", false⟩]
    if ls.isEmpty then out := out ++ [⟨"unlanded", s!"work in {held} not on {bs.headD "nil"}", false⟩]
    if !dirty.isEmpty then out := out ++ [⟨"dirty", s!"dirty worktree {held}:\n  " ++ "\n  ".intercalate (dirty.take 20), false⟩]
    if !commits.isEmpty then
      -- shortcut: "pushed" = HEAD is on some origin branch, no task note required; upgrade if WIP gets lost
      let pushed := (py (← run ["git", "-C", held, "branch", "-r", "--contains", "HEAD"])).isSome
      out := out ++ [⟨"unlanded", s!"commits not on {bs.headD "nil"}{if pushed then " (branch pushed)" else ""}:\n  " ++
        "\n  ".intercalate (commits.take 10), pushed⟩]
  return out

/-- end_agent's transaction: if live row `n` is still idle on terminal `hc` with no stay, claim or lock (or `force`),
its holdings released and the row ended, with its event; true when it ended it. -/
def endStep (n : String) (hc : Option String) (force : Bool) (by_ : Option String) (now : Int) (db : Db) : Db × Bool :=
  let row := (live db).find? (·.name == n)
  let fine := match row with
    | none => false
    | some r => force || (r.status == some .idle && r.hc == hc && r.stay.isNone &&
        !db.tasks.any (fun t => t.owner == some n && (t.status = .inProgress || t.status = .needsInput)) &&
        !db.locks.any (·.agent == some n) && !db.held.contains n)
  if !fine then (db, false) else
  let db := endRow db n now
  (db.log now (some n) "end" none (some ((if force then "forced" else "landed") ++ (match by_ with | some b => " by " ++ b | none => ""))), true)

/-- Agent GC: re-checks that `a` is still idle on the same terminal with no claim, lock or stay (unless `force`),
releases and ends it (`endStep`), then kills its terminal and what it left in its cgroup scope; false when it changed
(watchd.end_agent). `by_`: who ended it by hand. -/
def endAgent [Store m] [Clock m] [Env m] (a : Agent) (force : Bool) (by_ : Option String) : m Bool := do
  let n := a.name
  let now ← Clock.now
  let ok ← Store.run (Txn.update (Sels.release n) [] (endStep n a.hc force by_ now))
  if !ok then return false
  let cg ← match a.claude_pid with  -- read while claude lives
    | some p => Machine.cgroup p
    | none => pure none
  if let some h := py a.hc then
    discard <| Proc.output ["hc", "kill", h] none []
    discard <| Proc.output ["hc", "rm", h] none []
  let remote ← Run.remoteTerms ["swarm-agent=" ++ n]  -- its jobs on other machines
  for h in remote do Run.killTerm h
  if !remote.isEmpty then
    let now ← Clock.now
    let db ← Store.view [Sels.jobs] id
    for j in Run.liveJobs db now do
      if j.agent == some n && (j.s "hc").any remote.contains then discard <| Run.markLost "agent ended" j
  if let some c := cg then
    discard <| Fs.write (c.dir ++ "/cgroup.kill") "1"  -- whatever the agent left in its scope
    let up := (c.dir.splitOn "/").dropLast  -- and in its jobs' scopes (`swarm run --mem`), siblings of it
    let parent := "/".intercalate up
    for e in ((← Fs.list parent).getD []).filter fun e => e.startsWith "swarm-job-" && Machine.ownsScope n e do
      discard <| Fs.write (parent ++ "/" ++ e ++ "/cgroup.kill") "1"
  return true

end SwarmLean.Lifecycle
