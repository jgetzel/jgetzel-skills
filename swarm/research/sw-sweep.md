# sw-sweep: which worktrees watchd's sweep may remove, and what "landed" means

Board #2437, 2026-12-04. Reported by hpl-comms. On the laptop it removed 116 stale high-perf-lean worktrees by hand. On
the desktop it freed run copies, taking free disk from 6.8 GB to 26 GB. The sweep had removed none of them. This
records the decisions; the build is split into #2518-#2523 (§5).

## 0. What the code does today, and what was found

- The sweep (`Watchd.sweep`, Lib/Watchd.lean:300) removes a worktree that is listed, is not the main checkout, has no
  live agent's `wt`/`cwd` and no process inside, is clean (`status --porcelain`, untracked files included),
  has been untouched for `SWEEP_IDLE` (30 min) and is `Lifecycle.landed` on the protected bases. Then it deletes
  the branch (`branch -d`, else `update-ref -d` guarded by the HEAD it checked). watchd's tick passes
  `made = madeHere` (Lib/Watchd.lean:917), so it sees only worktrees with a `workspace` row. `swarm worktrees prune
  [--apply] [--dir]` (Cmd/Watchd.lean:883) runs the same gate on any worktree under `--dir` (default
  `<main>/.worktrees`).
- high-perf-lean on 2026-12-04 had 19 Claude Code subagent worktrees, `<main>/.claude/worktrees/agent-<id>`, and none
  had a row. Every one's `~/.claude/projects/*/*/subagents/agent-<id>.meta.json` says `"finished": true`.
  Two are git-locked as `claude agent agent-<id> (pid 1557497 start 108740017)`. That pid is the live parent session,
  hpl-arch2, and `start` is its `/proc/<pid>/stat` field 22. The other 17 finished subagents of the same live parent
  are unlocked. So a lock outlives its subagent sometimes, and an unlocked one may still be read by a live parent.
  The design accepts that: removing it keeps its branch, so the parent can still merge or check it out.
- There are also tool and hand-made worktrees with no row: `lang-bench/.work/hpl-<sha>` (detached, made and reused
  by lang-bench/tools/hpl-at.sh:9), `~/.cache/hpl-comms/<n>/basetree` (detached) and `landtree`, and
  `high-perf-lean-hpl-boot-2391`, which an agent made with `git worktree add` (#2521).
- `landedRef1` (Lib/Lifecycle.lean:29) takes a squash or rebase landing as `git diff --quiet ref b -- <files the
  branch changed>`. That compares with today's base, so the branch reads as unlanded once main edits those files again.
- Run copies (`~/.cache/swarm-run/<repo>/<worktree basename>`, made only on a remote machine, by `runRemote`; a
  local job runs in the worktree) are freed only by `Run.cleanRemote` when the sweep removes their worktree. A failed
  rm is never retried. (The reported "skips local jobs" is no gap: a local job runs in the worktree and makes no copy,
  Cmd/Run.lean:529.) The laptop's 58 GB of linn-studio copies date from 2026-11-08/09, before one db per machine.
  No db has their job-starts, so nothing will ever free them. A copy is keyed by the worktree's basename, so two
  worktrees (or two submitting machines) with the same basename share one.

## 1. Which worktrees the sweep may remove

Three classes, by who made the worktree:

| class | how it is known | owner ended when | unlanded work |
|---|---|---|---|
| A. swarm's | a `workspace` row (ro = 0) | every agent with a row for the path has ended | removed; branch kept (§4) |
| B. Claude Code subagent's | path is `<main>/.claude/worktrees/agent-<id>` | no live lock (below) | removed; branch kept (§4) |
| C. any other (by hand, by a tool) | neither | never known | never; `swarm worktrees prune` by hand only |

watchd sweeps A and B (#2522 adds B). It never sweeps C. Every class keeps today's gates: listed, not the main
checkout, no live agent's `wt`/`cwd`, no process's cwd inside, clean, idle past `SWEEP_IDLE`.

**Locks (#2519).** A worktree with `<gitdir>/locked` is kept and reported as "locked". `git worktree remove`
refuses it anyway, and today `prune` wrongly says "would remove". One exception: a stale Claude Code lock, whose text
is `claude agent <name> (pid P start S)` and where P is not alive or its stat field 22 is not S (pid reuse). The sweep
unlocks it, then judges the worktree like any other. If the lock text or the stat can't be read, the worktree is kept.

**Why C is out.**
- Its owner is unknown, so "ended" can't be judged.
- A tool's reusable worktree is detached at a main commit, so it always reads as landed. The reporter's "every worktree"
  would delete lang-bench's `.work/hpl-<sha>` build caches 30 min after each use.
- A human's own worktree can hold ignored files that exist nowhere else.

C stays the rule "one made by hand is never touched"; `swarm worktrees prune --dir <dir>` removes landed ones on
request.

**How a tool keeps one it reuses.**
- Nothing is needed against watchd: its worktrees are class C.
- To be safe from a `prune` by hand too, the tool locks its worktree: `git worktree add --lock --reason "<tool>:
  reused cache" …` (or `git worktree lock`). Every class and `prune` honour that after #2519.
- lang-bench's hpl-at.sh and hpl-comms's basetree are the hpl swarm's to change. lsql-comms is told.

**Ended owner, unlanded work.** A clean, idle worktree of an ended owner is removed even when its commits are not on a
base. The commits are not lost: `git worktree remove` keeps the branch, the sweep does not delete an unlanded branch,
and a detached HEAD no ref reaches gets an archive ref first (§4).
- The worktree's ignored files go with it. That is no new loss: every landed worktree swept today (1651 sweep events)
  lost its ignored files the same way, and no one reported a loss.
- Ignored files are build outputs (`.lake`, `target`) by convention. Agents keep notes in their scratchpad or a
  commit, and the doc says so.
- A gate on `git status --ignored` was rejected: every Lean or cargo worktree has gigabytes of ignored build output,
  so it would keep all of them.
- Class C is excluded instead, because that is where irreplaceable ignored files live.

**A successor.** A task reopened or sent back after its agent ended goes to a new agent, which `swarm spawn`
gives a fresh worktree (no code hands it the old one: `Workspaces.usedOf` and Db/Reuse.lean name agents, not
worktrees). So removing the ended agent's worktree takes nothing from the successor; its branch stays for it to read.

**Branch deletion.** Only for a landed removal.
- Class A: as today.
- Class B: only the branch `worktree-agent-<id>` of the same `<id>`. A subagent's renamed branch (`m1-split`) may be
  checked out elsewhere and is kept.

## 2. What "landed" means (#2520)

The requirement: a squash landing reads as landed after main edits the same files again, and a branch commit made
after the landing reads as unlanded.

Candidates:
- **The recorded landing.** Rejected as the test. `task.land_sha` is set on 26 of 1351 completed tasks.
  `task.evidence` holds a sha on 1088, but it is free text and names the landed commit on main, not the branch tip it
  came from. Classes B and C have no task at all.
  The exact record that exists already stays: gh's merged PR whose `headRefOid` is HEAD.
- **Whole branch: `git merge-tree --write-tree <base> HEAD` yields `<base>^{tree}`** (the reporter's test). It is
  safe against main's later edits, but it misses the second half of the requirement. A revert committed on the branch
  after the landing takes a hunk back to the merge base, and the three-way merge then keeps main's side.
- **Every commit** (`merge-tree --merge-base=c^ <base> c` for each `c`). Rejected: a branch that changes a line
  and later changes it again (most multi-commit branches) conflicts on the first commit.
- **Whole branch and its last commit (adopted).** Both `git merge-tree --write-tree <base> HEAD` and
  `git merge-tree --write-tree --merge-base=HEAD^ <base> HEAD` exit 0 and print `<base>^{tree}`.

Measured in a scratch repo (git 2.56), every cell run. The branch changes lines of `f`, main squash-lands it, then main edits another
line of the same file.

| case | whole | last commit | every commit | adopted (whole ∧ last) |
|---|---|---|---|---|
| squash-landed, then main edits the same file elsewhere | landed | landed | landed | landed |
| the branch refines its own line (5→5a, then 5a→5b), squash-landed | landed | landed | **unlanded** | landed |
| a debug line added then removed on the branch, squash-landed | landed | landed | **unlanded** | landed |
| the branch reverts one of its commits after the landing | **landed** | unlanded | unlanded | unlanded |
| the branch reverts both after the landing | **landed** | unlanded | unlanded | unlanded |
| a partial revert, then a commit main also has | **landed** | **landed** | unlanded | **landed** |
| a new commit after the landing | unlanded | unlanded | unlanded | unlanded |

The adopted test's one known miss is the sixth row: a revert after the landing followed by a commit whose change main
already has. Only a recorded branch tip at landing time would catch it, and that record exists only for PR landings
(gh's `headRefOid`, which the gh check already uses).

On real branches (2026-12-04, against `origin/main` in a `git clone --shared`), counting the branches that are not
ancestors of main and that each test reads as landed:

| repo | branches | ancestors | today's files-diff | whole | adopted | every commit |
|---|---|---|---|---|---|---|
| jgetzel-skills | 29 | 13 | 2 | 3 | 3 | 3 |
| high-perf-lean | 80 | 8 | 4 | 9 | 9 | 4 |

What still reads as unlanded:
- main edits lines next to the branch's (merge-tree conflicts);
- main reverts the landing.

A false "unlanded" is not free. `landedRef1` also decides whether watchd ends an agent (`landed`, `unlanded`), so
a stricter test keeps an agent alive, and with it its class-A worktree. A false "landed" would delete a branch. The
adopted test is the strictest one that still passes the common squash-landed shapes. It applies everywhere:
`landedRef1` also feeds `landed`, `unlanded`, `foreignLanded`, `swarm end` and endable.

## 3. Run copies, and the reporter's "cap ~/.cache/swarm-run per machine" (#2518)

**Decision: piece (a) with an idle backstop, and no size cap.**

- **Who removes a copy.**
  - Each copy records its origin (`origin` = submitter host and worktree path), written by `swarm run` at each sync.
  - The submitter's watchd removes a copy whose worktree is gone and that no live job uses. It runs on every connected
    machine through `hc exec` with a guarded rm, which refuses when the origin names someone else or a process is
    inside. It retries hourly until a remote-clean ok follows the newest job-start.
  - Each machine's own watchd removes its local copies whose origin is itself and whose worktree is gone.
- **The idle backstop.** Each machine's watchd also removes a copy with no origin file and no process inside that
  has gone unused for 14 days (by its newest `jobs/<id>`). This frees what no db remembers, such as the 58 GB from
  2026-11-08. A copy with an origin is never removed for age: its submitter judges it. That keeps to the task's
  rule, "only copies no live job or worktree uses".
  - The one exception: a copy made before #2518 shipped, of a worktree that still exists, that no job has used for
    14 days. Its next `swarm run` pays one cold sync.
  - A marked copy whose submitter never comes back stays until someone removes it by hand.
- **Why no size cap.**
  - A cap may only evict copies no live job or worktree uses. After (a) and the backstop, those are already gone, so
    what a cap could still evict is the copies of live worktrees.
  - The desktop's 63 GB (#2326) was exactly that: live agents' copies at 2-7 GB each.
  - Evicting one costs the agent a cold Lake build (minutes to tens of minutes on hpl) on its next `swarm run`, and a
    tight cap churns evict-rebuild across agents.
  - Free disk is a machine signal for staffing (`swarm machine`), not a reason to delete live caches.

## 4. A detached worktree whose commits no ref reaches (#2523)

Before removing any detached worktree, landed or not, the sweep checks `git for-each-ref --contains <head>`. If that prints nothing, it
writes `refs/archive/sweep/<worktree basename>-<head sha12>` with `git update-ref <ref> <head> ''` (create only). A
failed write keeps the worktree. The ref keeps the commits from gc and out of `git branch`; `git log
refs/archive/sweep/…` finds them. hpl-comms's manual `refs/archive/<dir>/<name>` is the same idea, under its own
prefix. A branch worktree needs no archive ref: its branch stays.

## 5. The build

| task | what | after |
|---|---|---|
| #2518 | run copies: origin file, submitter pass with retry, holding machine's pass with the 14-day backstop; cleanRemote leaves the sweep | — |
| #2519 | locks: kept and reported; a stale Claude Code lock unlocked | — |
| #2520 | landed: per-commit merge-tree in landedRef1, MergeNoopReach replaces SameContentReach | — |
| #2522 | the sweep covers class B (`.claude/worktrees/agent-*`) | #2519 |
| #2523 | an ended owner's unlanded worktree removed: branch kept, detached HEAD archived | #2519, #2522 |
| #2521 | (Proposed) an agent's own `git worktree add` gets a row | — |

**The spec, in this commit.**
- `Spec/Code.lean`'s `Gate` (and `Challenge.lean`'s copy) gains `unlocked`, and `landed` becomes `kept`:
  landed or an ended owner (`OwnerEnded`), and in both cases HEAD stays reachable (`HeadKept`: on a branch, reached
  by a ref, or archived) (§1, §4).
- `Spec/Machine.lean` gains `statStart`, `StaleLock` and `Unlocked`.
- `Assumptions.lean` gains `MergeNoopReach`. `SameContentReach` stays until #2520 replaces the check it
  describes.
- The spec was ahead of the code until #2519, #2520 and #2523 landed (#2523: `Watchd.ownerEnded`, `archiveRef`).
- The proofs (Sweep, Keep, Trust) are out of the build and broken already (#1854); this adds to that. `Keep`'s
  statement (a commit is lost only below a landed removed HEAD) still holds for the unlanded arm, by the branch or the
  archive ref.
