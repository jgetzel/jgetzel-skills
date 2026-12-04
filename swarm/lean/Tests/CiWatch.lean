import SwarmLean.Lib.Ci

/-! ci_spec.lua's asserts on watchd's CI steps (pr_ci, ci_poll, ci_check, pr_watch), run as the pure steps with what
the spec's fake gh answers; the gh call counts are the gates' answers. -/

open SwarmLean Ci Lean

/-- A JSON list literal. -/
def js (s : String) : List Json := Json.items ((SwarmLean.Json.decode s).getD .null)

/-- The test's clock. -/
def T0 : Int := 1800000000

/-- A db with live agent a and done task 1 for PR #7, and a red then a green run (the spec's pr_ci setup). -/
def prDb : Db :=
  { agents := [{ name := "a", started := some 1 }],
    tasks := [{ id := 1, title := some "t1", state := .completed (some "a") none none, evidence := some "PR #7 merged",
                done_at := some T0, first_claimed_at := some 1 }],
    cis := [{ id := 1, sha := some "red", status := some (RunStatus.ofText "completed"), conclusion := some (Conclusion.ofText "failure"),
              created := some "2026-11-08T10:00:05Z", updated := some "2026-11-08T10:02:00Z" },
            { id := 2, sha := some "fix", status := some (RunStatus.ofText "completed"), conclusion := some (Conclusion.ofText "success"),
              created := some "2026-11-08T10:05:00Z", updated := some "2026-11-08T10:08:00Z" }],
    taskNext := 2 }

-- pr_ci: the PR, its main run's conclusion and the green after it; the PR list at most every 10 minutes
#guard (prCiGate T0 prDb).2 && !(prCiGate (T0 + 60) (prCiGate T0 prDb).1).2
#guard
  let t := ((prCiApply T0 (js "[{\"number\":7,\"mergedAt\":\"2026-11-08T10:00:00Z\",\"mergeCommit\":{\"oid\":\"red\"},\"headRefName\":\"a/x\"}]") prDb).find 1).get!
  t.pr == some 7 && t.ci_conclusion == some (Conclusion.ofText "failure") && t.ci_green_at.get! - t.merged_at.get! == 480
-- merged while its main run is still going: filled in once the run completes
def pr8 : List Json := js "[{\"number\":8,\"mergedAt\":\"2026-11-08T11:00:00Z\",\"mergeCommit\":{\"oid\":\"m8\"},\"headRefName\":\"a/y\"}]"
def db8 : Db := { prDb with
  tasks := prDb.tasks ++ [{ id := 2, title := some "t2", state := .completed (some "a") none none, evidence := some "PR #8 merged", done_at := some T0, first_claimed_at := some 1 }],
  cis := prDb.cis ++ [{ id := 3, sha := some "m8", status := some (RunStatus.ofText "in_progress"), created := some "2026-11-08T11:00:05Z", updated := some "2026-11-08T11:00:05Z" }] }
#guard let t := ((prCiApply T0 pr8 db8).find 2).get!; t.pr == some 8 && t.merged_at.isSome && t.ci_conclusion.isNone
#guard
  let db := prCiApply T0 pr8 db8
  let db := { db with cis := db.cis.map fun c => if c.id == 3 then { c with status := some (RunStatus.ofText "completed"), conclusion := some (Conclusion.ofText "success"), updated := some "2026-11-08T11:04:00Z" } else c }
  let t := ((prCiApply T0 pr8 db).find 2).get!
  t.ci_conclusion == some (Conclusion.ofText "success") && t.ci_green_at.get! - t.merged_at.get! == 240

-- ci_poll: a request for the runs, then the red run's jobs; none within the minute; a refusal keeps the table
def run1 : List Json := js "[{\"databaseId\":1,\"headSha\":\"a1\",\"status\":\"completed\",\"conclusion\":\"failure\",\"url\":\"u1\",\"createdAt\":\"2026-11-08T10:00:00Z\",\"updatedAt\":\"2026-11-08T10:03:00Z\",\"event\":\"push\"}]"
#guard (ciPollGate T0 false 60 {}).2 && !(ciPollGate (T0 + 30) false 60 (ciPollGate T0 false 60 {}).1).2
#guard (ciPollApply T0 (some run1) none {}).2 == [1]
#guard
  let db := (ciPollApply T0 (some run1) none {}).1
  let db := (ciPollApply T0 none none db).1
  db.cis.length == 1 && (db.getMeta "ci_error").isSome && !(ciPollGate (T0 + 100) false 60 db).2

-- ci_check: one red task naming the live suspect, a later red joins it, green closes it and tells the fixer
def RED : String := "0123456789abcdef"
def redRun (id : Nat) (concl : Option Conclusion) (at_ : String) (status := RunStatus.completed) (url := "u") : _root_.SwarmLean.Ci :=
  { id, sha := some RED, status := some status, conclusion := concl, url := some url, created := some at_ }
def chkDb : Db := { agents := [{ name := "a", started := some 1 }], cis := [redRun 9 (some (Conclusion.ofText "failure")) "2026-11-08T10:05:00Z" (url := "http://ci/9")] }
/-- ci_check as watchd runs it, with the authors git log names. -/
def check (db : Db) (names : List String := ["a", "gone"]) (ids : Option (List Int) := none) : Db :=
  match ciCheckFirst T0 ids db with
  | (db, some r) => ciCheckApply T0 ids (some "comms") r "-20 x" names "" db
  | (db, none) => db
-- F5: the first transaction leaves a new red run's `ci-red` event to the second, which commits it with the task
#guard (ciCheckFirst T0 none chkDb).1.events.isEmpty
#guard authors "x\n\nSwarm-Agent: gone\n\x1e\ny\n\nSwarm-Agent: a\n\x1e\n" == ["a", "gone"]
def c1 : Db := check (check chkDb)
#guard (c1.tasks.filter (likePrefix ·.title.get! "main red:")).length == 1
#guard
  let m := c1.msgs.filter (·.kind == some "system")
  m.length == 1 && m.head!.dest == some "a" && hasSub m.head!.body.get! "http://ci/9" && hasSub m.head!.body.get! "swarm task claim 1"
def c2 : Db := check { c1 with cis := c1.cis ++ [redRun 10 (some (Conclusion.ofText "failure")) "2026-11-08T10:10:00Z"] }
#guard c2.tasks.length == 1 && hasSub (c2.find 1).get!.body.get! "Later red: run 10"
def c3 : Db := check { (c2.set 1 fun t => { t with state := .inProgress "a" (T0 + 100000) }) with
  cis := c2.cis.map fun c => if c.id == 10 then { c with status := some (RunStatus.ofText "in_progress"), conclusion := none } else c }
#guard (c3.find 1).get!.status = .inProgress
def c4 : Db := check { c3 with cis := c3.cis ++ [redRun 11 (some (Conclusion.ofText "success")) "2026-11-08T10:20:00Z"] }
#guard let t := (c4.find 1).get!; t.status = .completed && t.evidence == some ("green run 11 at " ++ (RED.take 7).toString)
#guard hasSub (c4.msgs.filter (·.dest == some "a")).getLast!.body.get! "is done; stop fixing it"
-- no live suspect: comms hears
def c5 : Db := check { c4 with agents := c4.agents.map ({ · with ended := some 1 }), events := c4.events.filter (·.kind != some "ci-red"), cis := [redRun 9 (some (Conclusion.ofText "failure")) "2026-11-08T10:05:00Z"] }
#guard (c5.msgs.filter (·.dest == some "comms")).length == 1
-- board #136: repo A's checks see only A's tasks (ids): B's open red task #1 neither takes A's red run nor closes on
-- A's green one
def bRed : Db := { chkDb with tasks := [{ id := 1, title := some "main red: run 5", body := some "b", state := .ready none }], taskNext := 2 }
def a1 : Db := check bRed (ids := some [])
#guard (a1.find 1).get!.body == some "b" && (a1.tasks.filter fun t => t.title.any (·.startsWith "main red: run 9")).length == 1
def a2 : Db := check { a1 with cis := a1.cis ++ [redRun 11 (some (Conclusion.ofText "success")) "2026-11-08T10:20:00Z"] } (ids := some [2])
#guard (a2.find 1).get!.status = .ready && (a2.find 2).get!.status = .completed

-- a scheduled (or other) workflow's green run on the red sha is not main's CI: the red task stays and ci reads red
def wfRun (id : Nat) (concl event wf at_ : String) : String :=
  s!"\{\"databaseId\":{id},\"headSha\":\"{RED}\",\"status\":\"completed\",\"conclusion\":\"{concl}\",\"url\":\"u\",\"createdAt\":\"{at_}\",\"updatedAt\":\"{at_}\",\"event\":\"{event}\",\"workflow\":\"{wf}\",\"path\":\".github/workflows/{wf}.yml\"}"
def wfDb : Db := check (ciPollApply T0 (some (js s!"[{wfRun 22 "success" "push" "deploy" "2026-11-08T11:02:00Z"},{wfRun 21 "success" "schedule" "ci" "2026-11-08T11:01:00Z"},{wfRun 20 "failure" "push" "ci" "2026-11-08T11:00:00Z"}]"))
  (some "ci.yml") { cis := [{ id := 5, sha := some "old", status := some (RunStatus.ofText "completed"), conclusion := some (Conclusion.ofText "success"), created := some "2026-11-08T09:00:00Z" }] }).1
#guard wfDb.cis.map (fun c => (c.id, c.workflow)) == [(20, some "ci")]
#guard (wfDb.tasks.filter fun t => (t.title.get!).startsWith "main red: run 20" && t.status = .ready).length == 1
instance : Git Id := ⟨fun _ _ => none⟩
#guard (Id.run (ciFor wfDb.cis RED none)).1 == "failure"
-- a sha's own finished run beats a later pending one; a later finished run stands for a cancelled sha
def batch (own : String) : List _root_.SwarmLean.Ci :=
  [{ id := 1, sha := some "a", status := some (RunStatus.ofText "completed"), conclusion := some (Conclusion.ofText own), created := some "2026-11-08T10:00:00Z" },
   { id := 2, sha := some "b", status := some (RunStatus.ofText "in_progress"), created := some "2026-11-08T10:05:00Z" }]
@[instance_reducible] def allAncestors : Git Id := ⟨fun _ _ => some ""⟩
#guard (letI := allAncestors; Id.run (ciFor (batch "failure") "a" none)) matches ("failure", some { id := 1, .. })
#guard (letI := allAncestors; Id.run (ciFor (batch "cancelled") "a" none)) matches ("pending", some { id := 2, .. })
#guard (letI := allAncestors; Id.run (ciFor ({ (batch "failure")[1]! with status := some (RunStatus.ofText "completed"), conclusion := some (Conclusion.ofText "success") } :: batch "cancelled") "a" none)) matches ("success", some { id := 2, .. })

-- pr_watch: no gh call while no live agent holds a claim; then one a minute, matched by <owner>/<task> into the base
def okRollup : String := "[{\"status\":\"COMPLETED\",\"conclusion\":\"SUCCESS\",\"name\":\"ci\"}]"
def prs3 : List Json := js s!"[\{\"number\":30,\"headRefName\":\"a/9\",\"headRefOid\":\"h9\",\"baseRefName\":\"main\",\"state\":\"OPEN\",\"statusCheckRollup\":{okRollup}},
  \{\"number\":31,\"headRefName\":\"b/9\",\"headRefOid\":\"hb\",\"baseRefName\":\"main\",\"state\":\"OPEN\",\"statusCheckRollup\":{okRollup}},
  \{\"number\":32,\"headRefName\":\"a/9\",\"headRefOid\":\"h0\",\"baseRefName\":\"main\",\"state\":\"MERGED\",\"mergedAt\":\"2000-01-01T00:00:00Z\",\"statusCheckRollup\":{okRollup}}]"
#guard (prWatchGate T0 { agents := [{ name := "a", ended := some 1 }] }).2.isNone
def w0 : Db := { agents := [{ name := "a" }], tasks := [{ id := 9, title := some "t9", state := .inProgress "a" (T0 + 100000), first_claimed_at := some (T0 - 60) }], taskNext := 10 }
/-- One pr_watch tick on db with gh's PR list, as prWatch runs it (base main). -/
def watch (db : Db) (prs : List Json) (gated : Bool) (now := T0) : Db :=
  match prWatchGate now db with
  | (db, some hs) => hs.foldl (fun db (t, brs) => match pickPr prs brs "main" (t.first_claimed_at.getD 0) with
      | some pr => prWatchApply now gated t pr db
      | none => db) db
  | (db, none) => db
def w1 : Db := watch (watch w0 prs3 true) prs3 true
#guard (prWatchGate T0 w0).2.isSome && (prWatchGate (T0 + 1) (prWatchGate T0 w0).1).2.isNone
#guard
  let m := w1.msgs.filter (·.dest == some "a")
  m.length == 1 && m.head!.urgent == some 1 && hasSub m.head!.body.get! "PR #30's checks are green"
-- told once per head and verdict
def w2 : Db := watch w1 prs3 true (now := T0 + 120)
#guard (w2.msgs.filter (·.dest == some "a")).length == 1 && (w2.find 9).get!.status = .inProgress
-- merged: done with the merge sha, in any flow
def w3 : Db := watch w2 (js s!"[\{\"number\":30,\"headRefName\":\"a/9\",\"headRefOid\":\"h9\",\"baseRefName\":\"main\",\"state\":\"MERGED\",\"mergedAt\":\"2030-01-01T00:00:00Z\",\"mergeCommit\":\{\"oid\":\"abcdef123\"},\"statusCheckRollup\":{okRollup}}]") false (now := T0 + 240)
#guard let t := (w3.find 9).get!; t.status = .completed && t.evidence == some "PR #30 merged as abcdef1" && t.pr == some 30
#guard (w3.msgs.filter fun m => m.dest == some "a" && m.urgent == some 1).length == 2
-- not pr-gated: green checks wake no one
def w4 : Db := watch { w3 with tasks := w3.tasks ++ [{ id := 10, title := some "t10", state := .inProgress "a" (T0 + 100000), first_claimed_at := some (T0 - 60) }] }
  (js s!"[\{\"number\":40,\"headRefName\":\"a/10\",\"headRefOid\":\"h10\",\"baseRefName\":\"main\",\"state\":\"OPEN\",\"statusCheckRollup\":{okRollup}}]") false (now := T0 + 360)
#guard (w4.msgs.filter (·.dest == some "a")).length == 2
-- #576: a PR from the worktree branch of a finished task (`a/10`) neither closes nor wakes for the one task held (9)
def merged10 : List Json := js s!"[\{\"number\":50,\"headRefName\":\"a/10\",\"headRefOid\":\"h10\",\"baseRefName\":\"main\",\"state\":\"MERGED\",\"mergedAt\":\"2030-01-01T00:00:00Z\",\"mergeCommit\":\{\"oid\":\"abcdef123\"},\"statusCheckRollup\":{okRollup}}]"
def w5 : Db := { w0 with workspaces := [{ path := "/w", agent := "a", branch := some "a/10" }] }
#guard let db := watch w5 merged10 true; (db.find 9).get!.status = .inProgress && db.msgs.isEmpty
#guard let db := watch w5 (js s!"[\{\"number\":51,\"headRefName\":\"a/10\",\"headRefOid\":\"h10\",\"baseRefName\":\"main\",\"state\":\"OPEN\",\"statusCheckRollup\":{okRollup}}]") true; db.msgs.isEmpty
-- a free-named worktree branch still closes the one held task
#guard
  let db := watch { w0 with workspaces := [{ path := "/w", agent := "a", branch := some "a/fix" }] } (js s!"[\{\"number\":52,\"headRefName\":\"a/fix\",\"headRefOid\":\"hf\",\"baseRefName\":\"main\",\"state\":\"MERGED\",\"mergedAt\":\"2030-01-01T00:00:00Z\",\"mergeCommit\":\{\"oid\":\"abcdef123\"},\"statusCheckRollup\":{okRollup}}]") false
  (db.find 9).get!.status = .completed && (db.find 9).get!.evidence == some "PR #52 merged as abcdef1"
#guard branchTask "a/10" == some 10 && branchTask "a/fix" == none && branchTask "a/b/10" == none && branchTask "/10" == none
-- pr_ci: a done task's PR is not one from its owner's branch naming another task
#guard
  let db := { prDb with tasks := prDb.tasks.map ({ · with evidence := some "done" }) }
  ((prCiApply T0 (js "[{\"number\":9,\"mergedAt\":\"2026-11-08T10:00:00Z\",\"mergeCommit\":{\"oid\":\"red\"},\"headRefName\":\"a/2\"}]") db).find 1).get!.pr == none
-- flow none: no CI, so ci_poll asks nothing
#guard !(ciPollGate T0 true 60 {}).2
