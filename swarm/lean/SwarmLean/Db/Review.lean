import SwarmLean.Db.Queue
import SwarmLean.Db.Notes

/-! Fresh-context review (hpl review design, 2026-12-03): a task done in a repo with review on goes In Review and a
review task is filed for a fresh reviewer; an agent's Proposed tasks get batched proposal reviews. A review task names
its targets (column review_of), waits at the front of Ready reserved for `reviewer` until watchd spawns one for it, and
closes once each target has a verdict (`task verdict`). -/

namespace SwarmLean.Review
open Tasks Agents

/-- The assignee an open review task is reserved for until watchd spawns its reviewer: staffing and claims skip it. -/
def REVIEWER : String := "reviewer"

/-- The label of a code review task. -/
def CODE : String := "code-review"

/-- The label of a proposal review task. -/
def PROPOSAL : String := "proposal-review"

/-- `task add` as a step: `Tasks.add`, the body kept as the task's request (column spec). -/
def add (c : Ctx) (a : AddArgs) (db : Db) : Db × Except String Nat :=
  match Tasks.add c a db with
  | (db, .ok n) => (db.set n ({ · with spec := some a.body }), .ok n)
  | r => r

/-- The swarm's review knobs (`limits --reviewers`): the reviewer count and when proposal review started. -/
def KEYS : List String := ["reviewers", "review_since"]

/-- A repo's review settings (`.claude/swarm.json` `review`); off unless the repo turns them on. -/
structure Cfg where
  /-- a task done goes In Review for a fresh code reviewer -/
  code : Bool := false
  /-- an agent's Proposed tasks get a fresh proposal reviewer -/
  proposals : Bool := false
  /-- the reviewer's model -/
  model : String := "opus"
  /-- the model when the implementer ran on `model` (none: `model` regardless) -/
  modelIfSame : Option String := none
  /-- `fresh`: no round sees an earlier one; `checklist`: round 2 on gets the earlier blocking items to check -/
  rounds : String := "fresh"
  /-- rounds ending in changes before the communicator decides -/
  cap : Nat := 3
  /-- labels whose tasks skip code review -/
  skipLabels : List String := ["mechanical"]
  /-- `tree`: a generality or duplication blocker may cite any code in the tree; `diff`: only the task's own diff -/
  generality : String := "tree"
  /-- Proposed tasks per proposal review -/
  batch : Nat := 10
  deriving Repr, Inhabited

/-- A review task's targets. -/
def targets (t : Task) : List Int := commaPieces (t.review_of.getD "") |>.filterMap parseInt

/-- A review task: it names targets. -/
def isReview (t : Task) : Bool := (py t.review_of).isSome

/-- The open review tasks of task `id`. -/
def openOf (db : Db) (id : Int) : List Task :=
  db.tasks.filter fun t => !t.status.closed && (targets t).contains id

/-- `n` may give task `id` a verdict: the communicator, the user, or the owner of an open review task of it. -/
def closer (db : Db) (comms : Option String) (n : String) (id : Int) : Bool :=
  inCharge db comms n || (openOf db id).any fun t => t.status = .inProgress && t.owner == some n

/-- Task `id`'s code reviews that asked for changes, oldest first. -/
def changesRounds (db : Db) (id : Int) : List Task :=
  (db.tasks.filter fun t => t.status = .completed && (labelsOf t).contains CODE && targets t == [id] &&
    (t.evidence.getD "").startsWith "changes").mergeSort (·.id ≤ ·.id)

/-- The blocking items a round that asked for changes gave. -/
def itemsOf (t : Task) : String := ((t.evidence.getD "").drop "changes: ".length).toString

/-- The request of task `r`: its body as filed or as those in charge replaced it, else its body. -/
def request (r : Task) : String := (py r.spec).getD ((py r.body).getD "")

/-- `task done` of `r` by `me` goes to code review under `cfg`: an agent's claimed task, not a review, a main red
task or one with a label that skips review. -/
def applies (cfg : Cfg) (db : Db) (comms : Option String) (me : String) (r : Task) : Bool :=
  cfg.code && (metaNum db "reviewers").any (· > 0) && me != HUMAN && !isReview r &&
    !(r.title.getD "").startsWith RED_TASK && !(labelsOf r).any cfg.skipLabels.contains &&
    -- its owner's done, or a lander's done of a task handed over with `task land` (not the communicator's or the user's)
    ((r.status = .inProgress && r.owner == some me) ||
     (r.status = .inReview && !inCharge db comms me && isLander db comms me r && (openOf db r.id).isEmpty))

/-- In Review at `sha` with lander `lander`, from In Progress (`landF`) or from a landing a lander closed. -/
def toReview (sha : String) (lander : Option String) (now : Int) (t : Task) : Task :=
  match t.state with
  | .inReview o _ => { t with state := .inReview o ⟨sha, lander, now⟩ }
  | _ => landF sha lander now t

/-- Review tasks left Ready with no assignee (a reviewer's claim reopened or released) reserved for a reviewer again, so
auto-spawn's pool never takes them. -/
def rereserve (db : Db) : Db :=
  db.tasks.foldl (fun db t => if isReview t && t.status = .ready && t.assignee.isNone then
    db.set t.id fun x => { x with state := .ready (some REVIEWER) } else db) db

/-- The reviewer's model for a task its implementer ran on `impl`. -/
def modelFor (cfg : Cfg) (impl : Option String) : String :=
  match cfg.modelIfSame with
  | some m => if impl.any (hasSub · cfg.model) then m else cfg.model
  | none => cfg.model

/-- How long a task back from review stays reserved for its former owner, in seconds; then any agent takes it. -/
def RESERVE_TTL : Int := 600

/-- Nothing staffs a Ready task without someone's word: the swarm has no auto-spawn number, or it is 0. -/
def unstaffed (db : Db) : Bool := (metaNum db "agent_min").all (· ≤ 0)

/-- Communicator `k` told that task `id` (titled `title`), back from review, waits at the front of Ready with no agent to
take it (`why`), when nothing would staff it. -/
def tellUnstaffed (now : Int) (k : Option String) (id : Int) (title why : String) (db : Db) : Db :=
  match k with
  | some k =>
    if !unstaffed db then db else
    (Msgs.post db now .system (.agent k) (s!"#{d id} {cont title} came back from review with changes and {why}; it is " ++
      s!"Ready at the front, and auto-spawn is 0: staff it (`swarm spawn … --task {d id}`).") true (some "notice")).1
  | none => db

/-- Task `id` first in the places. -/
def front (id : Int) (db : Db) : Db := Queue.setQueue db (id :: (Queue.queueOf db).filter (· != id))

/-- A new review task of `ts` (label `label`), reserved for a reviewer at the front of Ready, filed by `by_`; its id. -/
def file (now : Int) (by_ label : String) (ts : List Int) (title body model : String) (base : Option String)
    (p : Priority) (db : Db) : Db × Nat :=
  let rid := db.taskNext
  let t : Task := { id := rid, title := some title, body := some body, spec := some body, created_by := some by_,
                    state := .ready (some REVIEWER), model := some model, base, created_at := some now, priority := p,
                    labels := some label, review_of := some (",".intercalate (ts.map d)), pos := some 0 }
  let db := front rid { db with tasks := db.tasks ++ [t], taskNext := rid + 1 }
  (db.log now (some by_) "task-add" none (some s!"#{d rid} {title}"), rid)

/-- What `submit` did: a review task filed for round `round`, or past the cap handed to the communicator. -/
inductive Submitted
  | review (rid : Nat) (round : Nat)
  | cap (rounds : List Int)
  deriving Repr

/-- The round task `id`'s next review is. -/
def round (db : Db) (id : Int) : Nat := (changesRounds db id).length + 1

/-- `task done` of task `id` under code review, at `sha` on its base: In Review with that commit, and a review task
titled `title` with body `body` for a reviewer on `model`; past `cap` rounds that asked for changes, In Review for the
communicator, told with every round. -/
def submit (c : Ctx) (cap : Nat) (id : Int) (sha title body model : String) (db : Db) : Db × Except String Submitted :=
  match db.find id with
  | none => (db, .error s!"no task #{d id}")
  | some r =>
    if !c.onBase then
      (db, .error s!"--evidence {sha}: not a commit on #{d id}'s base; land it first, then give the sha it landed as")
    else
    let prior := changesRounds db id
    if prior.length ≥ cap then
      let k := commsOf db c.comms
      let db := db.set id (toReview sha k c.now)
      let db := db.log c.now (some c.me) "review-cap" none (some s!"#{d id} {sha}")
      let rs := prior.map fun t => (t.id : Int)
      let db := match k with
        | some k => (Msgs.post db c.now .system (.agent k) (s!"#{d id} {cont (r.title.getD "")}: {prior.length} fresh reviews " ++
            s!"asked for changes ({idsText rs}); it is In Review for you to decide: `swarm task done {d id} --evidence {sha}` " ++
            s!"or `swarm task unland {d id} --why \"…\"`.") true (some "notice")).1
        | none => db
      (db, .ok (.cap rs))
    else
      -- the request as filed, before any round's items are appended to the body (tasks from before version 5)
      let db := db.set id fun t => { toReview sha none c.now t with spec := t.spec.orElse fun _ => t.body }
      let (db, rid) := file c.now c.me CODE [id] title body model r.base r.priority db
      (db.log c.now (some c.me) "review-open" none (some s!"#{d id} #{d rid} round {prior.length + 1} at {sha}"), .ok (.review rid (prior.length + 1)))

/-- A reviewer's verdict on a target. -/
inductive Verdict
  | pass
  | changes (why : String)
  | ready
  | rewrite (body why : String)
  | fold (into : Int) (why : String)
  | reject (why : String)
  deriving Repr

/-- The verdict's word. -/
def Verdict.word : Verdict → String
  | .pass => "pass" | .changes _ => "changes" | .ready => "ready" | .rewrite .. => "rewrite" | .fold .. => "fold"
  | .reject _ => "reject"

/-- Its reason, if any. -/
def Verdict.why : Verdict → Option String
  | .changes w | .rewrite _ w | .fold _ w | .reject w => py (some w)
  | _ => none

/-- A code verdict: on a task In Review. -/
def Verdict.code : Verdict → Bool
  | .pass | .changes _ => true
  | _ => false

/-- A note held on task `id` for its next owner: the whole `text`, as a message to `#id` and its `task-note` event. -/
def holdNote (now : Int) (me : String) (id : Int) (text : String) (db : Db) : Db :=
  let db := (Msgs.post db now (Msgs.Who.ofText me) (.task id.toNat) text false (some "task-note")).1
  db.log now (some me) "task-note" (some (Notes.box id)) (some s!"#{d id} {text}")

/-- Closes each open review task of `id` whose targets all have a verdict, its evidence the last verdict (`ev`). -/
def closeDone (now : Int) (id : Int) (ev : String) (db : Db) : Db :=
  let waits (t : Task) : Bool := (targets t).any fun x => (db.find x).any fun r =>
    -- a target In Review with a lander (the communicator, past the cap) no longer waits for a reviewer
    if (labelsOf t).contains CODE then r.status = .inReview && r.lander.isNone else r.status = .proposed
  (openOf db id).foldl (fun db t =>
    if waits t then db else
    (db.set t.id fun x => { x with state := x.state.toCompleted, evidence := some ev, done_at := some now }).log now
      t.owner "done" none (some s!"#{d t.id} {oneLine ev}")) db

/-- `task verdict`: verdict `v` on task `id` by its reviewer (or the communicator, or the user); the verdict logged and
noted on the task, its review closed once each of its targets has one. -/
def verdict (c : Ctx) (cap : Nat) (id : Int) (v : Verdict) (db : Db) : Db × Except String String :=
  match db.find id with
  | none => (db, .error s!"no task #{d id}")
  | some r =>
    if !closer db c.comms c.me id then
      (db, .error s!"only the reviewer of #{d id} (the owner of an open review task of it), the communicator or the user gives its verdict")
    else if v.code && r.status ≠ .inReview then (db, .error s!"#{d id} is {r.status.name}; pass and changes are for a task In Review")
    else if !v.code && r.status ≠ .proposed then (db, .error s!"#{d id} is {r.status.name}; ready, rewrite, fold and reject are for a Proposed task")
    else if (match v with | .changes _ | .fold .. | .reject _ => v.why.isNone | _ => false) then
      (db, .error s!"{v.word} needs --why: the reason, citing file:line or a command and the rule it breaks")
    else
    let rid := ((openOf db id).find? (·.owner == some c.me)).map (·.id)
    let by_ := s!"{c.me}{match rid with | some x => s!" (review #{d x})" | none => ""}"
    let why := (v.why.map fun w => ": " ++ oneLine w).getD ""
    let text := s!"verdict {v.word} by {by_}{why}"
    let res : Except String (Db × String) := match v with
      | .pass =>
        let sha := (r.land_sha.getD "")
        let db := db.set id fun t => { t with state := t.state.toCompleted, evidence := some s!"{sha} (review passed)", done_at := some c.now }
        .ok (db.log c.now (some c.me) "done" none (some s!"#{d id} {sha} review passed"), s!"#{d id} passed review: completed")
      | .changes w =>
        let k := (round db id)
        let items := s!"Review round {k}{match rid with | some x => s!" (#{d x})" | none => ""} asked for changes:\n{w}"
        -- its former owner, while live, has it first (`lapse` frees it once that agent ends or RESERVE_TTL passes)
        let o := (py r.owner).filter fun o => o != c.me && db.agents.any fun x => x.name == o && x.ended.isNone
        let back (t : Task) : Task :=
          let p : Priority := if t.priority = .urgent then .urgent else .high
          let b := (match py t.body with | some b => b ++ "\n\n" | none => "") ++ items
          { t with state := .ready o, priority := p, body := some b }
        if k ≥ cap then
          -- the last round the cap allows: the communicator decides now, with every round's items in the body
          let sha := r.land_sha.getD ""
          let rs := ((changesRounds db id).map fun t => (t.id : Int)) ++ (rid.map fun x => (x : Int)).toList
          let comms := commsOf db c.comms
          let db := db.set id fun t => { toReview sha comms c.now t with
            body := some ((match py t.body with | some b => b ++ "\n\n" | none => "") ++ items) }
          let db := db.log c.now (some c.me) "review-cap" none (some s!"#{d id} {sha}")
          let db := match comms with
            | some k' => (Msgs.post db c.now .system (.agent k') (s!"#{d id} {cont (r.title.getD "")}: {rs.length} fresh reviews " ++
                s!"asked for changes ({idsText rs}), the cap; the items are in its body. It is In Review for you to decide: " ++
                s!"`swarm task done {d id} --evidence {sha}` or `swarm task unland {d id} --why \"…\"` (Ready again).") true (some "notice")).1
            | none => db
          .ok (db, s!"#{d id} asked for changes {rs.length} times, the cap: it is In Review for the communicator")
        else
        let db := db.set id back
        let db := front id db
        let db := db.log c.now (some c.me) "review-changes" none (some s!"#{d id} {oneLine w}")
        match o with
        | some o =>
          let db := db.log c.now (some c.me) "review-reserve" none (some s!"#{d id} {o}")
          let msg := s!"Review of #{d id} asked for changes: {oneLine w}. It is Ready at the front, reserved for you for " ++
            s!"{RESERVE_TTL / 60} min: `swarm task claim {d id}` (beside a claim you hold, too). After that, or once you end, any agent takes it."
          .ok ((Msgs.post db c.now (Msgs.Who.ofText c.me) (.agent o) msg true).1,
            s!"#{d id} Ready again at the front, reserved for {o} (its implementer) for {RESERVE_TTL / 60} min, with the blocking items in its body")
        | none =>
          let gone := match py r.owner with | some x => s!"{x}, its implementer, has ended" | none => "it has no implementer"
          .ok (tellUnstaffed c.now (commsOf db c.comms) id (r.title.getD "") gone db,
            s!"#{d id} Ready again at the front, with the blocking items in its body")
      | .ready =>
        let db := Queue.toEnd id (db.set id fun t => { t with state := .ready t.assignee })
        .ok (db.log c.now (some c.me) "task-ready" none (some s!"#{d id} by review"), s!"#{d id} Ready")
      | .rewrite b w =>
        let old := (py r.body).getD ""
        let db := db.set id fun t => { t with state := .ready t.assignee, body := some b, spec := some b }
        let why := (py (some (strip w))).map (fun w => s!" ({w})") |>.getD ""
        let db := holdNote c.now c.me id s!"The proposal review rewrote the body{why}. The body before:\n{old}" db
        let db := Queue.toEnd id db
        .ok (db.log c.now (some c.me) "task-ready" none (some s!"#{d id} rewritten by review"), s!"#{d id} rewritten and Ready")
      | .fold into w =>
        match db.find into with
        | none => .error s!"no task #{d into}"
        | some m =>
          if m.status.closed || into == id then .error s!"#{d into} is {m.status.name}; fold into an open task"
          else
          let db := db.set id fun t => { t with state := t.state.toDuplicate into.toNat, dropped_at := some c.now }
          let fold := s!"Folded from #{d id} by review: {cont (r.title.getD "")}\nWhy: {strip w}\n{request r}"
          let db := holdNote c.now c.me into fold db
          .ok (db.log c.now (some c.me) "task-duplicate" none (some s!"#{d id} #{d into}"), s!"#{d id} folded into #{d into}")
      | .reject w =>
        let db := db.set id fun t => { t with state := t.state.toCancelled, dropped_at := some c.now, note := some (oneLine w) }
        let db := holdNote c.now c.me id s!"Rejected by review: {w}" db
        .ok (db.log c.now (some c.me) "drop" none (some s!"#{d id} rejected by review"), s!"#{d id} rejected")
    match res with
    | .error e => (db, .error e)
    | .ok (db, out) =>
      let db := db.log c.now (some c.me) "task-note" none (some s!"#{d id} {text}")
      let ev := match v with | .changes w => s!"changes: {w}" | .pass => "pass" | _ => "triaged"
      (Queue.tidy (closeDone c.now id ev db), .ok out)

/-- A task back from review reserved for its former owner (a `review-reserve` event, no `task assign` since) is free again
once that agent has ended or RESERVE_TTL has passed; communicator `k` is told when nothing would staff it. -/
def lapse (now : Int) (k : Option String) (db : Db) : Db :=
  db.tasks.foldl (fun db t =>
    match py t.assignee with
    | none => db
    | some o =>
      let key := s!"#{d t.id} "
      let last := (db.events.filter fun e => (e.kind == some "review-reserve" || e.kind == some "task-assign") &&
        (e.data.getD "").startsWith key).getLast?
      match last with
      | some e =>
        if t.status ≠ .ready || e.kind != some "review-reserve" || e.data != some (key ++ o) then db else
        let gone := !db.agents.any (fun x => x.name == o && x.ended.isNone) && !db.skips "agent" o  -- skipped: there, unread
        if !gone && now - e.ts.getD 0 < RESERVE_TTL then db else
        let db := (db.set t.id fun x => { x with state := .ready none }).log now none "review-unreserve" none (some s!"#{d t.id} {o}")
        tellUnstaffed now k t.id (t.title.getD "")
          (if gone then s!"{o}, its implementer, has ended" else s!"{o}, its implementer, did not claim it in {RESERVE_TTL / 60} min") db
      | none => db) db

/-- Why `c.me` may not close or give back task `id` itself while a review of it is open (none: it may). -/
def underReview (c : Ctx) (db : Db) (id : Int) : Option String :=
  if inCharge db c.comms c.me then none else
  match (openOf db id).head? with
  | some t => some s!"#{d id} is under review (#{d t.id}): its reviewer gives the verdict with `swarm task verdict {d id} pass|changes`"
  | none => none

/-- The open review tasks of task `id` cancelled, once the communicator or the user closed or gave it back. -/
def cancelOpen (now : Int) (by_ : String) (id : Int) (db : Db) : Db :=
  (openOf db id).foldl (fun db t =>
    let db := db.set t.id fun x => { x with state := x.state.toCancelled, dropped_at := some now }
    let db := db.log now (some by_) "drop" none (some s!"#{d t.id} review of #{d id} overtaken by {by_}")
    match py t.owner with
    | some o => (Msgs.post db now (Msgs.Who.ofText by_) (.agent o) s!"{by_} decided #{d id} itself; your review #{d t.id} is cancelled. Go idle." false).1
    | none => db) db |> Queue.tidy

/-- The Proposed tasks of `mine` filed since `since` by an agent, not reviews themselves and under no open review, in
batches of at most `n`: one batch per filing source (the tasks the filer held, else the filer). -/
def pendingProposals (db : Db) (mine : List Int) (since : Int) (n : Nat) : List (List Task) :=
  let ps := db.tasks.filter fun t => t.status = .proposed && mine.contains (t.id : Int) && !isReview t &&
    t.created_by != some HUMAN && t.created_at.any (· ≥ since) && (openOf db t.id).isEmpty
  let key (t : Task) : String := match parentsOf t with
    | p :: _ => "#" ++ d p
    | [] => t.created_by.getD ""
  let keys := (ps.map key).eraseDups
  keys.flatMap fun k => let l := ps.filter (key · == k); chunks (max n 1) l.length l
where
  /-- `l` in pieces of `n`. -/
  chunks (n : Nat) : Nat → List Task → List (List Task)
    | 0, _ => []
    | _, [] => []
    | f + 1, l => l.take n :: chunks n f (l.drop n)

end SwarmLean.Review
