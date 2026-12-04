import SwarmLean.Sqlite
import SwarmLean.Util

/-! One structure per table of swarm/lua/swarm/db.lua's schema (with its COLUMNS migrations), fields named as the
columns; every column but the primary key is optional, as SQLite allows NULL in each. -/

namespace SwarmLean
open Sqlite (Val)

/-- A cell as optional text: NULL is none; a number is its text, as SQLite's text affinity stores it. -/
def Sqlite.Val.os : Val → Except String (Option String)
  | .null => .ok none
  | .text s => .ok (some s)
  | .int i => .ok (some (toString i))
  | .real f => .ok (some (toString f))

/-- A cell as an optional integer: NULL is none; integral text or float is the integer. -/
def Sqlite.Val.oi : Val → Except String (Option Int)
  | .null => .ok none
  | .int i => .ok (some i)
  | .text s => match parseInt s with
    | some i => .ok (some i)
    | none => .error s!"not an integer: '{s}'"
  | .real f => if f == f.floor && f.abs < 9.0e15 then .ok (some f.toInt64.toInt) else .error s!"not an integer: {f}"

/-- A primary-key text cell. -/
def Sqlite.Val.key : Val → Except String String
  | v => do match ← v.os with
    | some s => pure s
    | none => throw "NULL in a primary key"

/-- A primary-key integer cell (a rowid); a negative one is refused, not read as 0. -/
def Sqlite.Val.id : Val → Except String Nat
  | v => do match ← v.oi with
    | some (.ofNat n) => pure n
    | some i => throw s!"negative id {i}"
    | none => throw "NULL id"

/-- An optional text as a cell. -/
def oS : Option String → Val
  | some s => .text s
  | none => .null

/-- An optional integer as a cell. -/
def oI : Option Int → Val
  | some i => .int i
  | none => .null

/-- How a row type maps to its table: the columns (key columns first), and the codec. -/
class Row (α : Type) where
  table : String
  cols : List String
  nkey : Nat
  enc : α → List Val
  dec : Array Val → Except String α

/-- The value of column `i`. -/
def col (v : Array Val) (i : Nat) : Val := v.getD i .null

/-- A cell with its column's name, which its refusals carry: `priority: not an integer: 'High'`. -/
structure Cell where
  name : String
  val : Val

/-- Cell `i` of row `v` whose columns are `cols`. -/
def cellAt (cols : List String) (v : Array Val) (i : Nat) : Cell := ⟨cols.getD i s!"column {i}", col v i⟩

/-- The cell read by `f`; a refusal names the column. -/
def Cell.get (c : Cell) (f : Val → Except String β) : Except String β := (f c.val).mapError fun e => s!"{c.name}: {e}"

/-- `Val.os`, naming the column. -/
def Cell.os (c : Cell) : Except String (Option String) := c.get Sqlite.Val.os
/-- `Val.oi`, naming the column. -/
def Cell.oi (c : Cell) : Except String (Option Int) := c.get Sqlite.Val.oi
/-- `Val.key`, naming the column. -/
def Cell.key (c : Cell) : Except String String := c.get Sqlite.Val.key
/-- `Val.id`, naming the column. -/
def Cell.id (c : Cell) : Except String Nat := c.get Sqlite.Val.id

/-- A task's state (task.state): Linear's states, each in a fixed category (`Status.category`). -/
inductive Status
  | backlog | proposed | ready | inProgress | needsInput | inReview | completed | cancelled | duplicate
  deriving DecidableEq, Repr, Inhabited

/-- The state's text in the db and in `--json`. -/
def Status.text : Status → String
  | .backlog => "backlog" | .proposed => "proposed" | .ready => "ready" | .inProgress => "in_progress" | .needsInput => "needs_input"
  | .inReview => "in_review" | .completed => "completed" | .cancelled => "cancelled" | .duplicate => "duplicate"

/-- The state's name as the board shows it. -/
def Status.name : Status → String
  | .backlog => "Backlog" | .proposed => "Proposed" | .ready => "Ready" | .inProgress => "In Progress" | .needsInput => "Needs Input"
  | .inReview => "In Review" | .completed => "Completed" | .cancelled => "Cancelled" | .duplicate => "Duplicate"

/-- The state a db text names. -/
def Status.ofText : String → Except String Status
  | "backlog" => .ok .backlog | "proposed" => .ok .proposed | "ready" => .ok .ready | "in_progress" => .ok .inProgress
  | "needs_input" => .ok .needsInput | "in_review" => .ok .inReview | "completed" => .ok .completed
  | "cancelled" => .ok .cancelled | "duplicate" => .ok .duplicate | s => .error s!"unknown task state '{s}'"

/-- Every state, in the board's order. -/
def Status.all : List Status := [.backlog, .proposed, .ready, .inProgress, .needsInput, .inReview, .completed, .cancelled, .duplicate]

/-- A state's category: fixed, as Linear's. -/
inductive Category
  | backlog | unstarted | started | completed | cancelled
  deriving DecidableEq, Repr, Inhabited

/-- The category's text in `--json` and filters. -/
def Category.text : Category → String
  | .backlog => "backlog" | .unstarted => "unstarted" | .started => "started" | .completed => "completed"
  | .cancelled => "cancelled"

/-- The category's name as the board shows it. -/
def Category.name : Category → String
  | .backlog => "Backlog" | .unstarted => "Unstarted" | .started => "Started" | .completed => "Completed"
  | .cancelled => "Cancelled"

/-- The category a text names. -/
def Category.ofText : String → Option Category
  | "backlog" => some .backlog | "unstarted" => some .unstarted | "started" => some .started
  | "completed" => some .completed | "cancelled" => some .cancelled | _ => none

/-- The category state `s` sits in. -/
def Status.category : Status → Category
  | .backlog => .backlog
  | .proposed | .ready => .unstarted
  | .inProgress | .needsInput | .inReview => .started
  | .completed => .completed
  | .cancelled | .duplicate => .cancelled

/-- Closed: completed or cancelled (a duplicate too). -/
def Status.closed (s : Status) : Bool := s.category == .completed || s.category == .cancelled

/-- Not started and not closed: Backlog, Proposed or Ready, the tasks that hold a place and no one has claimed. -/
def Status.preStart (s : Status) : Bool := s == .backlog || s == .proposed || s == .ready

/-- A task's priority: Linear's five levels, stored as Linear numbers them (0 none, 1 urgent … 4 low). It labels and
filters; it never orders Ready. -/
inductive Priority
  | none | urgent | high | medium | low
  deriving DecidableEq, Repr, Inhabited

/-- The stored number. -/
def Priority.num : Priority → Int
  | .none => 0 | .urgent => 1 | .high => 2 | .medium => 3 | .low => 4

/-- The CLI's word. -/
def Priority.text : Priority → String
  | .none => "none" | .urgent => "urgent" | .high => "high" | .medium => "medium" | .low => "low"

/-- The name as the board shows it. -/
def Priority.name : Priority → String
  | .none => "No priority" | .urgent => "Urgent" | .high => "High" | .medium => "Medium" | .low => "Low"

/-- The priority a stored number names (NULL: none). -/
def Priority.ofNum : Option Int → Except String Priority
  | Option.none | some 0 => .ok .none
  | some 1 => .ok .urgent | some 2 => .ok .high | some 3 => .ok .medium | some 4 => .ok .low
  | some i => .error s!"unknown priority {i}"

/-- The priority a CLI word names (case aside); `no-priority` and `no priority` too. -/
def Priority.ofText (s : String) : Option Priority :=
  match (strip s).toLower with
  | "none" | "no-priority" | "no priority" => some .none
  | "urgent" => some .urgent | "high" => some .high | "medium" => some .medium | "low" => some .low
  | _ => Option.none

/-- Why a priority word is refused: a number names the old P0..P3, which map to names now. -/
def Priority.refusal (s : String) : String :=
  if (strip s).all Char.isDigit && !(strip s).isEmpty then
    s!"priority '{s}': priorities are names now, not numbers: urgent (was 0), high (was 1), medium (was 2), low (was 3), or none"
  else s!"priority '{s}': use urgent, high, medium, low or none"

/-- A CI run's status as GitHub sends it (text in the db and in gh's REST JSON; gh's CLI upper-cases it). -/
inductive RunStatus
  | queued | inProgress | completed | waiting | requested | pending
  | other (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- The status's text. -/
def RunStatus.text : RunStatus → String
  | .queued => "queued" | .inProgress => "in_progress" | .completed => "completed" | .waiting => "waiting"
  | .requested => "requested" | .pending => "pending" | .other s => s

/-- The status a text names; a value GitHub adds later keeps its text. -/
def RunStatus.ofText : String → RunStatus
  | "queued" => .queued | "in_progress" => .inProgress | "completed" => .completed | "waiting" => .waiting
  | "requested" => .requested | "pending" => .pending | s => .other s

/-- The status of gh's CLI text (COMPLETED, IN_PROGRESS, …). -/
def RunStatus.ofGh (s : String) : RunStatus := match RunStatus.ofText s.toLower with
  | .other _ => .other s
  | k => k

/-- A CI run's conclusion as GitHub sends it. -/
inductive Conclusion
  | success | failure | neutral | cancelled | skipped | timedOut | actionRequired | startupFailure | stale
  | other (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- The conclusion's text. -/
def Conclusion.text : Conclusion → String
  | .success => "success" | .failure => "failure" | .neutral => "neutral" | .cancelled => "cancelled"
  | .skipped => "skipped" | .timedOut => "timed_out" | .actionRequired => "action_required"
  | .startupFailure => "startup_failure" | .stale => "stale" | .other s => s

/-- The conclusion a text names; a value GitHub adds later keeps its text. -/
def Conclusion.ofText : String → Conclusion
  | "success" => .success | "failure" => .failure | "neutral" => .neutral | "cancelled" => .cancelled
  | "skipped" => .skipped | "timed_out" => .timedOut | "action_required" => .actionRequired
  | "startup_failure" => .startupFailure | "stale" => .stale | s => .other s

/-- The conclusion of gh's CLI text (SUCCESS, TIMED_OUT, …). -/
def Conclusion.ofGh (s : String) : Conclusion := match Conclusion.ofText s.toLower with
  | .other _ => .other s
  | k => k

/-- Finished without failing the way a check may not: what a PR's rollup counts green. -/
def Conclusion.passes : Conclusion → Bool
  | .success | .neutral | .skipped => true
  | _ => false

/-- A hand-over to a lander (`task land`, board #200): the commit, the lander it named (none: any lander), when. -/
structure Landing where
  sha : String
  lander : Option String := none
  since : Int
  deriving DecidableEq, Repr, Inhabited

/-- Where a task is in its life, with what that state holds: the assignee (a Backlog or Ready task's, if it is
reserved; a started one's always), a claim's lease, a question, a hand-over to a lander, the original a duplicate
duplicates. A completed task keeps the assignee, question and hand-over it had; a cancelled one (a duplicate too) the
question and hand-over (`drop` and the green run's close take a task as it is). -/
inductive TaskState
  | backlog (assignee : Option String)
  | proposed (assignee : Option String)
  | ready (assignee : Option String)
  | inProgress (assignee : String) (lease : Int)
  | needsInput (assignee : String) (lease : Int) (question : String)
  | inReview (assignee : String) (hand : Landing)
  | completed (assignee : Option String) (question : Option String) (hand : Option Landing)
  | cancelled (question : Option String) (hand : Option Landing)
  | duplicate (original : Nat) (question : Option String) (hand : Option Landing)
  deriving DecidableEq, Repr, Inhabited

namespace TaskState

/-- The state's name. -/
def status : TaskState → Status
  | .backlog .. => .backlog | .proposed .. => .proposed | .ready .. => .ready | .inProgress .. => .inProgress | .needsInput .. => .needsInput
  | .inReview .. => .inReview | .completed .. => .completed | .cancelled .. => .cancelled | .duplicate .. => .duplicate

/-- The state's category: the one function code asks (never a match on every state). -/
def category (s : TaskState) : Category := s.status.category

/-- The assignee (column owner): a reserved Backlog or Ready task's, a started task's, who completed it. -/
def assignee : TaskState → Option String
  | .backlog a | .proposed a | .ready a => a
  | .inProgress a _ | .needsInput a _ _ | .inReview a _ => some a
  | .completed a _ _ => a
  | _ => none

/-- Who holds or did the task: a started task's assignee, or who completed it; none before it starts (a reservation
is not a hold). -/
def owner : TaskState → Option String
  | .inProgress a _ | .needsInput a _ _ | .inReview a _ => some a
  | .completed a _ _ => a
  | _ => none

/-- The claim's lease (column lease_until). -/
def lease : TaskState → Option Int
  | .inProgress _ l | .needsInput _ l _ => some l
  | _ => none

/-- The question (column question). -/
def question : TaskState → Option String
  | .needsInput _ _ q => some q
  | .completed _ q _ | .cancelled q _ | .duplicate _ q _ => q
  | _ => none

/-- The hand-over to a lander (columns land_sha, lander, landing_at). -/
def hand : TaskState → Option Landing
  | .inReview _ h => some h
  | .completed _ _ h | .cancelled _ h | .duplicate _ _ h => h
  | _ => none

/-- The original a duplicate duplicates (column dup_of). -/
def dupOf : TaskState → Option Nat
  | .duplicate o _ _ => some o
  | _ => none

/-- Completed: the owner, question and hand-over kept. -/
def toCompleted (s : TaskState) : TaskState := .completed s.owner s.question s.hand

/-- Cancelled: the question and hand-over kept. -/
def toCancelled (s : TaskState) : TaskState := .cancelled s.question s.hand

/-- A duplicate of `o`: the question and hand-over kept. -/
def toDuplicate (o : Nat) (s : TaskState) : TaskState := .duplicate o s.question s.hand

/-- A claim's lease moved to `u`; any other state as it is. -/
def renew (u : Int) : TaskState → TaskState
  | .inProgress o _ => .inProgress o u
  | s => s

/-- A claim stopped on question `q` (Needs Input), its lease kept; any other state as it is. -/
def block (q : String) : TaskState → TaskState
  | .inProgress o l => .needsInput o l q
  | s => s

/-- A question answered: In Progress again for its assignee until `u`; any other state as it is. -/
def unblock (u : Int) : TaskState → TaskState
  | .needsInput o _ _ => .inProgress o u
  | s => s

/-- The hand-over's columns. -/
def handCols : Option Landing → Option String × Option String × Option Int
  | some h => (some h.sha, h.lander, some h.since)
  | none => (none, none, none)

/-- The hand-over the columns land_sha, lander, landing_at hold: all NULL is none, a commit and a time is one. -/
def handOf : Option String × Option String × Option Int → Option (Option Landing)
  | (none, none, none) => some none
  | (some s, l, some t) => some (some ⟨s, l, t⟩)
  | _ => none

/-- The columns a state of status `s` must have set, and those it may: owner, lease_until, question, land_sha,
landing_at, lander, dup_of. -/
def colsOf : Status → List String × List String
  | .backlog | .proposed | .ready => ([], ["owner"])
  | .inProgress => (["owner", "lease_until"], [])
  | .needsInput => (["owner", "lease_until", "question"], [])
  | .inReview => (["owner", "land_sha", "landing_at"], ["lander"])
  | .completed => ([], ["owner", "question", "land_sha", "landing_at", "lander"])
  | .cancelled => ([], ["question", "land_sha", "landing_at", "lander"])
  | .duplicate => (["dup_of"], ["question", "land_sha", "landing_at", "lander"])

/-- Why columns `set` (the names of the non-NULL ones) fit no state of status `s`. -/
def misfit (s : Status) (set : List String) : String :=
  let (need, may) := colsOf s
  let need := if (set.any (["land_sha", "landing_at", "lander"].contains ·)) && may.contains "land_sha" then
    need ++ ["land_sha", "landing_at"] else need
  let missing := need.filter (!set.contains ·)
  let extra := set.filter fun c => !need.contains c && !may.contains c
  let w := if missing.isEmpty then "" else s!" with no {", ".intercalate missing}"
  let x := if extra.isEmpty then "" else s!"{if missing.isEmpty then " with" else " and"} {", ".intercalate extra} set"
  s!"{s.text}{if w ++ x == "" then " with columns that fit no state" else w ++ x}"

/-- The state the columns state, owner, lease_until, question, land_sha, lander, landing_at, dup_of hold; the refusal
names what a row that fits no state lacks or holds. -/
def ofCols (s : Status) (owner : Option String) (lease : Option Int) (question : Option String)
    (sha lander : Option String) (at_ : Option Int) (dup : Option Nat) : Except String TaskState :=
  match s, owner, lease, question, handOf (sha, lander, at_), dup with
  | .backlog, a, none, none, some none, none => .ok (.backlog a)
  | .proposed, a, none, none, some none, none => .ok (.proposed a)
  | .ready, a, none, none, some none, none => .ok (.ready a)
  | .inProgress, some o, some l, none, some none, none => .ok (.inProgress o l)
  | .needsInput, some o, some l, some q, some none, none => .ok (.needsInput o l q)
  | .inReview, some o, none, none, some (some h), none => .ok (.inReview o h)
  | .completed, o, none, q, some h, none => .ok (.completed o q h)
  | .cancelled, none, none, q, some h, none => .ok (.cancelled q h)
  | .duplicate, none, none, q, some h, some o => .ok (.duplicate o q h)
  | _, _, _, _, _, _ =>
    .error (misfit s ([("owner", owner.isSome), ("lease_until", lease.isSome), ("question", question.isSome),
      ("land_sha", sha.isSome), ("landing_at", at_.isSome), ("lander", lander.isSome), ("dup_of", dup.isSome)].filterMap
        fun (c, b) => if b then some c else none))

theorem handOf_handCols (h : Option Landing) : handOf (handCols h) = some h := by
  cases h <;> rfl

theorem handCols_handOf {c : Option String × Option String × Option Int} {h : Option Landing}
    (e : handOf c = some h) : handCols h = c := by
  match c, e with
  | (none, none, none), e => cases e; rfl
  | (some _, _, some _), e => cases e; rfl

/-- Every state decodes from its own columns. -/
theorem ofCols_self (t : TaskState) :
    ofCols t.status t.assignee t.lease t.question (handCols t.hand).1 (handCols t.hand).2.1 (handCols t.hand).2.2
      t.dupOf = .ok t := by
  cases t with
  | backlog => rfl
  | proposed => rfl
  | ready => rfl
  | inProgress => rfl
  | needsInput => rfl
  | inReview o h => rfl
  | completed o q h => cases h <;> rfl
  | cancelled q h => cases h <;> rfl
  | duplicate o q h => cases h <;> rfl

/-- What decodes writes back the same columns: a row that is read and written is unchanged. -/
theorem ofCols_cols {s : Status} {o : Option String} {l : Option Int} {q sha ld : Option String} {at_ : Option Int}
    {dp : Option Nat} {t : TaskState} (e : ofCols s o l q sha ld at_ dp = .ok t) :
    t.status = s ∧ t.assignee = o ∧ t.lease = l ∧ t.question = q ∧ handCols t.hand = (sha, ld, at_) ∧ t.dupOf = dp := by
  unfold ofCols at e
  split at e <;> (try cases e) <;> rename_i hh <;> simp [status, assignee, lease, question, hand, dupOf, handCols_handOf hh]

/-- An In Progress task has an assignee and a Ready one an owner of none (`Task.Owned`): by construction. A
Ready task's assignee is a reservation, not a hold. -/
theorem owned (t : TaskState) :
    (t.status = .inProgress → t.owner.isSome) ∧ (t.status = .ready → t.owner = none) := by
  cases t <;> simp [status, owner]

/-- A state's owner is its assignee once it has started (or completed). -/
theorem owner_eq (t : TaskState) (h : t.category = .started ∨ t.category = .completed) : t.owner = t.assignee := by
  cases t <;> simp_all [category, status, Status.category, owner, assignee]

end TaskState

/-- One board task (table task). -/
structure Task where
  id : Nat
  title : Option String := none
  body : Option String := none
  state : TaskState := .ready none
  created_by : Option String := none
  evidence : Option String := none
  deps : Option String := none
  model : Option String := none
  effort : Option String := none
  created_at : Option Int := none
  first_claimed_at : Option Int := none
  done_at : Option Int := none
  dropped_at : Option Int := none
  pr : Option Int := none
  merged_at : Option Int := none
  ci_conclusion : Option Conclusion := none
  ci_green_at : Option Int := none
  claim_ctx : Option Int := none
  done_ctx : Option Int := none
  answer : Option String := none
  base : Option String := none
  stop_to : Option String := none
  stop_msg : Option Int := none
  /-- a label and a filter; it never orders Ready -/
  priority : Priority := .medium
  /-- the task's place (column qpos): Ready's and Backlog's order, Ready's the staffing order; every task not closed
  has one, a closed one none -/
  pos : Option Int := none
  /-- the note of its last move to Backlog (or Cancelled): why it waits (column hold) -/
  note : Option String := none
  /-- its labels, comma-separated (board #186) -/
  labels : Option String := none
  /-- the tasks its creator held when it was added, comma-separated ids (board #186) -/
  parents : Option String := none
  /-- its goal parent, a task it is a sub-issue of (column parent); none at the top level -/
  parent : Option Int := none
  /-- a review task's targets, comma-separated ids (column review_of): the task it reviews, or the Proposed tasks of a
  proposal review -/
  review_of : Option String := none
  /-- the request: the body as filed, or as the communicator or the user last replaced it; none before version 5 -/
  spec : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The task's state's name. -/
def Task.status (t : Task) : Status := t.state.status
/-- Its owner: a started task's assignee, or who completed it; none before it starts. -/
def Task.owner (t : Task) : Option String := t.state.owner
/-- Its assignee (column owner): a reserved Backlog or Ready task's too. -/
def Task.assignee (t : Task) : Option String := t.state.assignee
/-- Its state's category. -/
def Task.category (t : Task) : Category := t.state.category
/-- The original a duplicate duplicates. -/
def Task.dupOf (t : Task) : Option Nat := t.state.dupOf
/-- Its claim's lease. -/
def Task.lease_until (t : Task) : Option Int := t.state.lease
/-- Its block's question. -/
def Task.question (t : Task) : Option String := t.state.question
/-- The commit its owner handed to a lander (`task land`, board #200). -/
def Task.land_sha (t : Task) : Option String := t.state.hand.map (·.sha)
/-- The lander `task land --lander` named. -/
def Task.lander (t : Task) : Option String := t.state.hand.bind (·.lander)
/-- When it was handed to a lander. -/
def Task.landing_at (t : Task) : Option Int := t.state.hand.map (·.since)

/-- The columns of table task, key columns first. -/
def Task.columns : List String :=
  ["id", "title", "body", "state", "owner", "lease_until", "created_by", "evidence", "deps", "model", "question",
   "effort", "created_at", "first_claimed_at", "done_at", "dropped_at", "pr", "merged_at", "ci_conclusion",
   "ci_green_at", "claim_ctx", "done_ctx", "answer", "base", "stop_to", "stop_msg", "priority", "qpos", "hold",
   "labels", "parents", "land_sha", "lander", "landing_at", "dup_of", "parent", "review_of", "spec"]

instance : Row Task where
  table := "task"
  cols := Task.columns
  nkey := 1
  enc t := [.int t.id, oS t.title, oS t.body, .text t.status.text, oS t.assignee, oI t.lease_until, oS t.created_by,
    oS t.evidence, oS t.deps, oS t.model, oS t.question, oS t.effort, oI t.created_at, oI t.first_claimed_at,
    oI t.done_at, oI t.dropped_at, oI t.pr, oI t.merged_at, oS (t.ci_conclusion.map Conclusion.text), oI t.ci_green_at, oI t.claim_ctx,
    oI t.done_ctx, oS t.answer, oS t.base, oS t.stop_to, oI t.stop_msg, .int t.priority.num, oI t.pos,
    oS t.note, oS t.labels, oS t.parents, oS t.land_sha, oS t.lander, oI t.landing_at, oI (t.dupOf.map fun n => (n : Int)), oI t.parent,
    oS t.review_of, oS t.spec]
  dec v := do
    let c := cellAt Task.columns v
    let st ← (c 3).get fun x => do match ← x.os with
      | some s => Status.ofText s
      | none => throw "NULL task state"
    let st ← TaskState.ofCols st (← (c 4).os) (← (c 5).oi) (← (c 10).os) (← (c 31).os) (← (c 32).os)
      (← (c 33).oi) (← (c 34).get fun x => do match ← x.oi with
        | some (.ofNat n) => pure (some n)
        | some i => throw s!"negative {i}"
        | none => pure none)
    pure { id := ← (c 0).id, title := ← (c 1).os, body := ← (c 2).os, state := st,
           created_by := ← (c 6).os,
           evidence := ← (c 7).os, deps := ← (c 8).os, model := ← (c 9).os,
           effort := ← (c 11).os, created_at := ← (c 12).oi, first_claimed_at := ← (c 13).oi,
           done_at := ← (c 14).oi, dropped_at := ← (c 15).oi, pr := ← (c 16).oi,
           merged_at := ← (c 17).oi, ci_conclusion := (← (c 18).os).map Conclusion.ofText, ci_green_at := ← (c 19).oi,
           claim_ctx := ← (c 20).oi, done_ctx := ← (c 21).oi, answer := ← (c 22).os,
           base := ← (c 23).os, stop_to := ← (c 24).os, stop_msg := ← (c 25).oi,
           priority := ← (c 26).get fun x => do Priority.ofNum (← x.oi), pos := ← (c 27).oi, note := ← (c 28).os,
           labels := ← (c 29).os, parents := ← (c 30).os, parent := ← (c 35).oi,
           review_of := ← (c 36).os, spec := ← (c 37).os }

/-- An agent row's status in the db. -/
inductive AgentStatus
  | idle | working | blocked | ended
  deriving DecidableEq, Repr, Inhabited

/-- The status's text in the db. -/
def AgentStatus.text : AgentStatus → String
  | .idle => "idle" | .working => "working" | .blocked => "blocked" | .ended => "ended"

/-- The status a db text names. -/
def AgentStatus.ofText : String → Except String AgentStatus
  | "idle" => .ok .idle | "working" => .ok .working | "blocked" => .ok .blocked | "ended" => .ok .ended
  | s => .error s!"unknown agent status '{s}'"

/-- One agent (table agent). -/
structure Agent where
  name : String
  hc : Option String := none
  model : Option String := none
  cwd : Option String := none
  status : Option AgentStatus := none
  last_active : Option Int := none
  ctx_tokens : Option Int := some 0
  compacted_at : Option Int := some 0
  started : Option Int := none
  ended : Option Int := none
  snap : Option String := none
  waiter : Option Int := none
  wt : Option String := none
  claude_pid : Option Int := none
  role : Option String := none
  stay : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table agent, key columns first. -/
def Agent.columns : List String :=
  ["name", "hc", "model", "cwd", "status", "last_active", "ctx_tokens", "compacted_at", "started", "ended", "snap",
   "waiter", "wt", "claude_pid", "role", "stay"]

instance : Row Agent where
  table := "agent"
  cols := Agent.columns
  nkey := 1
  enc a := [.text a.name, oS a.hc, oS a.model, oS a.cwd, oS (a.status.map (·.text)), oI a.last_active, oI a.ctx_tokens,
    oI a.compacted_at, oI a.started, oI a.ended, oS a.snap, oI a.waiter, oS a.wt, oI a.claude_pid, oS a.role, oS a.stay]
  dec v := do
    let c := cellAt Agent.columns v
    pure { name := ← (c 0).key, hc := ← (c 1).os, model := ← (c 2).os, cwd := ← (c 3).os,
           status := ← (c 4).get fun x => do (← x.os).mapM AgentStatus.ofText, last_active := ← (c 5).oi, ctx_tokens := ← (c 6).oi,
           compacted_at := ← (c 7).oi, started := ← (c 8).oi, ended := ← (c 9).oi,
           snap := ← (c 10).os, waiter := ← (c 11).oi, wt := ← (c 12).os, claude_pid := ← (c 13).oi,
           role := ← (c 14).os, stay := ← (c 15).os }

/-- One message (table msg). -/
structure Msg where
  id : Nat
  ts : Option Int := none
  frm : Option String := none
  dest : Option String := none
  body : Option String := none
  urgent : Option Int := some 0
  kind : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table msg, key columns first. -/
def Msg.columns : List String := ["id", "ts", "frm", "dest", "body", "urgent", "kind"]

instance : Row Msg where
  table := "msg"
  cols := Msg.columns
  nkey := 1
  enc m := [.int m.id, oI m.ts, oS m.frm, oS m.dest, oS m.body, oI m.urgent, oS m.kind]
  dec v := do
    let c := cellAt Msg.columns v
    pure { id := ← (c 0).id, ts := ← (c 1).oi, frm := ← (c 2).os, dest := ← (c 3).os,
           body := ← (c 4).os, urgent := ← (c 5).oi, kind := ← (c 6).os }

/-- How far an agent has read its messages (table cursor). -/
structure Cursor where
  agent : String
  last_msg_id : Option Int := some 0
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table cursor, key columns first. -/
def Cursor.columns : List String := ["agent", "last_msg_id"]

instance : Row Cursor where
  table := "cursor"
  cols := Cursor.columns
  nkey := 1
  enc c := [.text c.agent, oI c.last_msg_id]
  dec v := do
    let c := cellAt Cursor.columns v
    pure { agent := ← (c 0).key, last_msg_id := ← (c 1).oi }

/-- A path lock (table lock): keyed by its repo (the main worktree's toplevel) and the path relative to it. -/
structure Lock where
  repo : String := ""
  path : String
  agent : Option String := none
  reason : Option String := none
  since : Option Int := none
  lease_until : Option Int := none
  seen : Option Int := some 0
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table lock, key columns first. -/
def Lock.columns : List String := ["repo", "path", "agent", "reason", "since", "lease_until", "seen"]

instance : Row Lock where
  table := "lock"
  cols := Lock.columns
  nkey := 2
  enc l := [.text l.repo, .text l.path, oS l.agent, oS l.reason, oI l.since, oI l.lease_until, oI l.seen]
  dec v := do
    let c := cellAt Lock.columns v
    pure { repo := ← (c 0).key, path := ← (c 1).key, agent := ← (c 2).os, reason := ← (c 3).os,
           since := ← (c 4).oi, lease_until := ← (c 5).oi, seen := ← (c 6).oi }

/-- A conflict notice between two agents on a path (table conflict). -/
structure Conflict where
  a : String
  b : String
  path : String
  since : Option Int := none
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table conflict, key columns first. -/
def Conflict.columns : List String := ["a", "b", "path", "since"]

instance : Row Conflict where
  table := "conflict"
  cols := Conflict.columns
  nkey := 3
  enc c := [.text c.a, .text c.b, .text c.path, oI c.since]
  dec v := do
    let c := cellAt Conflict.columns v
    pure { a := ← (c 0).key, b := ← (c 1).key, path := ← (c 2).key, since := ← (c 3).oi }

/-- The last conflict state seen for a pair of agents (table pairkey). -/
structure Pairkey where
  a : String
  b : String
  key : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table pairkey, key columns first. -/
def Pairkey.columns : List String := ["a", "b", "key"]

instance : Row Pairkey where
  table := "pairkey"
  cols := Pairkey.columns
  nkey := 2
  enc p := [.text p.a, .text p.b, oS p.key]
  dec v := do
    let c := cellAt Pairkey.columns v
    pure { a := ← (c 0).key, b := ← (c 1).key, key := ← (c 2).os }

/-- A key-value setting (table meta). -/
structure Meta where
  k : String
  v : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table meta, key columns first. -/
def Meta.columns : List String := ["k", "v"]

instance : Row Meta where
  table := "meta"
  cols := Meta.columns
  nkey := 1
  enc m := [.text m.k, oS m.v]
  dec v := do
    let c := cellAt Meta.columns v
    pure { k := ← (c 0).key, v := ← (c 1).os }

/-- One line of the event log (table event). -/
structure Event where
  id : Nat
  ts : Option Int := none
  agent : Option String := none
  kind : Option String := none
  path : Option String := none
  data : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table event, key columns first. -/
def Event.columns : List String := ["id", "ts", "agent", "kind", "path", "data"]

instance : Row Event where
  table := "event"
  cols := Event.columns
  nkey := 1
  enc e := [.int e.id, oI e.ts, oS e.agent, oS e.kind, oS e.path, oS e.data]
  dec v := do
    let c := cellAt Event.columns v
    pure { id := ← (c 0).id, ts := ← (c 1).oi, agent := ← (c 2).os, kind := ← (c 3).os,
           path := ← (c 4).os, data := ← (c 5).os }

/-- A swarm worktree, who works in it and the repo it is a worktree of (table workspace). -/
structure Workspace where
  path : String
  agent : String
  branch : Option String := none
  base : Option String := none
  ro : Option Int := some 0
  /-- the main worktree of its repo; `''` when not known -/
  repo : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- The columns of table workspace, key columns first. -/
def Workspace.columns : List String := ["path", "agent", "branch", "base", "ro", "repo"]

instance : Row Workspace where
  table := "workspace"
  cols := Workspace.columns
  nkey := 2
  enc w := [.text w.path, .text w.agent, oS w.branch, oS w.base, oI w.ro, .text w.repo]
  dec v := do
    let c := cellAt Workspace.columns v
    pure { path := ← (c 0).key, agent := ← (c 1).key, branch := ← (c 2).os, base := ← (c 3).os,
           ro := ← (c 4).oi, repo := ← (c 5).key }

/-- One CI run watchd polled (table ci). -/
structure Ci where
  id : Nat
  sha : Option String := none
  status : Option RunStatus := none
  conclusion : Option Conclusion := none
  url : Option String := none
  created : Option String := none
  updated : Option String := none
  failed : Option String := none
  workflow : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- A run that finished and was not cancelled. -/
def Ci.finished (c : Ci) : Bool := c.status == some .completed && c.conclusion.any (· != .cancelled)

/-- The columns of table ci, key columns first. -/
def Ci.columns : List String := ["id", "sha", "status", "conclusion", "url", "created", "updated", "failed", "workflow"]

instance : Row Ci where
  table := "ci"
  cols := Ci.columns
  nkey := 1
  enc c := [.int c.id, oS c.sha, oS (c.status.map RunStatus.text), oS (c.conclusion.map Conclusion.text), oS c.url, oS c.created, oS c.updated, oS c.failed,
    oS c.workflow]
  dec v := do
    let c := cellAt Ci.columns v
    pure { id := ← (c 0).id, sha := ← (c 1).os, status := (← (c 2).os).map RunStatus.ofText, conclusion := (← (c 3).os).map Conclusion.ofText,
           url := ← (c 4).os, created := ← (c 5).os, updated := ← (c 6).os, failed := ← (c 7).os,
           workflow := ← (c 8).os }

end SwarmLean
