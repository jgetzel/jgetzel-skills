import SwarmLean.Db.Review
import SwarmLean.Lib.Spawn
import SwarmLean.Lib.Json

/-! Fresh-context review's IO (hpl review design, 2026-12-03): a repo's `review` settings, the reviewer's brief from
the templates in `swarm/review/`, and watchd's passes that file proposal reviews and spawn reviewers. -/

namespace SwarmLean.Review
open Tasks Agents

variable {m : Type → Type} [Monad m] [MonadExceptOf Exit m] [Store m] [Clock m] [Env m] [Fs m] [Proc m] [Git m] [Sys m]

/-- The `review` settings of `.claude/swarm.json` at the top of repo `top` (defaults: all off). -/
def cfgAt (top : String) : m Cfg := do
  let some j := Json.decode ((← Fs.read s!"{top}/.claude/swarm.json").getD "") | return {}
  let some r := Json.field j "review" | return {}
  let b (k : String) (x : Bool) : Bool := ((Json.field r k).bind (·.getBool?.toOption)).getD x
  let s (k : String) : Option String := (Json.field r k).bind Json.str?
  let n (k : String) (x : Nat) : Nat := ((Json.field r k).bind (·.getNat?.toOption)).getD x
  let dflt : Cfg := {}
  let labels := match Json.field r "skip_labels" with
    | some (.arr a) => a.toList.filterMap Json.str?
    | _ => dflt.skipLabels
  return { code := b "code" false, proposals := b "proposals" false, model := (s "model").getD dflt.model,
           modelIfSame := s "model_if_same", rounds := (s "rounds").getD dflt.rounds, cap := n "cap" dflt.cap,
           skipLabels := labels, generality := (s "generality").getD dflt.generality, batch := n "batch" dflt.batch }

/-- The settings of task `id`'s first repo, else of the folder's repo. -/
def cfgFor (id : Int) : m Cfg := do
  match (← Swarms.taskRepos id).head? with
  | some (r, _) => cfgAt r
  | none => match ← Workspaces.main (some (← Env.cwd)) with
    | some r => cfgAt r
    | none => return {}

/-- Template `name` of `swarm/review/`, its `{{key}}`s filled from `kv`. -/
def render (name : String) (kv : List (String × String)) : m String := do
  let here := (← Spawn.swarmHere).getD "."
  let t := (← Fs.read (joinPath here s!"review/{name}.md")).getD
    (s!"(swarm/review/{name}.md is missing)\n\n" ++ "\n".intercalate (kv.map fun (k, _) => s!"{k}: {"{{"}{k}{"}}"}"))
  return kv.foldl (fun t (k, v) => t.replace ("{{" ++ k ++ "}}") v) t

/-- A task as a review brief lists it: `#N State: title`. -/
def line (t : Task) : String := s!"#{d t.id} {t.status.name}: {cont (t.title.getD "")}"

/-- The commit task `id`'s last review looked at (its `review-open` event: `#N #R round k at <sha>`). -/
def prevSha (id : Int) : m (Option String) := do
  let evs ← Store.view [{ table := .event, cond := .and (.eq "kind" (.text "review-open")) (.pre "data" s!"#{d id} ") }] (·.events)
  return (evs.getLast?.bind (·.data)).bind fun s => (s.splitOn " at ").getLast?

/-- The brief of round `k` of task `r`'s code review at `sha` on `base`, under `cfg`; `db` holds every task. -/
def codeBody (db : Db) (cfg : Cfg) (r : Task) (k : Nat) (sha base : String) : m String := do
  let splits := (db.tasks.filter fun t => t.parent == some (r.id : Int) || (parentsOf t).contains r.id).map line
  let gen ← render s!"generality-{if cfg.generality == "diff" then "diff" else "tree"}" []
  let prior := changesRounds db r.id
  let rounds ← if cfg.rounds == "checklist" && !prior.isEmpty then
      render "rounds-checklist" [("round", toString k),
        ("items", "\n".intercalate (prior.map fun t => s!"- round #{d t.id}: {itemsOf t}")),
        ("prev", (← prevSha r.id).getD "the last round")]
    else pure ""
  render "code" [("id", d r.id), ("title", cont (r.title.getD "")), ("round", toString k), ("sha", sha), ("base", base),
    ("request", request r), ("splits", if splits.isEmpty then "none" else "\n" ++ "\n".intercalate (splits.map ("- " ++ ·))),
    ("generality", gen), ("rounds", rounds), ("cap", toString cfg.cap)]

/-- The brief of a proposal review of `ts`. -/
def proposalBody (ts : List Task) : m String :=
  render "proposal" [("tasks", "\n".intercalate (ts.map fun t => s!"- {line t}\n" ++ contBlock (request t)))]

/-- Files a proposal review for each batch of Proposed tasks of swarm `sw`'s repos with proposal review on, filed
since review started (`review_since`), while the swarm has reviewers (`limits --reviewers`); the ids filed. -/
def proposalPass (sw : String) (t : Int) : m (List Nat) := do
  let ks ← Store.view [Sels.metas KEYS] id
  let n := (metaNum ks "reviewers").getD 0
  let some since := metaNum ks "review_since" | return []
  if n ≤ 0 then return []
  let mut out := []
  for repo in ← Swarms.reposOf sw do
    let cfg ← cfgAt repo
    if !cfg.proposals then continue
    let ids ← Swarms.tasksOf repo
    let db ← Store.view [{ table := .task }] id
    for batch in pendingProposals db ids since cfg.batch do
      let body ← proposalBody batch
      let title := s!"Review proposals {idsText (batch.map fun x => (x.id : Int))}"
      let base := (batch.head?.bind (·.base))
      let rid ← Store.run (Txn.update [{ table := .task }] [.task] fun db =>
        -- a batch filed meanwhile (another pass) is left alone
        if batch.any fun x => !(openOf db x.id).isEmpty then (db, none)
        else let (db, r) := file t "swarm" PROPOSAL (batch.map fun x => (x.id : Int)) title body cfg.model base .medium db; (db, some r))
      if let some r := rid then
        Swarms.addTaskRepos r [(repo, none, some (← Bases.default (some repo)))]
        out := out ++ [r]
  return out

/-- Spawns a reviewer for each open review task of the swarm's repos (`mine`) waiting for one, while fewer than
`limits --reviewers` reviewers are live, within the agent max; the reviewers spawned. A launch that failed leaves the
task reserved for a reviewer again. -/
def spawnPass (comms : String) (mine : List Int) (minFreeGib : Float) (t : Int) : m (List String) := do
  let db ← Store.view [Sels.all .agent, { table := .task }, Sels.metas (Sels.LIMIT_KEYS ++ KEYS)] id
  let n := (metaNum db "reviewers").getD 0
  let live := (Agents.live db).map (·.name)
  let busy := (db.tasks.filter fun x => isReview x && x.status = .inProgress && x.owner.any live.contains).length
  let waiting := db.tasks.filter fun x => isReview x && x.status = .ready && x.assignee == some REVIEWER &&
    mine.contains (x.id : Int)
  let pre := (if comms.endsWith "comms" then String.ofList (comms.toList.take (comms.length - 5)) else comms ++ "-") ++ "rev"
  let num (s : String) : Option Nat :=
    if s.startsWith pre then let r := (s.drop pre.length).toString; if !r.isEmpty && r.all Char.isDigit then r.toNat? else none else none
  let mut top := ((db.agents.map (·.name) ++ db.skipped "agent").filterMap num).foldl max 0
  let mut spawned := []
  let mut k := busy
  for r in waiting do
    if (k : Int) ≥ n then break
    let free := match ← Machine.mem with | some (kb, _, _) => Float.ofInt kb / 1048576 | none => 1.0 / 0.0
    if free < minFreeGib then break
    top := top + 1
    let name := pre ++ toString top
    let a : Spawn.Args := { name, model := (py r.model).getD "opus", taskId := some (r.id : Int), role := some "reviewer" }
    let res ← tryCatchThe Exit (do return some (← Spawn.spawnE a)) fun _ => pure none
    match res with
    | some (.ok none) =>
      Store.run (Txn.exec [logStmt t (some name) "spawn" none (some s!"review #{d r.id}")])
      spawned := spawned ++ [name]; k := k + 1
    | _ =>
      Store.run (Txn.update [Sels.task r.id] [] fun db =>
        (db.set r.id fun x => if x.status = .ready && x.assignee.isNone then { x with state := .ready (some REVIEWER) } else x, ()))
      Store.run (Txn.exec [logStmt t (some name) "review-spawn-failed" none (some s!"#{d r.id}")])
      break
  return spawned

end SwarmLean.Review
