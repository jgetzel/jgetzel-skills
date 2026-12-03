import SwarmLean.Lib.Bases

/-! `swarm task measure N`: what a task's commits changed on its base, found by their trailers, subjects and agent, and
which files crossed a size threshold. Read-only. -/

namespace SwarmLean.Measure
open Lean (Json toJson)

/-- The empty tree: the "before" of a root commit. -/
def EMPTY_TREE : String := "4b825dc642cb6eb9a060e54bf8d69288fbee4904"

/-- One file's line in `git log --numstat -M`: lines added and deleted, the path now, the path before when renamed. -/
structure Change where
  added : Int
  deleted : Int
  path : String
  old : Option String := none

/-- A commit of the log. -/
structure Commit where
  sha : String
  ts : Int
  msg : String
  changes : List Change

/-- A commit the task's rules matched: the rule, and whether another task's trailer makes it ambiguous (not counted). -/
structure Hit where
  sha : String
  rule : String
  subject : String
  ambiguous : Bool

/-- A rename inside a counted commit, with its lines. -/
structure Rename where
  old : String
  new : String
  added : Int
  deleted : Int

/-- A file that crossed the threshold between the first counted commit's parent and the last counted commit. -/
structure Crossing where
  path : String
  before : Nat
  after : Nat

/-- A measure.cmd run: its exit code and output. -/
structure CmdRun where
  code : UInt32
  output : String

/-- Everything `task measure` prints. -/
structure Report where
  id : Int
  ref : String
  depth : Nat
  threshold : Nat
  hits : List Hit
  dirs : List (String × Int × Int)
  renames : List Rename
  crossed : List Crossing
  cmd : Option CmdRun

/-- The ids of task trailers `key: 12, 14` in a message. -/
def trailerIds (msg key : String) : List Int :=
  (msg.splitOn "\n").flatMap fun l =>
    if l.startsWith (key ++ ":") then
      (words ((String.ofList (l.toList.drop (key.length + 1))).map fun c => if c == ',' || c == '#' then ' ' else c)).filterMap (·.toInt?)
    else []

/-- The values of trailer lines `key: value` in a message. -/
def trailerVals (msg key : String) : List String :=
  (msg.splitOn "\n").filterMap fun l =>
    if l.startsWith (key ++ ":") then some (strip (String.ofList (l.toList.drop (key.length + 1)))) else none

/-- Does the subject name `#n` as a whole number (not #n0)? -/
def namesTask (subject : String) (n : Int) : Bool :=
  ((subject.splitOn "#").drop 1).any fun p =>
    let ds := p.toList.takeWhile Char.isDigit
    String.ofList ds == toString n && !((p.toList.drop ds.length).head?.any fun c => c.isAlphanum || c == '_')

/-- The rule that matches commit `c` to task `n` (owner `owner`, claimed in `window`), with its subject. -/
def rule (c : Commit) (n : Int) (owner : Option String) (window : Option (Int × Int)) : Option String :=
  let subject := ((c.msg.splitOn "\n").headD "")
  if (trailerIds c.msg "Swarm-Task").contains n then some "trailer"
  else if namesTask subject n then some "subject"
  else if owner.any (trailerVals c.msg "Swarm-Agent").contains && window.any (fun (lo, hi) => lo ≤ c.ts && c.ts ≤ hi) then some "agent"
  else none

/-- `pre{old => new}post` or `old => new` as numstat prints a rename: (old, new). -/
def splitRename (p : String) : Option (String × String) :=
  let fix (s : String) : String :=
    let t := s.replace "//" "/"
    if t.startsWith "/" then String.ofList (t.toList.drop 1) else t
  match p.splitOn "{" with
  | [pre, rest] =>
    match rest.splitOn "}" with
    | [inner, post] =>
      match inner.splitOn " => " with
      | [o, n] => some (fix (pre ++ o ++ post), fix (pre ++ n ++ post))
      | _ => none
    | _ => none
  | _ => match p.splitOn " => " with
    | [o, n] => some (o, n)
    | _ => none

/-- A numstat line (a binary file counts 0). -/
def parseChange (l : String) : Option Change :=
  match l.splitOn "\t" with
  | [a, d, p] =>
    let n (s : String) : Int := (s.toNat?.map Int.ofNat).getD 0
    match splitRename p with
    | some (o, nw) => some { added := n a, deleted := n d, path := nw, old := some o }
    | none => some { added := n a, deleted := n d, path := p }
  | _ => none

/-- The commits of `git log --reverse --numstat --format=%x01%H%x02%ct%x02%B%x02` output. -/
def parseLog (out : String) : List Commit :=
  ((out.splitOn "\x01").drop 1).filterMap fun chunk =>
    match chunk.splitOn "\x02" with
    | [sha, ts, msg, rest] =>
      some { sha := strip sha, ts := (strip ts).toInt?.getD 0, msg := strip msg,
             changes := ((rest.splitOn "\n").filterMap parseChange) }
    | _ => none

/-- The directory of `path` cut to `depth` components, `.` for a file at the top. -/
def dirOf (depth : Nat) (path : String) : String :=
  match ((path.splitOn "/").dropLast).take depth with
  | [] => "."
  | c => "/".intercalate c

/-- Adds `(a, d)` to the entry of `k`. -/
def bump (l : List (String × Int × Int)) (k : String) (a d : Int) : List (String × Int × Int) :=
  if l.any (·.1 == k) then l.map fun (k', a', d') => if k' == k then (k', a' + a, d' + d) else (k', a', d')
  else l ++ [(k, a, d)]

/-- The lines of a file's text. -/
def lineCount (s : String) : Nat :=
  (s.toList.filter (· == '\n')).length + (if s.isEmpty || s.endsWith "\n" then 0 else 1)

/-- The file paths the counted commits touched, each as (path at the end, path at the start). -/
def tracked (cs : List Commit) : List (String × String) :=
  cs.foldl (init := []) fun acc c => c.changes.foldl (init := acc) fun acc ch =>
    match ch.old with
    | some o => if acc.any (·.1 == o) then acc.map fun (cur, orig) => if cur == o then (ch.path, orig) else (cur, orig)
                else acc ++ [(ch.path, o)]
    | none => if acc.any (·.1 == ch.path) then acc else acc ++ [(ch.path, ch.path)]

/-- `measure` in `.claude/swarm.json`. -/
def config (top : String) {m : Type → Type} [Monad m] [Fs m] : m Json := do
  match ((← Fs.read s!"{top}/.claude/swarm.json").bind Json.decode).bind (Json.field · "measure") with
  | some c@(.obj _) => return c
  | _ => return Json.mkObj []

variable {m : Type → Type} [Monad m] [Git m] [Proc m] [Fs m] [Env m] [Sys m]

/-- The lines of `path` at `rev` (0 when absent). -/
def linesAt (rev path : String) (cwd : Option String) : m Nat := do
  return ((← Git.git ["show", "--end-of-options", rev ++ ":" ++ path] cwd).map lineCount).getD 0

/-- Measures task `r` in `repo` (none: here) on `base`, at `now`. -/
def measure (r : Task) (repo : Option String) (base : String) (now : Int) : m Report := do
  let ref ← Bases.ref base repo
  let top := (← Git.git ["rev-parse", "--show-toplevel"] repo).map strip
  let cfg ← match top with | some t => config t | none => pure (Json.mkObj [])
  let depth := ((Json.fint cfg "depth").bind (·.toNat?)).getD 2
  let threshold := ((Json.fint cfg "threshold").bind (·.toNat?)).getD 2000
  let since := match pyI r.created_at with | some t => ["--since=@" ++ toString t] | none => []
  let log := (← Git.git (["log", "--reverse", "--numstat", "-M", "--format=%x01%H%x02%ct%x02%B%x02"] ++ since ++ ["--end-of-options", ref]) repo).getD ""
  let owner := py r.assignee
  let window := r.first_claimed_at.map fun lo => (lo, r.done_at.getD now)
  let hits := (parseLog log).filterMap fun c => (rule c r.id owner window).map fun rl =>
    (c, { sha := c.sha, rule := rl, subject := (c.msg.splitOn "\n").headD "",
          ambiguous := rl != "trailer" && !(trailerIds c.msg "Swarm-Task").isEmpty : Hit })
  let counted := (hits.filter (!·.2.ambiguous)).map (·.1)
  let mut tot : List (String × Int × Int) := []
  let mut renames : List Rename := []
  for c in counted do
    for ch in c.changes do
      match ch.old with
      | some o => renames := renames ++ [{ old := o, new := ch.path, added := ch.added, deleted := ch.deleted }]
      | none => tot := bump tot (dirOf depth ch.path) ch.added ch.deleted
  let dirs := tot.mergeSort fun a b => compare a.1 b.1 != .gt
  let mut crossed : List Crossing := []
  let mut cmd : Option CmdRun := none
  if let (some first, some last) := (counted.head?, counted.getLast?) then
    let from_ := match ← Git.git ["rev-parse", "--verify", "-q", "--end-of-options", first.sha ++ "^"] repo with
      | some p => strip p
      | none => EMPTY_TREE
    for (cur, orig) in tracked counted do
      let before ← linesAt from_ orig repo
      let after ← linesAt last.sha cur repo
      if (before < threshold) != (after < threshold) then crossed := crossed ++ [{ path := cur, before, after }]
    if let some line := (Json.fstr cfg "cmd").filter (· ≠ "") then
      let o ← Sys.exec ["sh", "-c", line] { cwd := top, merge := true, env := [
        ("SWARM_MEASURE_FROM", some from_), ("SWARM_MEASURE_TO", some last.sha), ("SWARM_TASK", some (toString r.id))] }
      cmd := some { code := o.code, output := o.stdout }
  return { id := r.id, ref, depth, threshold, hits := hits.map (·.2), dirs, renames, crossed, cmd }

/-- The report as `task measure` prints it. -/
def text (r : Report) : String :=
  let head := s!"#{r.id} measure on {r.ref}: {(r.hits.filter (!·.ambiguous)).length} commits counted"
  let hits := r.hits.map fun h =>
    s!"  {String.ofList (h.sha.toList.take 12)} {h.rule} {h.subject}{if h.ambiguous then " (ambiguous: not counted)" else ""}"
  let dirs := if r.dirs.isEmpty then [] else
    s!"lines by directory (depth {r.depth}):" :: r.dirs.map fun (k, a, d) => s!"  {k} +{a} -{d}"
  let renames := r.renames.map fun x => s!"renamed {x.old} -> {x.new} (+{x.added} -{x.deleted})"
  let crossed := if r.crossed.isEmpty then [] else
    s!"crossed {r.threshold} lines:" :: r.crossed.map fun x => s!"  {x.path}: {x.before} -> {x.after}"
  let cmd := match r.cmd with
    | some c => ["measure.cmd" ++ (if c.code == 0 then ":" else s!" (exit {c.code}):"), strip c.output]
    | none => []
  "\n".intercalate (head :: hits ++ dirs ++ renames ++ crossed ++ cmd)

/-- The report as JSON. -/
def json (r : Report) : Json :=
  Json.mkObj [("id", toJson r.id), ("base", toJson r.ref), ("depth", toJson r.depth), ("threshold", toJson r.threshold),
    ("commits", toJson (r.hits.map fun h => Json.mkObj [("sha", toJson h.sha), ("rule", toJson h.rule),
      ("subject", toJson h.subject), ("counted", toJson !h.ambiguous)])),
    ("dirs", toJson (r.dirs.map fun (k, a, d) => Json.mkObj [("dir", toJson k), ("added", toJson a), ("deleted", toJson d)])),
    ("renames", toJson (r.renames.map fun x => Json.mkObj [("from", toJson x.old), ("to", toJson x.new),
      ("added", toJson x.added), ("deleted", toJson x.deleted)])),
    ("crossed", toJson (r.crossed.map fun x => Json.mkObj [("path", toJson x.path), ("before", toJson x.before),
      ("after", toJson x.after)])),
    ("cmd", match r.cmd with
      | some c => Json.mkObj [("code", toJson c.code.toNat), ("output", toJson c.output)]
      | none => .null)]

end SwarmLean.Measure
