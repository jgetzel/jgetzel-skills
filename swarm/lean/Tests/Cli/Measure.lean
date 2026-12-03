import Tests.Cli.Fixture

/-! `task measure`: a task's commits on its base by trailer, subject or agent, lines per directory, renames, files that
crossed the size threshold, and measure.cmd. -/

namespace SwarmLean.Tests.Cli.Measure
open SwarmLean.Tests.Cli
open Lean (Json)

/-- A commit of `files` (path, text) in the fixture repo; its short sha. -/
def commit (t : T) (msg : String) (files : List (String × String)) : IO String := do
  for (p, s) in files do
    let path := s!"{t.repo}/{p}"
    if let some dir := (System.FilePath.mk path).parent then IO.FS.createDirAll dir
    put path s
  discard <| t.git t.repo ["add", "-A"]
  discard <| t.git t.repo ["commit", "-q", "-m", msg]
  return String.ofList ((strip (← t.git t.repo ["rev-parse", "HEAD"])).toList.take 12)

def nums (n : Nat) : String := "".intercalate ((List.range n).map fun i => s!"{i}\n")

/-- Tasks 1 (a's, claimed), 2 and 3; a file just under the threshold. -/
def setup (t : T) : IO Unit := do
  t.agent "a"
  for title in ["measured", "other", "third"] do t.sw_ "a" ["task", "add", title]
  discard <| commit t "seed" [("big.txt", nums 1990)]
  t.sw_ "a" ["task", "claim", "1"]
  t.q_ "update task set created_at=1 where id=1"

def test_rules_and_totals (t : T) : IO Unit := do
  setup t
  let c1 ← commit t "add one\n\nSwarm-Task: 1\nSwarm-Agent: a" [("src/x/one.txt", "1\n2\n")]
  let c2 ← commit t "fix #1 thing" [("src/x/two.txt", "1\n2\n3\n")]
  let c3 ← commit t "tidy\n\nSwarm-Agent: a" [("src/y/three.txt", "1\n")]
  let c4 ← commit t "follow #1 up\n\nSwarm-Task: 2" [("src/x/four.txt", "1\n")]
  let c5 ← commit t "not #10" [("src/x/five.txt", "1\n")]
  IO.FS.createDirAll s!"{t.repo}/src"
  discard <| t.git t.repo ["mv", "b.txt", "src/b.txt"]
  let c6 ← commit t "move b\n\nSwarm-Task: 3, 1" []
  discard <| commit t "grow\n\nSwarm-Agent: a\nSwarm-Task: 1" [("big.txt", nums 2010)]
  let out := (← t.sw "a" ["task", "measure", "1"]).stdout
  has out "#1 measure on main: 5 commits counted"
  has out s!"{c1} trailer add one"
  has out s!"{c2} subject fix #1 thing"
  has out s!"{c3} agent tidy"
  has out s!"{c4} subject follow #1 up (ambiguous: not counted)"
  hasnt out c5
  has out s!"{c6} trailer move b"
  has out "lines by directory (depth 2):\n  . +20 -0\n  src/x +5 -0\n  src/y +1 -0"
  has out "renamed b.txt -> src/b.txt (+0 -0)"
  has out "crossed 2000 lines:\n  big.txt: 1990 -> 2010"
  hasnt out "four.txt"
  let j := (Json.parse (← t.sw "a" ["task", "measure", "1", "--json"]).stdout).toOption.getD .null
  eq (j.f "commits").len 6
  eq ((j.f "dirs").len) 3
  eq (((j.f "crossed").len)) 1
  eq (((j.f "renames").len)) 1
  eq (j.f "cmd") Json.null

def test_config (t : T) : IO Unit := do
  setup t
  let c1 ← commit t "one\n\nSwarm-Task: 1" [("src/x/one.txt", "1\n2\n")]
  discard <| commit t "two\n\nSwarm-Task: 1" [("src/y/two.txt", "1\n")]
  IO.FS.createDirAll s!"{t.repo}/.claude"
  put s!"{t.repo}/.claude/swarm.json" "{\"measure\": {\"depth\": 1, \"threshold\": 5, \"cmd\": \"echo from=$SWARM_MEASURE_FROM to=$SWARM_MEASURE_TO task=$SWARM_TASK; pwd\"}}"
  let out := (← t.sw "a" ["task", "measure", "1"]).stdout
  has out "lines by directory (depth 1):\n  src +3 -0"
  has out "measure.cmd:\nfrom="
  has out s!"task=1"
  let from_ := strip (← t.git t.repo ["rev-parse", s!"{c1}^"])
  has out "to="
  has out (String.ofList (from_.toList.take 12))

def tests : List Case := [
  ("rules and totals", test_rules_and_totals),
  ("measure config", test_config)]

end SwarmLean.Tests.Cli.Measure
