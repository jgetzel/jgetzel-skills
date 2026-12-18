import ClaimTests.Cli

/-! `claim --skill`: the manual names only commands, flags and placeholders that `claim -h` has, and `claim/SKILL.md` is it. -/

namespace Claims.Tests.Skill
open Claims Claims.Tests Claims.Tests.Cli

/-- The `--flag` words of a text, without the backticks or brackets before them and the punctuation after them. -/
def flagsOf (s : String) : List String :=
  (words s).filterMap fun w =>
    let f := String.ofList ((w.toList.dropWhile fun c => c == '`' || c == '(').takeWhile fun c => c.isLower || c == '-')
    if f.startsWith "--" && f.length > 2 then some f else none

/-- The `{name}` words of a text (a name of lower case letters). -/
def bracesOf (s : String) : List String :=
  (s.splitOn "{").drop 1 |>.filterMap fun r =>
    let n := String.ofList (r.toList.takeWhile Char.isLower)
    if !n.isEmpty && (r.drop n.length).startsWith "}" then some n else none

/-- The command of each line of a fenced code block that starts with `claim`. -/
def commandsOf (s : String) : List String :=
  ((splitlines s).foldl (init := (false, ([] : List String))) fun (code, cs) l =>
    if l.startsWith "```" then (!code, cs)
    else match code, words l with
      | true, "claim" :: c :: _ => (code, if c.startsWith "-" then cs else cs ++ [c])
      | _, _ => (code, cs)).2

#guard flagsOf "use --keep, or `--no-wait`. -j is not one; -- ends (--cores) `-f`" == ["--keep", "--no-wait", "--cores"]
#guard bracesOf "{cores} and {{x}} and {v,machine} and {mem}" == ["cores", "x", "mem"]
#guard commandsOf "claim keeps\n```sh\nclaim run --on any\nclaim: x\nclaim -h\nclaim show\n```\nclaim take" == ["run", "show"]

/-- Every command, flag and placeholder the manual mentions is in the help; it is short, plain, and names no product. -/
def test_skill_mentions_only_what_the_help_has (_ : T) : IO Unit := do
  let s := Skill.text
  if (splitlines s).length > 120 then fail s!"the manual is {(splitlines s).length} lines"
  for f in (flagsOf s).eraseDups do
    unless subIn help f do fail s!"the manual mentions {f}, which claim -h does not"
  for c in (commandsOf s).eraseDups do
    unless commands.contains c do fail s!"the manual runs claim {c}, which is no command"
    unless subIn help s!"claim {c}" || ["show", "run"].contains c do fail s!"claim -h has no claim {c}"
  for p in (bracesOf s).eraseDups do
    unless Wrap.names.contains p do fail s!"the manual uses {p}, which is no placeholder"
  for p in Wrap.names do has s s!"{p}"
  for name in ["Claude", "swarm", "hc ", "nix", "worktree", "Anthropic", "herdr"] do hasnt s name
  for code in ["0", "1", "2", "75", "255", "127"] do has s s!"\n- {code}: "
  for w in ["take", "run --claim", "--keep", "--on any", "--detach", "wait", "log", "show", "--json", "-j{cores}", "{mem}"] do has s w

/-- The built `claim` prints the manual, and nothing else, for `--skill`. -/
def test_skill_is_printed (t : T) : IO Unit := do
  let r ← t.exec [← bin, "--skill"]
  eq r.code 0; eq r.stdout (Skill.text ++ "\n"); eq r.stderr ""
  has (← t.exec [← bin, "-h"]).stdout "claim --skill"
  eq (← exists_ (t.d ++ "/.state/claim")) false
  eq (← exists_ (t.d ++ "/.config")) false

/-- `claim/SKILL.md` is the skill: a frontmatter that names it and says when to load it, then exactly what `claim --skill`
prints. -/
def test_skill_md_is_the_printed_manual (t : T) : IO Unit := do
  let some dir := (← IO.appPath).parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent) | fail "no claim directory"
  let md ← IO.FS.readFile (dir / "SKILL.md")
  let [front, body] := md.splitOn "\n---\n\n" | fail "SKILL.md: no frontmatter, or more than one"
  unless front.startsWith "---\nname: claim\ndescription: \"" && front.endsWith "\"" do fail s!"SKILL.md's frontmatter: {front}"
  has front "Use before"
  eq body (← t.exec [← bin, "--skill"]).stdout "SKILL.md after its frontmatter is not what claim --skill prints"

def tests : List Case := tests%

end Claims.Tests.Skill
