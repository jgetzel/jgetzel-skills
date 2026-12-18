import Claims.Help
import Claims.Skill

/-! `claim`'s command line: `-h`, `--help`, `--version` and `--skill` alone; else the command its first positional word names,
the global flags anywhere before the words it passes on; else the show (no such word, or a machine after a flag) or
`claim <name>` (a machine, or a plugin). -/

namespace Claims

/-- The flags of any command that take a value. -/
def valuedFlags : List String := GLOBAL ++ table.flatMap (·.flags.valued)

/-- The first word of a command line that is no flag or a flag's value, before `--`, and the words around it. -/
def commandWord : List String → Option (String × List String)
  | [] => none
  | x :: rest =>
    if x == "--" then none
    else if !x.startsWith "-" then some (x, rest)
    else if valuedFlags.contains x then
      match rest with
      | v :: rest => (commandWord rest).map fun (w, ws) => (w, x :: v :: ws)
      | [] => none
    else (commandWord rest).map fun (w, ws) => (w, x :: ws)

/-- `claim` on a world `h`. -/
def cli (h : Host IO) (args : List String) : IO UInt32 := do
  let r ← match args with
    | ["-h"] | ["--help"] => do helpWithPlugins h; pure (.ok 0)
    | ["--version"] => (versionCmd h {}).run
    | ["--skill"] => do h.out Skill.text; pure (.ok 0)
    | _ =>
      match commandWord args with
      | some (name, words) =>
        match table.find? (·.name == name) with
        | some c => (c.invoke h words).run
        | none => if args.head? == some name then (named h name args).run else (showCommand.invoke h args).run
      | none => (showCommand.invoke h args).run
  match r with | .ok c => pure c | .error c => pure c

end Claims
