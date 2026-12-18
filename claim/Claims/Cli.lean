import Claims.Help
import Claims.Skill

/-! `claim`'s command line: `-h`, `--help`, `--version` and `--skill` alone, `help`, a command of the table, else the
show (no words, or a first word that is a flag) or `claim <name>` (a machine, or a plugin). -/

namespace Claims

/-- `claim` on a world `h`. -/
def cli (h : Host IO) (args : List String) : IO UInt32 := do
  let r ← match args with
    | ["-h"] | ["--help"] | ["help"] => do helpWithPlugins h; pure (.ok 0)
    | "help" :: name :: _ => (helpFor h name).run
    | ["--version"] => (versionCmd h []).run
    | ["--skill"] => do h.out Skill.text; pure (.ok 0)
    | name :: rest =>
      match (table.find? (·.name == name)).bind (·.run) with
      | some run => (run h rest).run
      | none => if name.startsWith "-" then (compute h args *> pure 0).run else (named h name args).run
    | [] => (compute h args *> pure 0).run
  match r with | .ok c => pure c | .error c => pure c

end Claims
