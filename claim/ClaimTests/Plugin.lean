import ClaimTests.Cli

/-! Plugins: `claim <name> …` runs the first executable `claim-<name>` on PATH, with its arguments, streams and exit code, and
no environment of claim's own; a command of claim's is never shadowed. The built `claim` runs here, so the streams are real. -/

namespace Claims.Tests.Plugin
open Claims Claims.Tests Claims.Tests.Cli

#guard okPluginName "foo-2"
#guard !okPluginName "Foo"
#guard !okPluginName "-foo"
#guard !okPluginName "a_b"
#guard !okPluginName ""

/-- A plugin runs with its arguments exactly, its stdout and stderr and its exit code, and the environment it would have
had without claim; `claim -h` lists it, `claim help foo` runs its own help. -/
def test_plugin_runs_with_args_and_exit_code (t : T) : IO Unit := do
  let b ← bin
  discard <| script t "claim-foo" "if [ \"$1\" = --help ]; then echo foo-help; exit 0; fi\necho \"args: $#: $*\"\necho oops >&2\nexit 7\n"
  let r ← t.exec [b, "foo", "a", "b c", "--json", "-x"]
  eq r.code 7; eq r.stdout "args: 4: a b c --json -x\n"; eq r.stderr "oops\n"
  let h ← t.exec [b, "-h"]
  has h.stdout "claim: sized claims"; has h.stdout s!"Plugins (an executable claim-<name>"; has h.stdout s!"  foo  {t.d}/bin/claim-foo\n"
  has (← t.exec [b, "help"]).stdout s!"  foo  {t.d}/bin/claim-foo\n"
  let r ← t.exec [b, "help", "foo"]
  eq r.code 0; eq r.stdout "foo-help\n"
  let r ← t.exec [b, "help", "nosuch"]
  eq r.code 2; has r.stderr "no command or plugin nosuch"
  has (← t.exec [b, "help", "run"]).stdout "claim run [--on M|any]"
  -- the plugin's environment is the caller's: nothing of claim's own
  discard <| script t "claim-env" "env | grep -v '^_=' | sort\n"
  let direct ← t.exec [t.d ++ "/bin/claim-env"]
  let via ← t.exec [b, "env"]
  eq via.code 0; eq via.stdout direct.stdout
  -- its input is claim's
  discard <| script t "claim-cat" "cat\n"
  eq (← t.exec [b, "cat"] (input := some "from stdin\n")).stdout "from stdin\n"

/-- A plugin named like a command of claim's is never run for it; `claim help` shows the command's help. -/
def test_plugin_cannot_shadow_a_command (t : T) : IO Unit := do
  let b ← bin
  for n in ["run", "show", "take", "wait", "log", "drain", "help", "op", "cap", "on", "off", "renew", "drop", "reserve", "supervise"] do
    discard <| script t ("claim-" ++ n) "echo SHADOW; exit 99\n"
  let r ← t.exec [b, "run", "--cores", "1", "--", "echo", "real"]
  eq r.code 0; eq r.stdout "real\n"
  let r ← t.exec [b, "show"]
  eq r.code 0; hasnt r.stdout "SHADOW"
  hasnt (← t.exec [b, "help"]).stdout "SHADOW"
  hasnt (← t.exec [b, "help", "run"]).stdout "SHADOW"
  eq (← t.exec [b, "take", "--no-wait", "--id", "x"]).code 0
  eq (← t.exec [b, "drop", "x"]).code 0

/-- The first `claim-<name>` on PATH runs; a file that is not executable, or a name outside `[a-z0-9-]+`, is none. A machine of
the settings is shown, not run as a plugin. -/
def test_plugin_lookup (t : T) : IO Unit := do
  let b ← bin
  mkdir (t.d ++ "/second")
  put (t.d ++ "/second/claim-dup") "#!/bin/sh\necho second\n"
  discard <| t.exec ["chmod", "+x", t.d ++ "/second/claim-dup"]
  discard <| script t "claim-dup" "echo first\n"
  put (t.d ++ "/bin/claim-plain") "#!/bin/sh\necho plain\n"
  discard <| script t "claim-Upper" "echo upper\n"
  discard <| script t "claim-a_b" "echo underscore\n"
  let path := some (t.d ++ "/bin:" ++ t.d ++ "/second:" ++ (← IO.getEnv "PATH").getD "")
  eq (← t.exec [b, "dup"] (env := [("PATH", path)])).stdout "first\n"
  let r ← t.exec [b, "dup"] (env := [("PATH", some (t.d ++ "/second:" ++ t.d ++ "/bin:" ++ (← IO.getEnv "PATH").getD ""))])
  eq r.stdout "second\n"
  has (← t.exec [b, "-h"]).stdout s!"  dup  {t.d}/bin/claim-dup\n"
  for n in ["plain", "Upper", "a_b"] do
    let r ← t.exec [b, n]
    eq r.code 2; has r.stderr s!"unknown command {n}: "; hasnt r.stdout "plain"
  hasnt (← t.exec [b, "-h"]).stdout "claim-plain"
  hasnt (← t.exec [b, "-h"]).stdout "claim-Upper"
  -- a machine of the settings wins over a plugin of its name
  discard <| script t "claim-laptop" "echo PLUGIN; exit 99\n"
  oneDeadMachine t
  let r ← t.exec [b, "laptop"]
  eq r.code 0; hasnt r.stdout "PLUGIN"; has r.stdout "laptop: "

/-- A name that is neither a command, a machine nor a plugin is a usage error, 2, that says so. -/
def test_plugin_an_unknown_name_is_a_usage_error (t : T) : IO Unit := do
  let b ← bin
  let r ← t.exec [b, "nosuchthing", "x"]
  eq r.code 2
  has r.stderr s!"claim: unknown command nosuchthing: no machine nosuchthing: {t.d}/.config/claim/config.toml does not exist, and no claim-nosuchthing on PATH"
  eq r.stdout ""
  oneDeadMachine t
  let r ← t.exec [b, "nosuchthing"]
  eq r.code 2; has r.stderr s!"no machine nosuchthing in {t.d}/.config/claim/config.toml, and no claim-nosuchthing on PATH"
  put (t.d ++ "/.config/claim/config.toml") "machines = [\n"
  let r ← t.exec [b, "nosuchthing"]
  eq r.code 1; has r.stderr "config.toml"
  discard <| script t "claim-nosuchthing" "echo ran\n"
  eq (← t.exec [b, "nosuchthing"]).stdout "ran\n"

def tests : List Case := [
  ("test_plugin_runs_with_args_and_exit_code", test_plugin_runs_with_args_and_exit_code),
  ("test_plugin_cannot_shadow_a_command", test_plugin_cannot_shadow_a_command),
  ("test_plugin_lookup", test_plugin_lookup),
  ("test_plugin_an_unknown_name_is_a_usage_error", test_plugin_an_unknown_name_is_a_usage_error)]

end Claims.Tests.Plugin
