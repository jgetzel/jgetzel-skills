import ClaimTests.Harness
import Claims.Config

/-! The settings file's parser, how settings resolve, and the transport command line. -/

namespace Claims.Tests.Config
open Claims Claims.Config Claims.Tests

def lines (l : List String) : String := "\n".intercalate l ++ "\n"

def ok (text : String) : IO Parsed :=
  match parse "c.toml" text with
  | .ok f => pure f
  | .error e => fail s!"parse failed: {e}"

def bad (text want : String) : IO Unit :=
  match parse "c.toml" text with
  | .ok _ => fail s!"parsed, wanted the error {want.quote}"
  | .error e => eq e want

def test_empty_file_is_all_defaults (_ : T) : IO Unit := do
  eq (← ok "") {}
  eq (← ok (lines ["# only a comment", "", "   # and another"])) {}
  eq (resolve none {} none) (resolve (some {}) {} none)

def test_every_value_type (_ : T) : IO Unit := do
  let f ← ok (lines ["machines = [\"a\", 'b']", "transport = 'ssh {host}'", "remote = \"/opt/claim\"", "cores = 6",
    "mem = \"1.5G\"", "poll = \"500ms\"", "steady = \"3m\"", "nice = false", "limit = false"])
  let want : Parsed :=
    { machines := some ["a", "b"], transport := some "ssh {host}", remote := some "/opt/claim", cores := some 6,
      memKib := some 1572864, pollMs := some 500, steadyS := some 180, nice := some false, limit := some false }
  eq f want

def test_sizes_and_durations (_ : T) : IO Unit := do
  eq (← ok "mem = \"512M\"").memKib (some 524288)
  eq (← ok "mem = \"100K\"").memKib (some 100)
  eq (← ok "mem = \"4\"").memKib (some 4194304)
  eq (← ok "poll = \"5s\"").pollMs (some 5000)
  eq (← ok "poll = \"1h\"").pollMs (some 3600000)
  eq (← ok "steady = \"2m\"").steadyS (some 120)
  eq (← ok "steady = \"90s\"").steadyS (some 90)
  eq (← ok "steady = \"0s\"").steadyS (some 0)

def test_arrays_span_lines (_ : T) : IO Unit := do
  let f ← ok (lines ["machines = [", "  \"a\", # first", "  'b',", "", "  \"c\",", "]", "cores = 3"])
  eq f.machines (some ["a", "b", "c"])
  eq f.cores (some 3)
  eq (← ok "machines = []").machines (some [])
  eq (← ok "machines = [\"a\"]").machines (some ["a"])

def test_comments_and_blanks (_ : T) : IO Unit := do
  let f ← ok (lines ["  # c", "cores = 3 # three", "", "\tnice=true", "[machine.m] # t", "host = \"h\"  # h"])
  eq f.cores (some 3)
  eq f.nice (some true)
  eq f.tables [("m", { host := some "h" })]
  eq (← ok "cores = 3\r\nmem = \"1G\"\r\n").memKib (some 1048576)

def test_string_escapes (_ : T) : IO Unit := do
  eq (← ok "transport = \"a\\tb\\n\\\"q\\\" \\\\ \\u00e9 \\U0001F600\"").transport (some "a\tb\n\"q\" \\ é 😀")
  eq (← ok "transport = 'a\\tb \"q\"'").transport (some "a\\tb \"q\"")

def test_machine_tables (_ : T) : IO Unit := do
  let f ← ok (lines ["cores = 3", "[machine.big]", "host = \"big.example\"", "transport = \"mosh {host}\"",
    "[machine.\"odd name\"]", "remote = \"~/bin/claim\"", "[ machine . 'x.y' ]"])
  eq f.cores (some 3)
  eq f.tables [("big", { host := some "big.example", transport := some "mosh {host}" }),
    ("odd name", { remote := some "~/bin/claim" }), ("x.y", {})]

def test_error_unknown_key (_ : T) : IO Unit := do
  bad (lines ["cores = 2", "", "corse = 3"]) "c.toml:3: unknown key corse"
  bad (lines ["[machine.a]", "mem = \"1G\""]) "c.toml:2: unknown key mem in a [machine.NAME] table (host, transport or remote)"

def test_error_wrong_type (_ : T) : IO Unit := do
  bad "cores = \"2\"" "c.toml:1: cores: expected an integer, got a string"
  bad (lines ["", "mem = 2"]) "c.toml:2: mem: expected a string, got an integer"
  bad "nice = \"yes\"" "c.toml:1: nice: expected a boolean, got a string"
  bad "machines = \"a\"" "c.toml:1: machines: expected an array of strings, got a string"
  bad "remote = [\"a\"]" "c.toml:1: remote: expected a string, got an array"
  bad "machines = [1]" "c.toml:1: expected a string"
  bad "[machine.a]\nhost = true" "c.toml:2: host: expected a string, got a boolean"

def test_error_bad_values (_ : T) : IO Unit := do
  bad "cores = 0" "c.toml:1: cores: not a count: 0"
  bad "mem = \"lots\"" "c.toml:1: mem: not a size (a number with K, M or G): lots"
  bad "poll = \"5\"" "c.toml:1: poll: not a duration (a count with ms, s, m or h): 5"
  bad "steady = \"1500ms\"" "c.toml:1: steady: not a whole number of seconds: 1500ms"
  bad "poll = \"0s\"" "c.toml:1: poll: not a duration (a count with ms, s, m or h): 0s"
  bad "machines = [\"here\"]" "c.toml:1: machines: here names this machine"
  bad "[machine.here]" "c.toml:1: [machine.here]: here names this machine"
  bad "machines = [\"a\", \"v\"]" "c.toml:1: machines: v is the version in claim's JSON"
  bad "[machine.v]" "c.toml:1: [machine.v]: v is the version in claim's JSON"
  bad "cores = x" "c.toml:1: expected a string, integer, boolean or array, got \"x\""
  bad "cores =" "c.toml:1: expected a value"

def test_error_syntax (_ : T) : IO Unit := do
  bad "cores 2" "c.toml:1: expected = after key cores"
  bad "= 2" "c.toml:1: expected a key or a [machine.NAME] table"
  bad "cores = 2 3" "c.toml:1: expected end of line"
  bad (lines ["", "", "transport = \"abc"]) "c.toml:3: unterminated string"
  bad "transport = \"a\\qb\"" "c.toml:1: bad escape in string (expected \\b \\t \\n \\f \\r \\\" \\\\ \\uXXXX or \\UXXXXXXXX)"
  bad (lines ["machines = [", "  \"a\"", "  \"b\"", "]"]) "c.toml:3: expected , or ] in an array of strings"
  bad "machines = [\"a\"" "c.toml:1: expected , or ] in an array of strings"
  bad "[machine.a" "c.toml:1: expected [machine.NAME]"
  bad "[other.a]" "c.toml:1: expected [machine.NAME]"
  bad "[machine.\"\"]" "c.toml:1: a machine name is empty"
  bad "machines = [\"\"]" "c.toml:1: machines: a machine name is empty"

def test_error_duplicates (_ : T) : IO Unit := do
  bad (lines ["cores = 2", "mem = \"1G\"", "cores = 3"]) "c.toml:3: duplicate key cores"
  bad (lines ["[machine.a]", "host = \"x\"", "host = \"y\""]) "c.toml:3: duplicate key host"
  bad (lines ["[machine.a]", "", "[machine.b]", "[machine.a]"]) "c.toml:4: duplicate table [machine.a]"
  bad (lines ["[machine.a]", "[machine.\"a\"]"]) "c.toml:2: duplicate table [machine.a]"

def test_defaults (_ : T) : IO Unit := do
  let s := resolve none {} none
  eq s.cores 2
  eq s.memKib 2097152
  eq s.pollMs 5000
  eq s.steadyS 120
  eq s.nice true
  eq s.limit true
  eq s.remote "claim"
  eq s.transport "ssh -o BatchMode=yes -o ConnectTimeout=5 {host}"
  eq s.machines []
  eq s.host ""

def test_precedence (_ : T) : IO Unit := do
  let f ← ok (lines ["machines = [\"a\"]", "cores = 4", "mem = \"3G\"", "poll = \"1s\"", "transport = \"top {host}\"", "remote = \"topclaim\"",
    "nice = false", "[machine.a]", "host = \"a.example\"", "transport = \"tbl {host}\"", "remote = \"tblclaim\"", "[machine.b]"])
  let s := resolve (some f) {} none
  eq (s.cores, s.memKib, s.pollMs, s.steadyS, s.transport, s.remote, s.nice, s.limit) (4, 3145728, 1000, 120, "top {host}", "topclaim", false, true)
  eq s.machines ["a", "b"]
  let a := resolve (some f) {} (some "a")
  eq (a.host, a.transport, a.remote) ("a.example", "tbl {host}", "tblclaim")
  let b := resolve (some f) {} (some "b")
  eq (b.host, b.transport, b.remote) ("b", "top {host}", "topclaim")
  let c := resolve (some f) {} (some "c")
  eq (c.host, c.transport, c.remote) ("c", "top {host}", "topclaim")
  let o : Options := { cores := some 8, memKib := some 1, pollMs := some 7, steadyS := some 9, transport := some "flag {host}", noNice := true, noLimit := true }
  let s := resolve (some f) o (some "a")
  eq (s.cores, s.memKib, s.pollMs, s.steadyS, s.transport, s.remote, s.nice, s.limit) (8, 1, 7, 9, "flag {host}", "tblclaim", false, false)

def test_flags_only_turn_nice_and_limit_off (_ : T) : IO Unit := do
  let f ← ok "nice = false\nlimit = false"
  let s := resolve (some f) {} none
  eq (s.nice, s.limit) (false, false)
  let s := resolve none { noNice := true } none
  eq (s.nice, s.limit) (false, true)

def argv (transport host : String) : Except String (List String) :=
  ({ resolve none {} (some host) with transport } : Settings).transportArgv

def exceptEq (got want : Except String (List String)) : IO Unit :=
  match got, want with
  | .ok a, .ok b => eq a b
  | .error a, .error b => eq a b
  | _, _ => fail s!"{repr got.toOption} vs {repr want.toOption}"

def test_transport_argv (_ : T) : IO Unit := do
  exceptEq (resolve none {} (some "box")).transportArgv (.ok ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=5", "box"])
  exceptEq (argv "ssh  {host}   -p 22" "h") (.ok ["ssh", "h", "-p", "22"])
  exceptEq (argv "ssh -o \"ProxyCommand=nc -x p {host} 22\" {host}" "h") (.ok ["ssh", "-o", "ProxyCommand=nc -x p h 22", "h"])
  exceptEq (argv "ssh -o 'A=b c' u@{host}" "h") (.ok ["ssh", "-o", "A=b c", "u@h"])
  exceptEq (argv "x \"a\\\"b\" 'c\\d' e\\ f \"g\\h\" \"\" ''" "h") (.ok ["x", "a\"b", "c\\d", "e f", "g\\h", "", ""])
  exceptEq (argv "a\"b c\"d {host}" "h") (.ok ["ab cd", "h"])
  exceptEq (argv "ssh {host}" "my host") (.ok ["ssh", "my host"])
  exceptEq (argv "ssh \"{host}" "h") (.error "transport: unterminated quote")
  exceptEq (argv "ssh 'x" "h") (.error "transport: unterminated quote")
  exceptEq (argv "   " "h") (.error "transport: empty")
  exceptEq (resolve none {} none).transportArgv (.error "transport: no machine")

def test_load (t : T) : IO Unit := do
  let p := t.d ++ "/c.toml"
  put p "cores = 5\n"
  match ← load (some p) with
  | .ok (some f) => eq f.cores (some 5)
  | _ => fail "load of an existing file"
  match ← load (some (t.d ++ "/missing.toml")) with
  | .error e => eq e (t.d ++ "/missing.toml: no such file")
  | _ => fail "a missing file named by --config is an error"
  put p "cores = 5\nbogus = 1\n"
  match ← load (some p) with
  | .error e => eq e s!"{p}:2: unknown key bogus"
  | _ => fail "a file with an unknown key"

def tests : List Case := [
  ("test_empty_file_is_all_defaults", test_empty_file_is_all_defaults),
  ("test_every_value_type", test_every_value_type),
  ("test_sizes_and_durations", test_sizes_and_durations),
  ("test_arrays_span_lines", test_arrays_span_lines),
  ("test_comments_and_blanks", test_comments_and_blanks),
  ("test_string_escapes", test_string_escapes),
  ("test_machine_tables", test_machine_tables),
  ("test_error_unknown_key", test_error_unknown_key),
  ("test_error_wrong_type", test_error_wrong_type),
  ("test_error_bad_values", test_error_bad_values),
  ("test_error_syntax", test_error_syntax),
  ("test_error_duplicates", test_error_duplicates),
  ("test_defaults", test_defaults),
  ("test_precedence", test_precedence),
  ("test_flags_only_turn_nice_and_limit_off", test_flags_only_turn_nice_and_limit_off),
  ("test_transport_argv", test_transport_argv),
  ("test_load", test_load)]

end Claims.Tests.Config
