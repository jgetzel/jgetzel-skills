import Claims.Args

/-! Claim's settings file: a strict TOML subset (comments, `key = value`, strings, integers, booleans, arrays of strings,
`[machine.NAME]` tables), and the settings a run resolves from flags, the file and the defaults. -/

namespace Claims.Config
open Claims

/-- The defaults of every setting. -/
def defaultTransport : String := "ssh -o BatchMode=yes -o ConnectTimeout=5 {host}"
def defaultRemote : String := "claim"
def defaultCores : Int := 2
def defaultMemKib : Int := 2 * 1048576
def defaultPollMs : Int := 5000
def defaultSteadyS : Int := 120

/-- What a `[machine.NAME]` table sets. -/
structure MachineTable where
  host : Option String := none
  transport : Option String := none
  remote : Option String := none
  deriving BEq, Repr

/-- The file as read: every key optional, tables in file order. Memory is in KiB, poll in ms, steady in s. -/
structure Parsed where
  machines : Option (List String) := none
  transport : Option String := none
  remote : Option String := none
  cores : Option Int := none
  memKib : Option Int := none
  pollMs : Option Int := none
  steadyS : Option Int := none
  nice : Option Bool := none
  limit : Option Bool := none
  tables : List (String × MachineTable) := []
  deriving BEq, Repr

/-- A value of the file. -/
inductive Value where
  | str (s : String)
  | int (n : Int)
  | bool (b : Bool)
  | arr (a : List String)

def Value.kind : Value → String
  | .str _ => "a string"
  | .int _ => "an integer"
  | .bool _ => "a boolean"
  | .arr _ => "an array"

/-- Where errors are reported: the file's name and its text. -/
structure Ctx where
  name : String
  all : List Char

/-- An error at the position where `rest` is what is left of the text. -/
def Ctx.fail (c : Ctx) (rest : List Char) (msg : String) : Except String α :=
  .error s!"{c.name}:{1 + c.all.count '\n' - rest.count '\n'}: {msg}"

def isBare (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-'

def skipWs (cs : List Char) : List Char := cs.dropWhile fun c => c == ' ' || c == '\t'

/-- Drops blanks, newlines and comments. -/
def skipBlank : Nat → List Char → List Char
  | 0, cs => cs
  | _, [] => []
  | n + 1, c :: r =>
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then skipBlank n r
    else if c == '#' then skipBlank n (r.dropWhile (· != '\n'))
    else c :: r

def hexVal (l : List Char) : Option Nat :=
  l.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c && c ≤ '9' then some (n * 16 + (c.toNat - 48))
    else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87))
    else if 'A' ≤ c && c ≤ 'F' then some (n * 16 + (c.toNat - 55))
    else none) (some 0)

/-- The rest of a basic string after its opening quote, escapes read. -/
def basicStr (ctx : Ctx) (start : List Char) : List Char → List Char → Except String (String × List Char)
  | [], _ => ctx.fail start "unterminated string"
  | '\n' :: _, _ => ctx.fail start "unterminated string"
  | '"' :: r, acc => .ok (String.ofList acc.reverse, r)
  | '\\' :: 'b' :: r, acc => basicStr ctx start r ('\x08' :: acc)
  | '\\' :: 't' :: r, acc => basicStr ctx start r ('\t' :: acc)
  | '\\' :: 'n' :: r, acc => basicStr ctx start r ('\n' :: acc)
  | '\\' :: 'f' :: r, acc => basicStr ctx start r ('\x0c' :: acc)
  | '\\' :: 'r' :: r, acc => basicStr ctx start r ('\r' :: acc)
  | '\\' :: '"' :: r, acc => basicStr ctx start r ('"' :: acc)
  | '\\' :: '\\' :: r, acc => basicStr ctx start r ('\\' :: acc)
  | '\\' :: 'u' :: a :: b :: c :: d :: r, acc =>
    match hexVal [a, b, c, d] with
    | some n => if n.isValidChar then basicStr ctx start r (Char.ofNat n :: acc) else ctx.fail start "bad \\u escape"
    | none => ctx.fail start "bad \\u escape"
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r, acc =>
    match hexVal [a, b, c, d, e, f, g, h] with
    | some n => if n.isValidChar then basicStr ctx start r (Char.ofNat n :: acc) else ctx.fail start "bad \\U escape"
    | none => ctx.fail start "bad \\U escape"
  | '\\' :: _, _ => ctx.fail start "bad escape in string (expected \\b \\t \\n \\f \\r \\\" \\\\ \\uXXXX or \\UXXXXXXXX)"
  | c :: r, acc => basicStr ctx start r (c :: acc)

/-- The rest of a literal string after its opening quote. -/
def literalStr (ctx : Ctx) (start : List Char) : List Char → List Char → Except String (String × List Char)
  | [], _ => ctx.fail start "unterminated string"
  | '\n' :: _, _ => ctx.fail start "unterminated string"
  | '\'' :: r, acc => .ok (String.ofList acc.reverse, r)
  | c :: r, acc => literalStr ctx start r (c :: acc)

/-- A basic or literal string at the front of `cs`. -/
def parseString (ctx : Ctx) (cs : List Char) : Except String (String × List Char) :=
  match cs with
  | '"' :: r => basicStr ctx cs r []
  | '\'' :: r => literalStr ctx cs r []
  | _ => ctx.fail cs "expected a string"

/-- The strings of an array after its `[`, up to and with the `]`. -/
def arrayItems (ctx : Ctx) : Nat → List Char → List String → Except String (List String × List Char)
  | 0, cs, _ => ctx.fail cs "array too long"
  | n + 1, cs, acc =>
    let cs := skipBlank cs.length cs
    match cs with
    | ']' :: r => .ok (acc.reverse, r)
    | _ => do
      let (s, r) ← parseString ctx cs
      match skipBlank r.length r with
      | ',' :: r => arrayItems ctx n r (s :: acc)
      | ']' :: r => .ok ((s :: acc).reverse, r)
      | r => ctx.fail r "expected , or ] in an array of strings"

def parseValue (ctx : Ctx) (cs : List Char) : Except String (Value × List Char) :=
  match cs with
  | '"' :: _ | '\'' :: _ => do let (s, r) ← parseString ctx cs; pure (.str s, r)
  | '[' :: r => do let (a, r) ← arrayItems ctx r.length r []; pure (.arr a, r)
  | _ =>
    let stop := fun c : Char => c.isWhitespace || c == ',' || c == ']' || c == '#'
    let tok := String.ofList (cs.takeWhile fun c => !stop c)
    let rest := cs.dropWhile fun c => !stop c
    if tok.isEmpty then ctx.fail cs "expected a value"
    else if tok == "true" then .ok (.bool true, rest)
    else if tok == "false" then .ok (.bool false, rest)
    else match parseInt tok with
      | some n => .ok (.int n, rest)
      | none => ctx.fail cs s!"expected a string, integer, boolean or array, got {tok.quote}"

/-- Blanks and a comment, then the line's end. -/
def expectEol (ctx : Ctx) (cs : List Char) : Except String (List Char) :=
  let r := skipWs cs
  let r := if r.head? == some '#' then r.dropWhile (· != '\n') else r
  match r with
  | [] => .ok []
  | '\n' :: _ => .ok r
  | '\r' :: _ => .ok r
  | _ => ctx.fail r "expected end of line"

def asStr (ctx : Ctx) (rest : List Char) (k : String) : Value → Except String String
  | .str s => .ok s
  | v => ctx.fail rest s!"{k}: expected a string, got {v.kind}"

def asBool (ctx : Ctx) (rest : List Char) (k : String) : Value → Except String Bool
  | .bool b => .ok b
  | v => ctx.fail rest s!"{k}: expected a boolean, got {v.kind}"

def asInt (ctx : Ctx) (rest : List Char) (k : String) : Value → Except String Int
  | .int n => .ok n
  | v => ctx.fail rest s!"{k}: expected an integer, got {v.kind}"

def asArr (ctx : Ctx) (rest : List Char) (k : String) : Value → Except String (List String)
  | .arr a => .ok a
  | v => ctx.fail rest s!"{k}: expected an array of strings, got {v.kind}"

def viaArgs (ctx : Ctx) (rest : List Char) (e : Except String α) : Except String α :=
  match e with
  | .ok a => .ok a
  | .error m => ctx.fail rest m

/-- A whole number of seconds from a duration, 0 allowed. -/
def secondsOf (what x : String) : Except String Int :=
  match Args.durationMs what x (zero := true) with
  | .ok ms => if ms % 1000 == 0 then .ok (ms / 1000) else .error s!"{what}: not a whole number of seconds: {x}"
  | .error e => .error e

/-- A top-level `k = v` set in the file. -/
def setTop (ctx : Ctx) (rest : List Char) (f : Parsed) (k : String) (v : Value) : Except String Parsed :=
  let dup (b : Bool) : Except String Unit := if b then ctx.fail rest s!"duplicate key {k}" else .ok ()
  match k with
  | "machines" => do
    dup f.machines.isSome
    let a ← asArr ctx rest k v
    if a.any (·.isEmpty) then ctx.fail rest "machines: a machine name is empty"
    else if a.contains "here" then ctx.fail rest "machines: here names this machine"
    else if a.contains "v" then ctx.fail rest "machines: v is the version in claim's JSON"
    else pure { f with machines := some a }
  | "transport" => do dup f.transport.isSome; pure { f with transport := some (← asStr ctx rest k v) }
  | "remote" => do dup f.remote.isSome; pure { f with remote := some (← asStr ctx rest k v) }
  | "cores" => do
    dup f.cores.isSome
    pure { f with cores := some (← viaArgs ctx rest (Args.count k (toString (← asInt ctx rest k v)))) }
  | "mem" => do
    dup f.memKib.isSome
    pure { f with memKib := some (← viaArgs ctx rest (Args.sizeKib k (← asStr ctx rest k v))) }
  | "poll" => do
    dup f.pollMs.isSome
    pure { f with pollMs := some (← viaArgs ctx rest (Args.durationMs k (← asStr ctx rest k v))) }
  | "steady" => do
    dup f.steadyS.isSome
    pure { f with steadyS := some (← viaArgs ctx rest (secondsOf k (← asStr ctx rest k v))) }
  | "nice" => do dup f.nice.isSome; pure { f with nice := some (← asBool ctx rest k v) }
  | "limit" => do dup f.limit.isSome; pure { f with limit := some (← asBool ctx rest k v) }
  | _ => ctx.fail rest s!"unknown key {k}"

/-- A `k = v` set in the table `t`. -/
def setTable (ctx : Ctx) (rest : List Char) (t : MachineTable) (k : String) (v : Value) : Except String MachineTable :=
  let dup (b : Bool) : Except String Unit := if b then ctx.fail rest s!"duplicate key {k}" else .ok ()
  match k with
  | "host" => do dup t.host.isSome; pure { t with host := some (← asStr ctx rest k v) }
  | "transport" => do dup t.transport.isSome; pure { t with transport := some (← asStr ctx rest k v) }
  | "remote" => do dup t.remote.isSome; pure { t with remote := some (← asStr ctx rest k v) }
  | _ => ctx.fail rest s!"unknown key {k} in a [machine.NAME] table (host, transport or remote)"

/-- The name of a `[machine.NAME]` header after its `[`, and what follows the `]`. -/
def parseHeader (ctx : Ctx) (start : List Char) (cs : List Char) : Except String (String × List Char) :=
  let bad : Except String (String × List Char) := ctx.fail start "expected [machine.NAME]"
  let cs := skipWs cs
  let w := cs.takeWhile isBare
  if String.ofList w != "machine" then bad else
  match skipWs (cs.drop w.length) with
  | '.' :: r => do
    let r := skipWs r
    let (name, r) ← match r with
      | '"' :: _ | '\'' :: _ => parseString ctx r
      | _ =>
        let n := r.takeWhile isBare
        if n.isEmpty then bad else .ok (String.ofList n, r.drop n.length)
    if name.isEmpty then ctx.fail start "a machine name is empty" else
    if name == "here" then ctx.fail start "[machine.here]: here names this machine" else
    if name == "v" then ctx.fail start "[machine.v]: v is the version in claim's JSON" else
    match skipWs r with
    | ']' :: r => do pure (name, ← expectEol ctx r)
    | _ => bad
  | _ => bad

/-- The statements of the text from `cs` on, in table `cur`. -/
def parseLoop (ctx : Ctx) : Nat → List Char → Parsed → Option String → Except String Parsed
  | 0, _, f, _ => .ok f
  | n + 1, cs, f, cur =>
    match skipBlank cs.length cs with
    | [] => .ok f
    | '[' :: r => do
      let start := '[' :: r
      let (name, r) ← parseHeader ctx start r
      if f.tables.any (·.1 == name) then ctx.fail start s!"duplicate table [machine.{name}]"
      else parseLoop ctx n r { f with tables := f.tables ++ [(name, {})] } (some name)
    | cs => do
      let kw := cs.takeWhile isBare
      if kw.isEmpty then ctx.fail cs "expected a key or a [machine.NAME] table" else
      let k := String.ofList kw
      match skipWs (cs.drop kw.length) with
      | '=' :: r => do
        let (v, r') ← parseValue ctx (skipWs r)
        let r' ← expectEol ctx r'
        match cur with
        | none => parseLoop ctx n r' (← setTop ctx cs f k v) cur
        | some name =>
          match f.tables.find? (·.1 == name) with
          | some (_, t) =>
            let t ← setTable ctx cs t k v
            parseLoop ctx n r' { f with tables := f.tables.map fun (m, u) => if m == name then (m, t) else (m, u) } cur
          | none => ctx.fail cs "table lost"
      | r => ctx.fail r s!"expected = after key {k}"

/-- The settings file `name` with text `text`. -/
def parse (name text : String) : Except String Parsed :=
  let cs := text.toList
  parseLoop { name, all := cs } (cs.length + 1) cs {} none

/-- The command-line overrides; memory in KiB, poll in ms, steady in s. -/
structure Options where
  cores : Option Int := none
  memKib : Option Int := none
  pollMs : Option Int := none
  steadyS : Option Int := none
  transport : Option String := none
  noNice : Bool := false
  noLimit : Bool := false
  deriving BEq, Repr

/-- Every setting, resolved for one target machine (`host` is empty for here). -/
structure Settings where
  machines : List String
  host : String
  transport : String
  remote : String
  cores : Int
  memKib : Int
  pollMs : Int
  steadyS : Int
  nice : Bool
  limit : Bool
  deriving BEq, Repr

/-- The settings for `machine` (none: here): flag, then the machine's table, then the top level, then the default. -/
def resolve (file : Option Parsed) (o : Options) (machine : Option String) : Settings :=
  let f := file.getD {}
  let t : MachineTable := (machine.bind fun m => (f.tables.find? (·.1 == m)).map (·.2)).getD {}
  let declared := f.machines.getD []
  { machines := declared ++ (f.tables.map (·.1)).filter (!declared.contains ·)
    host := match machine with | some m => t.host.getD m | none => ""
    transport := o.transport <|> t.transport <|> f.transport |>.getD defaultTransport
    remote := (t.remote <|> f.remote).getD defaultRemote
    cores := (o.cores <|> f.cores).getD defaultCores
    memKib := (o.memKib <|> f.memKib).getD defaultMemKib
    pollMs := (o.pollMs <|> f.pollMs).getD defaultPollMs
    steadyS := (o.steadyS <|> f.steadyS).getD defaultSteadyS
    nice := !o.noNice && f.nice.getD true
    limit := !o.noLimit && f.limit.getD true }

/-- The words of a string as a POSIX shell reads them: blanks separate, `'..'` is literal, inside `".."` a backslash escapes only
`"`, `\`, `$` and the backtick, and outside quotes it escapes any character. mode: 0 plain, 1 single quotes, 2 double quotes. -/
def shellWords : Nat → Nat → List Char → List Char → Bool → List String → Except String (List String)
  | 0, _, _, _, _, acc => .ok acc.reverse
  | _, mode, [], cur, inWord, acc =>
    if mode != 0 then .error "transport: unterminated quote"
    else .ok (if inWord then (String.ofList cur.reverse :: acc).reverse else acc.reverse)
  | n + 1, 0, c :: r, cur, inWord, acc =>
    if c == ' ' || c == '\t' || c == '\n' then
      shellWords n 0 r [] false (if inWord then String.ofList cur.reverse :: acc else acc)
    else if c == '\'' then shellWords n 1 r cur true acc
    else if c == '"' then shellWords n 2 r cur true acc
    else if c == '\\' then
      match r with
      | d :: r => shellWords n 0 r (d :: cur) true acc
      | [] => .error "transport: trailing backslash"
    else shellWords n 0 r (c :: cur) true acc
  | n + 1, 1, c :: r, cur, inWord, acc =>
    if c == '\'' then shellWords n 0 r cur inWord acc else shellWords n 1 r (c :: cur) inWord acc
  | n + 1, _, c :: r, cur, inWord, acc =>
    if c == '"' then shellWords n 0 r cur inWord acc
    else if c == '\\' then
      match r with
      | d :: r' =>
        if d == '"' || d == '\\' || d == '$' || d == '`' then shellWords n 2 r' (d :: cur) inWord acc
        else shellWords n 2 r (c :: cur) inWord acc
      | [] => .error "transport: unterminated quote"
    else shellWords n 2 r (c :: cur) inWord acc

/-- The words of the transport with `{host}` replaced in each, ready for the remote command to be appended. -/
def Settings.transportArgv (s : Settings) : Except String (List String) :=
  if s.host.isEmpty then .error "transport: no machine" else
  match shellWords (s.transport.length + 1) 0 s.transport.toList [] false [] with
  | .ok ws => if ws.isEmpty then .error "transport: empty" else .ok (ws.map fun w => w.replace "{host}" s.host)
  | .error e => .error e

/-- The default settings file: `$XDG_CONFIG_HOME/claim/config.toml`, else `$HOME/.config/claim/config.toml`. -/
def defaultPath : IO (Option String) := do
  let xdg := (← IO.getEnv "XDG_CONFIG_HOME").filter (· != "")
  let home := (← IO.getEnv "HOME").filter (· != "")
  return (xdg.map (· ++ "/claim/config.toml")) <|> (home.map (· ++ "/.config/claim/config.toml"))

/-- The settings file to read: `path` if given (it must exist), else the default `dflt`; none when the default file is
absent. -/
def load (path : Option String) (dflt : IO (Option String) := defaultPath) : IO (Except String (Option Parsed)) := do
  let (p, required) ← match path with
    | some p => pure (some p, true)
    | none => pure (← dflt, false)
  match p with
  | none => pure (.ok none)
  | some p =>
    if !(← System.FilePath.pathExists p) then
      pure (if required then .error s!"{p}: no such file" else .ok none)
    else
      match ← (IO.FS.readFile p).toBaseIO with
      | .ok text => pure ((parse p text).map some)
      | .error e => pure (.error s!"{p}: {e}")

end Claims.Config
