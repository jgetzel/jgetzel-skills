import Claims.Args
import Claims.Remote

/-! What claim's commands share: how a command is invoked, dying with an exit code, the exit codes of jobs, and the
settings file with the machines it names. -/

namespace Claims

/-- The flags every command takes, wherever they stand before the words it passes on: the settings file and the caller's
wire. -/
def GLOBAL : List String := ["--config", "--wire"]

/-- One run of a command, its words read once by what its table entry declares: its positionals, its flags (the global ones
taken out) and the words it passes on as they are; the settings file `--config` names; and its usage, from its rows in the
help. -/
structure Invocation where
  pos : List String := []
  flags : Args.Flags := []
  tail : List String := []
  config : Option String := none
  usage : String := ""

/-- Dies with `claim: e`, exit 1. -/
def die (h : Host IO) (e : String) : ExceptT UInt32 IO α := do h.err s!"claim: {e}"; throw 1

def orDie (h : Host IO) (r : Except String α) : ExceptT UInt32 IO α := match r with | .ok v => pure v | .error e => die h e

/-- Dies with `claim: e`, exit 2: the command line is wrong. -/
def bad (h : Host IO) (e : String) : ExceptT UInt32 IO α := do h.err s!"claim: {e}"; throw 2

def orBad (h : Host IO) (r : Except String α) : ExceptT UInt32 IO α := match r with | .ok v => pure v | .error e => bad h e

/-- The exit code of a `claim run` or supervisor whose claim the drain stopped. -/
def DRAINED : UInt32 := 75

/-- The exit code of a job that never ran or was lost: nothing could fit it, its machine was off, its claim was gone, or its
supervisor ended without its exit code. -/
def NOT_RUN : UInt32 := 255

/-- The exit code of a command that was not found. -/
def NOT_FOUND : UInt32 := 127

/-- The settings file as read (`--config`, else the default), and its name for messages. -/
structure File where
  name : String
  parsed : Option Config.Parsed

/-- The settings file `flag` names, else the default, as read, or why it does not read. -/
def loadFile (h : Host IO) (flag : Option String) : IO (Except String File) := do
  return (← Config.load flag (pure h.config)).map fun parsed =>
    ({ name := (flag <|> h.config).getD "the settings file (neither XDG_CONFIG_HOME nor HOME is set)", parsed } : File)

/-- The settings file `flag` names, else the default; one that does not read is an error. -/
def readFile (h : Host IO) (flag : Option String) : ExceptT UInt32 IO File := do
  orDie h (← loadFile h flag)

def File.noMachine (f : File) (n : String) : String :=
  if f.parsed.isSome then s!"no machine {n} in {f.name}" else s!"no machine {n}: {f.name} does not exist"

/-- How the file's machines are reached, and this machine's limit, with the flags `o`. -/
def File.via (f : File) (o : Config.Options) : Via where
  reach n :=
    if (Config.resolve f.parsed o none).machines.contains n then opPrefix (Config.resolve f.parsed o (some n))
    else .error (f.noMachine n)
  limit := (Config.resolve f.parsed o none).limit

/-- A machine named on the command line: none for here, or one the file names. -/
def File.target (f : File) (n : String) : Except String (Option String) :=
  if n == "here" then .ok none
  else if (Config.resolve f.parsed {} none).machines.contains n then .ok (some n)
  else .error (f.noMachine n)

/-- A claim named as `id` (here) or `id@machine`. -/
def File.ref (f : File) (x : String) : Except String (String × Option String) :=
  match x.splitOn "@" with
  | [id] => if Ledger.okId id then .ok (id, none) else .error s!"not a claim id: {x}"
  | [id, m] => if Ledger.okId id then (f.target m).map (id, ·) else .error s!"not a claim id: {x}"
  | _ => .error s!"not a claim id: {x}"

/-- The argv that runs `claim <words…>` on machine `m` through its transport. -/
def File.there (f : File) (o : Config.Options) (m : String) : Except String (List String → List String) :=
  let s := Config.resolve f.parsed o (some m)
  s.transportArgv.map fun pre ws => remoteArgv (pre ++ [s.remote]) ws

end Claims
