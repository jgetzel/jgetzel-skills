import Claims.Show
import Claims.Run
import Claims.Take
import Claims.Drain
import Claims.ConfigCmd

/-! claim's commands as one table, and what is built from it: each command's words read once (its flags and the global
ones), its usage, the help, `claim help`, and the names a plugin cannot take; `claim version`; and `claim <name>` for a name
that is no command: a machine's show, or a plugin. -/

namespace Claims

/-- `claim version [--json]`: claim's version and its wire version. -/
def versionCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  if let p :: _ := i.pos then bad h s!"unexpected {p}"
  h.out (if i.flags.has "--json" then (Json.doc [("version", .str VERSION), ("wire", .nat PROTOCOL)]).compress
         else s!"claim {VERSION} (wire {PROTOCOL})")
  return 0

/-- A row of claim's help: a usage and what it does, each as the lines it is wrapped into. -/
structure Row where
  usage : List String
  summary : List String
  deriving BEq

/-- One of claim's commands: `claim <name> <args…>` runs `run` on the args as `flags` reads them, with the global flags,
and the help shows its `rows`, which its usage errors print too. `run` is none for `help`, which `invoke` runs itself since it
shows this table; its rows also tell of `--skill` and of plugins, which `cli` runs. -/
structure Command where
  name : String
  rows : List Row := []
  flags : Args.Spec := {}
  /-- what it prints on stdout before its answer, a refusal of the caller's wire too: `op`'s `claim-op` line -/
  header : Option String := none
  run : Option (Host IO → Invocation → ExceptT UInt32 IO UInt32)

/-- The row of `off` and `on`, which share it. -/
def offOnRow : Row :=
  { usage := ["claim off|on <machine|here>"],
    summary := ["refuses every claim / allows them again (on also ends a drain)"] }

/-- `claim [show]`, also what `claim` runs on a first word that is a flag, a machine or no word. -/
def showCommand : Command :=
  { name := "show", flags := { bare := ["--json"] }, run := some showCmd,
    rows := [
      { usage := ["claim [show] [--json] [here|<machine>…]"],
        summary := ["the claims, waiting claims, cap, reservation and load of here and every",
                    "configured machine (asked at once), or of the ones named"] }] }

/-- claim's commands, in the order of the help. -/
def table : List Command := [
  showCommand,
  { name := "cap", flags := { valued := ["--cores", "--mem"] }, run := some capCmd,
    rows := [
      { usage := ["claim cap <machine|here> [--cores N|all] [--mem SIZE|all]"],
        summary := ["the most that claims may take (all: no cap)"] }] },
  { name := "reserve", flags := { valued := ["--mem"] }, run := some reserveCmd,
    rows := [
      { usage := ["claim reserve <machine|here> <cores> [--mem SIZE]"],
        summary := ["the part of the machine kept for you, now: claims wait for the rest;",
                    "states the whole reservation, so `reserve here 0` lifts it"] }] },
  { name := "help", flags := { tail := .after 1 }, run := none,
    rows := [
      { usage := ["claim --skill"],
        summary := ["prints a manual for agents, in markdown: when to run a command under claim, how,",
                    "and what the exit codes mean (claim installs it nowhere)"] },
      { usage := ["claim help [NAME]"],
        summary := ["this help; of a plugin, its own (claim-NAME --help)"] },
      { usage := ["claim <name> …"],
        summary := ["when <name> is no command here, nor here or a configured machine: runs the",
                    "first executable claim-<name> on PATH ([a-z0-9-]+), its output, input and",
                    "exit code as they are, with the same environment; a plugin never replaces a",
                    "command here; claim -h lists the plugins on PATH"] }] },
  { name := "off", rows := [offOnRow], run := some (switchCmd "off") },
  { name := "on", rows := [offOnRow], run := some (switchCmd "on") },
  { name := "version", flags := { bare := ["--json"] }, run := some versionCmd,
    rows := [
      { usage := ["claim version [--json]"],
        summary := ["claim's version and its wire version (--version: the same)"] }] },
  { name := "config", flags := { bare := ["--json"] }, run := some configCmd,
    rows := [
      { usage := ["claim config [--json]"],
        summary := ["the settings as claim reads them, read only: the size, poll, steady, nice and",
                    "limit, and each machine's host, transport and remote"] }] },
  { name := "drain", flags := { valued := ["--deadline", "--grace", "--poll", "--as"], bare := ["--json"] }, run := some drainCmd,
    rows := [
      { usage := ["claim drain <machine|here> [--deadline D] [--grace D] [--poll D] [--json]"],
        summary := ["turns the machine off, with its drain and deadline in its ledger (claim",
                    "shows them), and waits for its claims to end; at the deadline (D: a duration",
                    "such as 10m, or the next HH:MM on the machine's clock; default 10m) it stops",
                    "the claims left, TERM to the process groups of their holders, KILL after",
                    "--grace (default 30s). A claim run or job stopped that way exits 75, and",
                    "wait says drained. It runs on the machine itself (through its transport);",
                    "the machine stays off until claim on, even if the drain is killed (then",
                    "nothing enforces the deadline); claim on while it waits ends it (exit 1),",
                    "as do claims still held after KILL. Progress goes to stderr, --poll is how",
                    "often it looks (1s)"] }] },
  { name := "run", run := some runCmd,
    flags := { valued := sizeFlags ++ ["--claim", "--dir"], bare := ["--no-nice", "--no-limit", "--keep", "--detach", "--json"],
               tail := .dashes },
    rows := [
      { usage := ["claim run [--on M|any] [--claim ID[@M] [--keep] [--ttl D]] [--dir DIR] [--detach] [--cores N|all] [--mem SIZE]",
                  "          [--est D] [--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] [--json] -- <cmd…>"],
        summary := ["claims here (the settings' cores and mem, by default 2 cores, 2G), waits,",
                    "runs the command at the lowest priority (--no-nice: not) and, where a",
                    "systemd user scope works, held to the claimed memory and, where the user",
                    "manager has the cpu controller, to the claimed cores' CPU time",
                    "(--no-limit: neither), then says its peak memory and the cores it used on",
                    "stderr (peak 3.1G of the 8.0G claim; 3.9 of 4 cores on average, throttled",
                    "41% of the time), drops the claim; exits with the command's code, 255 when",
                    "nothing can fit.",
                    "In the command's words {cores}, {mem} (MiB) and {claim} are the granted",
                    "claim's; {{ and }} are braces. A default over the cap is lowered to",
                    "it; memory that unclaimed use keeps short for --steady (2m)",
                    "lowers a default and refuses a --mem. --est D (how long the job takes) lets",
                    "it start before older waiters that cannot start sooner. --cores all: the",
                    "whole machine, alone (no --mem). --poll D: how often it asks (5s).",
                    "The command and claim run both hold the claim; a TERM or HUP sent to",
                    "claim run is passed on to the command. Under a claim a parent process",
                    "holds here, it runs in that claim at once, with its size.",
                    "--claim ID: runs under that claim (255 when it is gone) and drops it at",
                    "the end, unless another process holds it too; --keep: times it for --ttl",
                    "(15m) instead. --on M: on machine M (any: here or a configured machine,",
                    "the idlest that has room), in --dir there (else this directory's path,",
                    "which must exist there; no files are copied); its output and exit code",
                    "come here, and the job runs on if this ends. --detach: the job runs",
                    "apart, its output kept; prints the job's id (JOB@M on another machine),",
                    "which is its own: a claim kept for several --detach runs has a job each;",
                    "--json (only with --detach): {v,machine,claim,job}"] }] },
  { name := "take", flags := { valued := sizeFlags ++ ["--id"], bare := ["--no-wait", "--json"] }, run := some takeCmd,
    rows := [
      { usage := ["claim take [--on M|any] [--cores N|all] [--mem SIZE] [--est D] [--ttl D] [--who NAME] [--id ID] [--no-wait] [--json]"],
        summary := ["claims as run does and holds the claim for --ttl (15m) with no process:",
                    "prints `here <id>`. --no-wait: one try, which leaves a ticket where it",
                    "waits (the same --id keeps its place): prints `<state> <id>`, the state",
                    "waiting, never or off (255), or `here <id>` when granted"] }] },
  { name := "renew", flags := { valued := ["--ttl"] }, run := some fun h => claimOp h "renew",
    rows := [
      { usage := ["claim renew ID[@M] [--ttl D]"],
        summary := ["times the claim for --ttl (15m) from now"] }] },
  { name := "drop", run := some fun h => claimOp h "drop",
    rows := [
      { usage := ["claim drop ID[@M]"],
        summary := ["ends the claim (1: there is none)"] }] },
  { name := "wait", flags := { valued := ["--poll"], bare := ["--json"] }, run := some waitCmd,
    rows := [
      { usage := ["claim wait JOB[@M] [--poll D] [--json]"],
        summary := ["waits for a detached job; exits with its code, as often as it is asked",
                    "(a record stays a week); 255 when it was lost (its supervisor and process",
                    "group ended without one; one that outlives its supervisor is waited for);",
                    "says its peak memory and the cores it used on stderr where it ran in a",
                    "scope, as run does; JSON {v,state: exited|drained|lost,rc,mem_kb,peak_kb,",
                    "cores,cpu_usec,wall_usec,nr_periods,nr_throttled,throttled_usec} (peak_kb",
                    "and the CPU figures: null without a scope; nr_* as in cpu.stat).",
                    "--poll D: how often it looks (200ms), on another machine how long it",
                    "waits to ask again when the connection drops"] }] },
  { name := "log", flags := { valued := ["--from"], bare := ["-f"] }, run := some logCmd,
    rows := [
      { usage := ["claim log JOB[@M] [-f] [--from N]"],
        summary := ["a detached job's output (from byte N); -f: followed until the job ends"] }] },
  { name := "op", flags := { tail := .after 1 }, header := some opHeader, run := some opCmd,
    rows := [
      { usage := ["claim op <machine|here> <try|drop|hold|unhold|held|renew|ls|cap|reserve|off|on|drain|draining|stop> <args…>"],
        summary := [s!"a ledger op: a first line `claim-op {PROTOCOL}`, then its reply as JSON {"{"}code,err,out}",
                    "(code and exit 1: failed or no answer, 2: bad args, 3: no such claim)"] }] },
  { name := "supervise", run := some superviseCmd,
    flags := { valued := ["--id", "--job", "--mem", "--ttl", "--unit"], bare := ["--keep"], tail := .dashes } },
  { name := "peak", run := some peakCmd, flags := { valued := ["--id", "--to", "--cpu"], tail := .dashes } }]

/-- The commands that are claim's own: a plugin of the same name is never run. -/
def commands : List String := table.map (·.name)

/-- The column of the help where what a command does starts. -/
def COLUMN : Nat := 51

/-- The help's width: what a command does starts beside its usage only when the line fits. -/
def WIDTH : Nat := 127

/-- A row's lines in the help: the usage indented by two, then what it does from `COLUMN`, its first line beside the
usage's last (at least three spaces after it) when that fits in `WIDTH`. -/
def Row.lines (r : Row) : List String :=
  let usage := r.usage.map ("  " ++ ·)
  let indent (s : String) : String := "".pushn ' ' COLUMN ++ s
  match usage.getLast?, r.summary with
  | some last, first :: rest =>
    let gap := max 3 (COLUMN - last.length)
    if last.length + gap + first.length ≤ WIDTH then usage.dropLast ++ (last.pushn ' ' gap ++ first) :: rest.map indent
    else usage ++ r.summary.map indent
  | _, _ => usage ++ r.summary.map indent

/-- `claim`'s help: where the ledger and the settings are, the rows of the table, and how other machines are reached. -/
def help : String := "\n".intercalate <|
  ["claim: sized claims on a machine's cores and memory (ledger: $XDG_STATE_HOME/claim, else",
   "~/.local/state/claim; settings: --config FILE, else $XDG_CONFIG_HOME/claim/config.toml, else ~/.config/claim/config.toml)",
   ""] ++
  (table.flatMap (·.rows)).eraseDups.flatMap Row.lines ++
  ["",
   "D is a duration: a count with ms, s, m or h, a bare count being seconds (90, 1500ms, 10m), rounded up to whole seconds",
   "where seconds are meant. SIZE is a number with K, M or G (powers of 1024), a bare number being G (8, 512M, 1.5G).",
   "Every command takes --config FILE and --wire VERSION (a caller's other wire is refused) anywhere before -- (op: before",
   "its op); a plugin's words are its own. A machine is `here` or one the settings name (`machines`, [machine.NAME] tables);",
   s!"an op on one runs `<transport> <remote> op here --wire {PROTOCOL} …`, by default",
   s!"`ssh -o BatchMode=yes -o ConnectTimeout=5 NAME claim op here --wire {PROTOCOL} …`."]

/-- The help, then the plugins on PATH. -/
def helpWithPlugins (h : Host IO) : IO Unit := do
  h.out help
  let ps ← h.plugins
  h.out ""
  if ps.isEmpty then h.out "Plugins: none (an executable claim-<name> on PATH is run by claim <name> …; claim help <name> runs claim-<name> --help)"
  else
    h.out "Plugins (an executable claim-<name> on PATH is run by claim <name> …; claim help <name> runs claim-<name> --help):"
    for (n, p) in ps do h.out s!"  {n}  {p}"

/-- `claim help <name>`: a command's rows (the whole help for one that has none), or its plugin's own help. -/
def helpFor (h : Host IO) (name : String) : ExceptT UInt32 IO UInt32 := do
  if let some c := table.find? (·.name == name) then
    if c.rows.isEmpty then h.out help else for l in c.rows.flatMap Row.lines do h.out l
    return 0
  match (← h.plugins).lookup name with
  | some p => (h.exec p ["--help"] : IO _)
  | none => bad h s!"no command or plugin {name}"

/-- `claim help [NAME]`: the help, or one command's or plugin's. -/
def helpCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  match i.pos with
  | name :: _ => helpFor h name
  | [] => helpWithPlugins h; return 0

/-- A command's usage, for its errors: the usage of each of its rows on a line. -/
def Command.usage (c : Command) : String :=
  "usage: " ++ "\n       ".intercalate (c.rows.map fun r => " ".intercalate (r.usage.map strip))

/-- Runs command `c` on its words, read once: its flags as it declares them and the global ones, wherever they stand before
the words it passes on. Words that do not read, or a `--wire` other than this claim's, are refused before the command runs
(after `c`'s header). -/
def Command.invoke (c : Command) (h : Host IO) (words : List String) : ExceptT UInt32 IO UInt32 := do
  let l ← match Args.parse { c.flags with valued := c.flags.valued ++ GLOBAL } words with
    | .ok l => pure l
    | .error e => do
      if let some hd := c.header then h.out hd
      bad h e
  if let some v := l.flags.get "--wire" then
    if v != toString PROTOCOL then
      if let some hd := c.header then h.out hd
      h.err s!"claim: the caller speaks wire {v}, this claim speaks wire {PROTOCOL}"
      throw 2
  let i : Invocation := { pos := l.pos, flags := l.flags.filter (!GLOBAL.contains ·.1), tail := l.tail,
                          config := l.flags.get "--config", usage := c.usage }
  match c.run with
  | some run => run h i
  | none => helpCmd h i

/-- `claim <name> …` for a first word that is no command of claim's: a machine of the settings (or here) is shown, else the
plugin `claim-<name>` on PATH runs with the rest of the words as they are, its exit code claim's; else it is a usage error. -/
def named (h : Host IO) (name : String) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let flag := (args.dropWhile (· != "--config")).drop 1 |>.head?
  let file ← (loadFile h flag : IO _)
  let machines := match file with | .ok f => (Config.resolve f.parsed {} none).machines | .error _ => []
  if name == "here" || machines.contains name then return ← showCommand.invoke h args
  let plugins ← if okPluginName name then (h.plugins : IO _) else pure []
  match plugins.lookup name with
  | some p => (h.exec p (args.drop 1) : IO _)
  | none =>
    match file with
    | .error e => die h e
    | .ok f => bad h s!"unknown command {name}: {f.noMachine name}, and no claim-{name} on PATH"

end Claims
