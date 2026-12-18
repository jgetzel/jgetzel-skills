import Claims.Args
import Claims.Remote
import Claims.View
import Claims.Acquire
import Claims.Wrap
import Claims.Jobs
import Claims.Drain
import Claims.Skill

/-! `claim`'s commands: the show, `cap`, `reserve`, `off` and `on` over the machines' ledgers, `run`, and `op`, the ledger
ops `claim` runs on other machines. -/

namespace Claims

/-- `claim`'s help. -/
def help : String := "claim: sized claims on a machine's cores and memory (ledger: $XDG_STATE_HOME/claim, else
~/.local/state/claim; settings: --config FILE, else $XDG_CONFIG_HOME/claim/config.toml, else ~/.config/claim/config.toml)

  claim [show] [--json] [here|<machine>…]          the claims, waiting claims, cap, reservation and load of here and every
                                                   configured machine (asked at once), or of the ones named
  claim cap <machine|here> [--cores N|all] [--mem G|all]   the most that claims may take (all: no cap)
  claim reserve <machine|here> <cores> [--mem G]   the part of the machine kept for you, now: claims wait for the rest;
                                                   states the whole reservation, so `reserve here 0` lifts it
  claim --skill                                    prints a manual for agents: when to run a command under claim, how, and what
                                                   the exit codes mean (claim installs it nowhere)
  claim help [NAME]                                this help; of a plugin, its own (claim-NAME --help)
  claim <name> …                                   when <name> is no command here, nor here or a configured machine: runs the
                                                   first executable claim-<name> on PATH ([a-z0-9-]+), its output, input and
                                                   exit code as they are, with the same environment; a plugin never replaces a
                                                   command here; claim -h lists the plugins on PATH
  claim off|on <machine|here>                      refuses every claim / allows them again (on also ends a drain)
  claim version [--json]                           claim's version and its wire version (--version: the same)
  claim drain <machine|here> [--deadline D] [--grace D] [--poll D] [--json]
                                                   turns the machine off, with its drain and deadline in its ledger (claim
                                                   shows them), and waits for its claims to end; at the deadline (D: a duration
                                                   such as 10m, or the next HH:MM on the machine's clock; default 10m) it stops
                                                   the claims left, TERM to the process groups of their holders, KILL after
                                                   --grace (default 30s). A claim run or job stopped that way exits 75, and
                                                   wait says drained. It runs on the machine itself (through its transport);
                                                   the machine stays off until claim on, even if the drain is killed (then
                                                   nothing enforces the deadline); claim on while it waits ends it (exit 1),
                                                   as do claims still held after KILL. Progress goes to stderr, --poll is how
                                                   often it looks (1s)
  claim run [--on M|any] [--claim ID[@M] [--keep] [--ttl D]] [--dir D] [--detach] [--cores N|all] [--mem SIZE]
            [--est S] [--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] [--json] -- <cmd…>
                                                   claims here (the settings' cores and mem, by default 2 cores, 2G), waits,
                                                   runs the command at the lowest priority (--no-nice: not) and, where a
                                                   systemd user scope works, held to the claimed memory (--no-limit: not),
                                                   drops the claim; exits with the command's code, 255 when nothing can fit.
                                                   In the command's words {cores}, {mem} (MiB) and {claim} are the granted
                                                   claim's; {{ and }} are braces. A default over the cap is lowered to
                                                   it; memory that unclaimed use keeps short for --steady (2m)
                                                   lowers a default and refuses a --mem. --est S (seconds the job takes) lets
                                                   it start before older waiters that cannot start sooner. --cores all: the
                                                   whole machine, alone (no --mem). --poll D: how often it asks (5s).
                                                   The command and claim run both hold the claim; a TERM or HUP sent to
                                                   claim run is passed on to the command. Under a claim a parent process
                                                   holds here, it runs in that claim at once, with its size.
                                                   --claim ID: runs under that claim (255 when it is gone) and drops it at
                                                   the end, unless another process holds it too; --keep: times it for --ttl
                                                   (15m) instead. --on M: on machine M (any: here or a configured machine,
                                                   the idlest that has room), in --dir there (else this directory's path,
                                                   which must exist there; no files are copied); its output and exit code
                                                   come here, and the job runs on if this ends. --detach: the job runs
                                                   apart, its output kept; prints the job's id (JOB@M on another machine),
                                                   which is its own: a claim kept for several --detach runs has a job each;
                                                   --json (only with --detach): {v,machine,claim,job}
  claim take [--on M|any] [--cores N|all] [--mem SIZE] [--est S] [--ttl D] [--who NAME] [--id ID] [--no-wait] [--json]
                                                   claims as run does and holds the claim for --ttl (15m) with no process:
                                                   prints `here <id>`. --no-wait: one try, which leaves a ticket where it
                                                   waits (the same --id keeps its place): prints `<state> <id>`, the state
                                                   waiting, never or off (255), or `here <id>` when granted
  claim renew ID[@M] [--ttl D]                     times the claim for --ttl (15m) from now
  claim drop ID[@M]                                ends the claim (1: there is none)
  claim wait JOB[@M] [--json]                      waits for a detached job; exits with its code, as often as it is asked
                                                   (a record stays a week); 255 when it was lost (its supervisor and process
                                                   group ended without one; one that outlives its supervisor is waited for);
                                                   JSON {v,state: exited|drained|lost,rc}
  claim log JOB[@M] [-f] [--from N]                a detached job's output (from byte N); -f: followed until the job ends
  claim op <machine|here> <try|drop|hold|unhold|held|renew|ls|cap|reserve|off|on> <args…>
                                                   a ledger op, its output as is after a first line `claim-op 3` (exit 1:
                                                   failed or no answer, 2: bad args, 3: no such claim)

Every command takes --config FILE. A machine is `here` or one the settings name (`machines`, [machine.NAME] tables); an op
on one runs `<transport> <remote> op here --wire 3 …`, by default
`ssh -o BatchMode=yes -o ConnectTimeout=5 NAME claim op here --wire 3 …`."

/-- Dies with `claim: e`, exit 1. -/
def die (h : Host IO) (e : String) : ExceptT UInt32 IO α := do h.err s!"claim: {e}"; throw 1

def orDie (h : Host IO) (r : Except String α) : ExceptT UInt32 IO α := match r with | .ok v => pure v | .error e => die h e

/-- Dies with `claim: e`, exit 2: the command line is wrong. -/
def bad (h : Host IO) (e : String) : ExceptT UInt32 IO α := do h.err s!"claim: {e}"; throw 2

def orBad (h : Host IO) (r : Except String α) : ExceptT UInt32 IO α := match r with | .ok v => pure v | .error e => bad h e

/-- The settings file as read (`--config`, else the default), and its name for messages. -/
structure File where
  name : String
  parsed : Option Config.Parsed

def readFile (h : Host IO) (flag : Option String) : ExceptT UInt32 IO File := do
  let parsed ← orDie h (← Config.load flag (pure h.config))
  return { name := (flag <|> h.config).getD "the settings file (neither XDG_CONFIG_HOME nor HOME is set)", parsed }

def File.noMachine (f : File) (n : String) : String :=
  if f.parsed.isSome then s!"no machine {n} in {f.name}" else s!"no machine {n}: {f.name} does not exist"

/-- How the file's machines are reached, with the flags `o`. -/
def File.via (f : File) (o : Config.Options) : Via := fun n =>
  if (Config.resolve f.parsed o none).machines.contains n then opPrefix (Config.resolve f.parsed o (some n))
  else .error (f.noMachine n)

/-- A machine named on the command line: none for here, or one the file names. -/
def File.target (f : File) (n : String) : Except String (Option String) :=
  if n == "here" then .ok none
  else if (Config.resolve f.parsed {} none).machines.contains n then .ok (some n)
  else .error (f.noMachine n)

/-- What a machine answered to `ls`, or why it did not. -/
def lsOf (h : Host IO) (via : Via) (mach : Option String) : IO (Except String Ls) := do
  match ← ask h via mach ["ls"] with
  | .error e => return .error e
  | .ok r =>
    if r.code != 0 then return .error (if r.err.isEmpty then s!"ls failed (exit {r.code})" else r.err)
    match parseLs r.out with
    | some l => return .ok l
    | none => return .error "unreachable (its ls does not read)"

/-- Whether claimed memory is enforced on a machine with these settings and capabilities. -/
def enforcement (limit : Bool) (caps : Wrap.Caps) : Enforcement :=
  if !limit then .unlimited else if caps.systemdRun then .scope else .noScope

/-- The line that says whether claimed memory is enforced, on `where_` (here, there). -/
def Enforcement.line (e : Enforcement) (where_ : String) : String :=
  match e with
  | .unlimited => "  claimed memory is not enforced (limit = false)"
  | .scope => s!"  claimed memory is enforced {where_} (a systemd scope per job)"
  | .noScope => s!"  claimed memory is not enforced {where_} (no systemd user scope): a reservation only"

/-- The show of `names` (empty: here and every configured machine), every machine asked at once; each says whether
claimed memory is enforced on it. -/
def showCmd (h : Host IO) (f : File) (names : List String) (json : Bool) : ExceptT UInt32 IO Unit := do
  let s := Config.resolve f.parsed {} none
  let names := if names.isEmpty then "here" :: s.machines else names.eraseDups
  let targets ← names.mapM fun n => do pure (n, ← orDie h (f.target n))
  let via := f.via {}
  let caps ← if s.limit && targets.any (·.2.isNone) then some <$> IO.asTask h.caps .dedicated else pure none
  let tasks ← targets.mapM fun (n, c) => do
    let t ← IO.asTask (lsOf h via c) .dedicated
    pure (n, c, t)
  let here : Enforcement ← match caps with
    | some t => do
      match ← IO.wait t with
      | .ok c => pure (enforcement true c)
      | .error _ => pure (enforcement true { systemdRun := false, ionice := false, os := .other })
    | none => pure (enforcement s.limit { systemdRun := false, ionice := false, os := .other })
  let now ← h.now
  let mut out := []
  let mut js := []
  for (n, c, t) in tasks do
    match ← IO.wait t with
    | .ok (.ok l) =>
      let l := if c.isNone then { l with enforced := some here } else l
      out := out ++ render n l now ++ (l.enforced.map (·.line (if c.isNone then "here" else "there"))).toList
      let j := l.json now
      js := js ++ [(n, j)]
    | .ok (.error e) =>
      out := out ++ [s!"{n}: {e}"]
      js := js ++ [(n, Json.mkObj [("state", .str (if e.startsWith "unreachable" then "unreachable" else "refused")), ("why", .str e)])]
    | .error e => out := out ++ [s!"{n}: unreachable ({e})"]; js := js ++ [(n, Json.mkObj [("state", .str "unreachable")])]
  if json then h.out (Json.mkObj (("v", .int JSON_VERSION) :: js)).compress else for l in out do h.out l

/-- An op on a machine that must succeed: none, or the error naming the machine. -/
def must (h : Host IO) (via : Via) (n : String) (c : Option String) (args : List String) : ExceptT UInt32 IO Unit := do
  if (← (call h via c args : IO _)).isNone then die h s!"{n}: no answer"

/-- `claim [show] …`, `cap`, `reserve` and `off|on`. -/
def compute (h : Host IO) (args : List String) : ExceptT UInt32 IO Unit := do
  let (pos, fl) ← orBad h (Args.parse ["--cores", "--mem", "--config"] ["--json"] args ([], []))
  let f ← readFile h (fl.get "--config")
  let via := f.via {}
  let usage : String := "claim [show] [--json] [here|<machine>…] | cap <machine|here> [--cores N|all] [--mem G|all] | reserve <machine|here> <cores> [--mem G] | off|on <machine|here>"
  let gib (what x : String) : Except String String := (Args.kib what x).map toString
  let mem := fl.get "--mem"
  match pos with
  | ["cap", n] =>
    let c ← orDie h (f.target n)
    let cs ← match fl.get "--cores" with
      | none => pure "="
      | some "all" => pure "-"
      | some x => do discard <| orBad h (Args.count "--cores" x); pure x
    let mm ← match mem with
      | none => pure "="
      | some "all" => pure "-"
      | some x => orBad h (gib "--mem" x)
    must h via n c ["cap", cs, mm]
  | ["reserve", n, c] =>
    let t ← orDie h (f.target n)
    let cs ← orBad h (Args.count0 "reserve" c)
    let mm ← match mem with
      | none => pure "0"
      | some x => orBad h (gib "--mem" x)
    must h via n t ["reserve", toString cs, mm]
  | [w, n] =>
    if w == "off" || w == "on" then must h via n (← orDie h (f.target n)) [w]
    else if w == "show" then showCmd h f [n] (fl.has "--json")
    else if fl.has "--cores" || fl.has "--mem" then bad h usage
    else showCmd h f [w, n] (fl.has "--json")
  | "show" :: names => showCmd h f names (fl.has "--json")
  | names =>
    if names.any (["cap", "reserve", "off", "on"].contains ·) || fl.has "--cores" || fl.has "--mem" then bad h usage
    showCmd h f names (fl.has "--json")

/-- The claim here that one of this process's ancestors holds, joined: this process holds it too. Its id, cores and memory. -/
def nestedIn (h : Host IO) (pid : Nat) : IO (Option (String × Int × Int)) := do
  let anc ← h.ancestors
  if anc.isEmpty then return none
  let r ← callReply h Via.hereOnly none ("held" :: anc.map toString)
  let [id, c, m] := words r.out | return none
  let (some c, some m) := (parseInt c, parseInt m) | return none
  let j ← callReply h Via.hereOnly none ["hold", id, toString pid]
  return if j.code == 0 then some (id, c, m) else none

/-- Runs `job` under the claim `g` here, in `dir`, wrapped as the settings and the machine allow (`scope` false: no memory
scope of its own), the job a holder of the claim once it runs: its exit code, with a line for a job its scope stopped for
memory. -/
def runJob (h : Host IO) (s : Config.Settings) (caps : Wrap.Caps) (g : Wrap.Grant) (job : List String) (scope : Bool)
    (dir : String) : IO UInt32 := do
  let w := Wrap.wrap caps { s with limit := s.limit && scope } g job
  let rc ← h.spawn { argv := w.argv, cwd := some dir,
                     started := fun p => discard <| callReply h Via.hereOnly none ["hold", g.id, toString p] }
  if let some u := w.unit then
    if rc != 0 then
      let result := (← h.run ["systemctl", "--user", "show", "-p", "Result", "--value", u]).map (strip ·.2)
      let o := Wrap.finish w g rc.toNat result
      if let some msg := o.message then h.err msg
      if let some ru := o.resetFailed then discard <| h.run ["systemctl", "--user", "reset-failed", ru]
  return rc

/-- The world's processes as `Jobs.state` asks about them. -/
def jobProcs (h : Host IO) : Jobs.Procs := ⟨h.procs, h.group⟩

/-- Starts `job` under the claim `g` here, in `dir`, detached, as a job of its own (`Jobs.create`): a supervisor
(`claim supervise`) in its own session holds the claim, runs the job with its output in the job's `log`, ends its part in the
claim as `leave` does and then writes the job's exit code to `rc`, so a job `wait` saw end has left its claim. Its pid and
start time are in `pid` before this returns. The job's id. -/
def detachJob (h : Host IO) (s : Config.Settings) (caps : Wrap.Caps) (g : Wrap.Grant) (job : List String) (scope : Bool)
    (dir : String) (keep : Bool) (ttl : Int) : ExceptT UInt32 IO String := do
  let jid ← (Jobs.create h.dir g.id : IO _)
  let d := Jobs.dir h.dir jid
  IO.FS.writeFile (d ++ "/claim") (g.id ++ "\n")
  IO.FS.writeFile (d ++ "/cmd") (" ".intercalate job ++ "\n")
  IO.FS.writeFile (d ++ "/log") ""
  let w := Wrap.wrap caps { s with limit := s.limit && scope } g job
  let argv := h.self ++ ["supervise", "--id", g.id, "--job", jid, "--mem", toString g.memKib, "--ttl", toString ttl] ++
    (w.unit.elim [] fun u => ["--unit", u]) ++ (if keep then ["--keep"] else []) ++
    ["--", "sh", "-c", "exec \"$@\" >>\"$0\" 2>&1", d ++ "/log"] ++ w.argv
  let some sp ← (h.detach argv dir : IO _) | do
    try IO.FS.removeDirAll d catch _ => pure ()
    die h "the job's supervisor did not start"
  discard <| (callReply h Via.hereOnly none ["hold", g.id, toString sp] : IO _)
  let st := ((← h.procs [sp]).bind (·.lookup sp)).getD "-"
  Jobs.writeWhole (d ++ "/pid") s!"{sp} {st}\n"
  return jid

/-- The flags of a sized request, as `run` and `take` take them. -/
def sizeFlags : List String := ["--cores", "--mem", "--est", "--who", "--poll", "--steady", "--config", "--on", "--ttl", "--wire"]

/-- A sized request as its flags give it: the settings file, the flags' settings and what they come to here, the size. -/
structure Request where
  f : File
  o : Config.Options
  s : Config.Settings
  cores : String
  mem_kb : Int
  est : Option Int
  coresFixed : Bool
  memFixed : Bool
  /-- `--ttl`, in seconds -/
  ttl : Int

def request (h : Host IO) (fl : Args.Flags) : ExceptT UInt32 IO Request := do
  let cores? ← match fl.get "--cores" with
    | some c => do pure (some (← orBad h (Args.cores "--cores" c)))
    | none => pure none
  let whole := cores? == some none
  if whole && fl.has "--mem" then bad h "--mem: not with --cores all (the available memory is claimed)"
  let est ← match fl.get "--est" with
    | some s => do pure (some (← orBad h (Args.seconds "--est" s)))
    | none => pure none
  let opt (k : String) (p : String → String → Except String Int) : ExceptT UInt32 IO (Option Int) :=
    match fl.get k with
    | some x => do pure (some (← orBad h (p k x)))
    | none => pure none
  let ttl ← opt "--ttl" Config.secondsOf
  if ttl.any (· < 1) then bad h "--ttl: at least a second"
  let o : Config.Options := {
    cores := cores?.bind id, memKib := ← opt "--mem" Args.sizeKib, pollMs := ← opt "--poll" (Args.durationMs · ·),
    steadyS := ← opt "--steady" Config.secondsOf, noNice := fl.has "--no-nice", noLimit := fl.has "--no-limit" }
  let f ← readFile h (fl.get "--config")
  let s := Config.resolve f.parsed o none
  return { f, o, s, cores := if whole then "all" else toString s.cores, mem_kb := if whole then 0 else s.memKib, est,
           coresFixed := fl.has "--cores", memFixed := fl.has "--mem" || whole, ttl := ttl.getD Ledger.TIMED }

/-- The machines `--on` names: here when absent; `any`: here and every configured machine. -/
def File.candidates (f : File) (on : Option String) : Except String (List (Option String)) :=
  match on with
  | none => .ok [none]
  | some "any" => .ok (none :: (Config.resolve f.parsed {} none).machines.map some)
  | some n => (f.target n).map ([·])

/-- The claim loop's request for `r` on `cands`; `ttl`: every claim timed, here too. -/
def Request.ask (r : Request) (cands : List (Option String)) (id who cmd : String) (pid : Nat) (ttl : Option Int) : Ask :=
  { cands, usable := cands, stateOf := fun _ => "connected", id, cores := r.cores, mem_kb := r.mem_kb, est := r.est, who, cmd,
    pid, pollMs := r.s.pollMs.toNat, coresFixed := r.coresFixed, memFixed := r.memFixed, steadyS := r.s.steadyS,
    via := r.f.via r.o, ttl }

/-- A fresh claim id: the name, this process and the time. -/
def newId (who : String) (pid : Nat) (now : Int) : String :=
  s!"{String.map (fun c => if c.isAlphanum || c == '.' || c == '_' || c == '-' then c else '_') who}-{pid}-{now}"

/-- A claim named as `id` (here) or `id@machine`. -/
def File.ref (f : File) (x : String) : Except String (String × Option String) :=
  match x.splitOn "@" with
  | [id] => if Ledger.okId id then .ok (id, none) else .error s!"not a claim id: {x}"
  | [id, m] => if Ledger.okId id then (f.target m).map (id, ·) else .error s!"not a claim id: {x}"
  | _ => .error s!"not a claim id: {x}"

/-- Ends this process's part in claim `id` here, which it holds: when no other process holds it, it is dropped, or with
`keep` timed for `ttl` seconds from now, in the same step that takes this holder off (a claim the drain stopped is dropped). Whether the claim was stopped by the drain. -/
def leave (h : Host IO) (id : String) (pid : Nat) (keep : Bool) (ttl : Int) : IO Bool := do
  let r ← callReply h Via.hereOnly none (["unhold", id, toString pid] ++ if keep then [toString ttl] else [])
  if r.code != 0 then return false
  let [live, stopped] := words r.out | return false
  if live == "0" && (!keep || stopped == "1") then release h Via.hereOnly none id
  return stopped == "1"

/-- The exit code of a `claim run` or supervisor whose claim the drain stopped. -/
def DRAINED : UInt32 := 75

/-- What `run --detach` prints of the job it started under claim `claim`: its id (`JOB@M` on another machine), or its JSON. -/
def detached (json : Bool) (mach : Option String) (claim job : String) : String :=
  if json then
    (Json.mkObj [("v", .int JSON_VERSION), ("machine", .str (nameOf mach)), ("claim", .str claim), ("job", .str job)]).compress
  else match mach with
    | some m => s!"{job}@{m}"
    | none => job

/-- How often a remote run tries to reattach to its job before it gives up. -/
def TRIES : Nat := 5

/-- Refuses a `--wire` other than this claim's, before anything else. -/
def wireCheck (h : Host IO) (fl : Args.Flags) : ExceptT UInt32 IO Unit := do
  if let some v := fl.get "--wire" then
    if v != toString PROTOCOL then
      h.err s!"claim: the caller speaks wire {v}, this claim speaks wire {PROTOCOL}"
      throw 2

/-- The argv that runs `claim <words…>` on machine `m` through its transport. -/
def File.there (f : File) (o : Config.Options) (m : String) : Except String (List String → List String) :=
  let s := Config.resolve f.parsed o (some m)
  s.transportArgv.map fun pre ws => remoteArgv (pre ++ [s.remote]) ws

/-- Copies job `id`'s log on `m` from where it stands to this stdout (`-f`: until the job ends), through `there`;
a dropped connection is said on stderr and reattached from the byte it reached, `TRIES` times without progress at most. -/
def relayLog (h : Host IO) (there : List String → List String) (m id : String) (follow : Bool) (pollMs : Nat) :
    ExceptT UInt32 IO Unit := do
  let off ← IO.mkRef 0
  let mut fails := 0
  repeat
    let before ← off.get
    let r ← (h.stream (there (["log", "--wire", toString PROTOCOL, "--from", toString before] ++
      (if follow then ["-f"] else []) ++ [id])) fun b => do h.write b; off.modify (· + b.size) : IO _)
    match r with
    | some 0 => return
    | some 1 | some 2 => die h s!"{m}: claim log {id} failed"
    | _ =>
      fails := if (← off.get) > before then 1 else fails + 1
      if fails ≥ TRIES then die h s!"{m}: the connection dropped {TRIES} times; the job runs on there: claim wait {id}@{m}"
      h.err s!"claim: {m}: the connection dropped; reattaching"
      h.sleep pollMs

/-- What `claim wait --json` answered. -/
def waitAnswer (out : String) : Option Jobs.State := do
  let j ← (Json.parse (strip out)).toOption
  match (← j.get? "state").str? with
  | "exited" => return .exited (← (← j.get? "rc").int?)
  | "drained" => return .drained
  | "lost" => return .lost
  | _ => none

/-- The end of job `id` on `m`, asked through `there` until it answers, `TRIES` times at most. -/
def remoteWait (h : Host IO) (there : List String → List String) (m id : String) (pollMs : Nat) :
    ExceptT UInt32 IO Jobs.State := do
  let mut fails := 0
  repeat
    match ← (h.run (there ["wait", "--wire", toString PROTOCOL, "--json", id]) : IO _) with
    | some (c, out) =>
      if let some st := waitAnswer out then return st
      if c != 255 then die h s!"{m}: claim wait {id} failed"
    | none => pure ()
    fails := fails + 1
    if fails ≥ TRIES then die h s!"{m}: no answer to claim wait {id}"
    h.err s!"claim: {m}: the connection dropped; asking again"
    h.sleep pollMs
  return .lost

/-- A job's end as `wait` says it: its exit code, 75 for one the drain stopped, 255 for a lost one, with a stderr line. -/
def ended (h : Host IO) (id : String) (st : Jobs.State) (json : Bool) : IO UInt32 := do
  match st with
  | .exited rc =>
    if json then h.out (Json.mkObj [("v", .int JSON_VERSION), ("state", .str "exited"), ("rc", .int rc)]).compress
    return rc.toNat.toUInt32
  | .drained =>
    if json then h.out (Json.mkObj [("v", .int JSON_VERSION), ("state", .str "drained"), ("rc", .int DRAINED.toNat)]).compress
    h.err s!"claim: job {id} was stopped: its machine was drained"
    return DRAINED
  | _ =>
    if json then h.out (Json.mkObj [("v", .int JSON_VERSION), ("state", .str "lost"), ("rc", .null)]).compress
    h.err s!"claim: job {id} was lost: its supervisor ended without its exit code"
    return 255

/-- Runs `cmd` on `m` under its claim `id`: `claim run --claim id --dir dir --detach` there, which answers the job's id, then,
unless `--detach`, its log followed and its exit code. A claim that this run `took` is dropped when the job does not start. -/
def remoteRun (h : Host IO) (r : Request) (fl : Args.Flags) (m id : String) (cmd : List String) (dir : String)
    (took : Bool) : ExceptT UInt32 IO UInt32 := do
  let there ← orDie h (r.f.there r.o m)
  let pass := (if fl.has "--no-nice" then ["--no-nice"] else []) ++ (if fl.has "--no-limit" then ["--no-limit"] else []) ++
    (if fl.has "--keep" then ["--keep", "--ttl", s!"{r.ttl}s"] else [])
  let started ← (h.run (there (["run", "--wire", toString PROTOCOL, "--claim", id, "--dir", dir, "--detach"] ++ pass ++
    ["--"] ++ cmd)) : IO _)
  let jid := started.bind fun (c, out) => if c == 0 && Ledger.okId (strip out) then some (strip out) else none
  let some jid := jid | do
    if took then (release h (r.f.via r.o) (some m) id : IO Unit)
    h.err s!"claim: {m}: the job did not start"
    match started with
    | some (127, _) => throw 127
    | some (255, _) => throw 255
    | _ => throw 1
  if fl.has "--detach" then
    h.out (detached (fl.has "--json") (some m) id jid)
    return 0
  relayLog h there m jid true r.s.pollMs.toNat
  return ← (ended h s!"{jid}@{m}" (← remoteWait h there m jid r.s.pollMs.toNat) false : IO _)

/-- `claim run [--on M|any] [--claim ID[@M]] [--keep] [--ttl D] [--dir D] [--detach] [--cores N|all] [--mem SIZE] [--est S]
[--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] [--config FILE] -- cmd…`. With `--claim`, the command runs
under that claim, which this process and the job then hold; inside a claim an ancestor holds here, it runs in that one.
Either way it neither claims nor waits, and drops the claim at the end only when no other process holds it (`--keep`:
times it for `--ttl`). On another machine the command runs detached there and is followed from here. -/
def runCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (opts, cmd) := (args.takeWhile (· != "--"), (args.dropWhile (· != "--")).drop 1)
  let usage := "usage: claim run [--on M|any] [--claim ID[@M]] [--keep] [--ttl D] [--dir D] [--detach] [--cores N|all] [--mem SIZE] [--est S] [--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] [--json] [--config FILE] -- <cmd…>"
  if cmd.isEmpty then bad h usage
  let (pos, fl) ← orBad h (Args.parse (sizeFlags ++ ["--claim", "--dir"]) ["--no-nice", "--no-limit", "--keep", "--detach", "--json"]
    opts ([], []))
  wireCheck h fl
  if let p :: _ := pos then bad h s!"unexpected {p} before --"
  if fl.has "--keep" && !fl.has "--claim" then bad h "--keep: only with --claim"
  if fl.has "--json" && !fl.has "--detach" then bad h "--json: only with --detach (otherwise the job's own output is what is printed)"
  if fl.has "--claim" && (fl.has "--on" || fl.has "--cores" || fl.has "--mem" || fl.has "--est") then
    bad h "--claim: the claim's own size and machine; no --on, --cores, --mem or --est"
  let r ← request h fl
  let cands ← orDie h (r.f.candidates (fl.get "--on"))
  let claimRef ← match fl.get "--claim" with
    | some x => do pure (some (← orBad h (r.f.ref x)))
    | none => pure none
  let remote := cands.all (·.isSome) || claimRef.any (·.2.isSome)
  let dir ← match fl.get "--dir" with
    | some d =>
      if remote || cands.length > 1 || (← System.FilePath.isDir d) then pure d
      else die h s!"{d}: no such directory here; name the job's directory with --dir"
    | none => h.cwd
  let notFound (w : String) : ExceptT UInt32 IO Unit := do
    unless ← h.found w do h.err s!"claim: {w}: command not found"; throw 127
  let word := cmd.headD ""
  unless remote || word.contains '{' do notFound word
  let caps ← h.caps
  let pid := (← IO.Process.getPID).toNat
  let detach := fl.has "--detach"
  let under (id : String) (c m : Int) (others : Bool) (keep : Bool) : ExceptT UInt32 IO UInt32 := do
    unless ← System.FilePath.isDir dir do
      discard (leave h id pid keep r.ttl : IO Bool)
      die h s!"{dir}: no such directory here; name the job's directory with --dir"
    let g : Wrap.Grant := { cores := c, memKib := m, id }
    let job := Wrap.substArgv g cmd
    if word.contains '{' then
      try notFound (job.headD "") catch e => do discard (leave h id pid keep r.ttl : IO Bool); throw e
    if detach then
      let jid ← try detachJob h r.s caps g job (!others) dir keep r.ttl
        catch e => do discard (leave h id pid keep r.ttl : IO Bool); throw e
      discard (leave h id pid keep r.ttl : IO Bool)
      h.out (detached (fl.has "--json") none id jid)
      return 0
    let rc ← (runJob h r.s caps g job (!others) dir : IO _)
    if ← (leave h id pid keep r.ttl : IO Bool) then
      h.err "claim: the job was stopped: this machine was drained"
      return DRAINED
    return rc
  if let some (id, mach) := claimRef then
    if let some m := mach then return ← remoteRun h r fl m id cmd dir false
    let j ← (callReply h Via.hereOnly none ["hold", id, toString pid] : IO _)
    if j.code == 3 then
      h.err s!"claim: no claim {id} here (it ended, or its time ran out)"
      return 255
    if j.code != 0 then die h (if j.err.isEmpty then s!"hold {id} failed" else j.err)
    let [some c, some m, some o] := (words j.out).map parseInt | die h s!"hold {id}: {j.out.quote}"
    return ← under id c m (o != 0) (fl.has "--keep")
  if cands == [none] then
    if let some (id, c, m) ← (nestedIn h pid : IO _) then return ← under id c m true false
  let who := fl.get "--who" |>.getD (((cmd.headD "job").splitOn "/").getLastD "job")
  let id := newId who pid (← h.now)
  let ask := r.ask cands id who (" ".intercalate cmd) pid none
  let some (chosen, got, gotMem) ← (acquire h ask : IO _) | return 255
  if let some m := chosen then return ← remoteRun h r fl m id cmd dir true
  under id got gotMem false false

/-- `claim supervise --id CLAIM --job JOB --mem KIB --ttl S [--unit U] [--keep] -- argv…`: a detached job's supervisor (`detachJob`). -/
def superviseCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (opts, argv) := (args.takeWhile (· != "--"), (args.dropWhile (· != "--")).drop 1)
  let (_, fl) ← orBad h (Args.parse ["--id", "--job", "--mem", "--ttl", "--unit"] ["--keep"] opts ([], []))
  let some id := fl.get "--id" | bad h "supervise: no --id"
  let some job := fl.get "--job" | bad h "supervise: no --job"
  let mem ← orBad h (Args.count0 "--mem" ((fl.get "--mem").getD "0"))
  let ttl ← orBad h (Args.count "--ttl" ((fl.get "--ttl").getD (toString Ledger.TIMED)))
  let d := Jobs.dir h.dir job
  let note (s : String) : IO Unit := do
    let f ← IO.FS.Handle.mk (d ++ "/log") .append
    f.putStrLn s
  let h := { h with err := note }
  let pid := (← IO.Process.getPID).toNat
  let rc : UInt32 ← (h.spawn { argv, cwd := none, started := fun p => discard <| callReply h Via.hereOnly none ["hold", id, toString p] } : IO UInt32)
  if let some u := fl.get "--unit" then
    if rc != 0 then
      let result := (← h.run ["systemctl", "--user", "show", "-p", "Result", "--value", u]).map (strip ·.2)
      let o := Wrap.finish { argv, unit := some u, enforced := true } { cores := 0, memKib := mem, id } rc.toNat result
      if let some msg := o.message then note msg
      if let some ru := o.resetFailed then discard <| h.run ["systemctl", "--user", "reset-failed", ru]
  if ← (leave h id pid (fl.has "--keep") ttl : IO Bool) then
    IO.FS.writeFile (d ++ "/drained") ""
    Jobs.writeWhole (d ++ "/rc") s!"{DRAINED}\n"
  else Jobs.writeWhole (d ++ "/rc") s!"{rc}\n"
  return 0

/-- `claim wait JOB[@M] [--json]`: waits for a detached job and exits with its code, as often as it is asked; a lost job (its
supervisor and process group ended without a code) is 255. -/
def waitCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (pos, fl) ← orBad h (Args.parse ["--config", "--wire", "--poll"] ["--json"] args ([], []))
  wireCheck h fl
  let [x] := pos | bad h "usage: claim wait JOB[@M] [--json]"
  let f ← readFile h (fl.get "--config")
  let (id, mach) ← orBad h (f.ref x)
  let json := fl.has "--json"
  if let some m := mach then
    let poll := (Config.resolve f.parsed {} none).pollMs.toNat
    return ← (ended h x (← remoteWait h (← orDie h (f.there {} m)) m id poll) json : IO _)
  repeat
    match ← (Jobs.state (jobProcs h) h.dir id : IO _) with
    | .none => die h s!"no job {id} here"
    | .running => h.sleep 200
    | .exited rc => return ← (ended h id (.exited rc) json : IO _)
    | .drained => return ← (ended h id .drained json : IO _)
    | .lost => return ← (ended h id .lost json : IO _)
  return 255

/-- `claim log JOB[@M] [-f] [--from N]`: a detached job's output (from byte N), `-f`: followed until the job ends. -/
def logCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (pos, fl) ← orBad h (Args.parse ["--config", "--wire", "--from"] ["-f"] args ([], []))
  wireCheck h fl
  let [x] := pos | bad h "usage: claim log JOB[@M] [-f] [--from N]"
  let start ← orBad h (Args.count0 "--from" ((fl.get "--from").getD "0"))
  let f ← readFile h (fl.get "--config")
  let (id, mach) ← orBad h (f.ref x)
  if let some m := mach then
    relayLog h (← orDie h (f.there {} m)) m id (fl.has "-f") (Config.resolve f.parsed {} none).pollMs.toNat
    return 0
  if (← (Jobs.state (jobProcs h) h.dir id : IO _)) == .none then die h s!"no job {id} here"
  Jobs.copyLog h.dir id start.toNat (fl.has "-f") (return (← Jobs.state (jobProcs h) h.dir id) != .running) (h.sleep 200) h.write
  return 0

/-- What `take` prints of a grant: `<machine> <id>`, or its JSON. -/
def granted (json : Bool) (state : Option String) (mach : Option String) (id : String) (c m expires : Int) : String :=
  if json then
    (Json.mkObj ([("v", .int JSON_VERSION)] ++ (state.toList.map fun s => ("state", .str s)) ++
      [("machine", .str (nameOf mach)), ("id", .str id), ("cores", .int c), ("mem_kb", .int m), ("expires", .int expires)])).compress
  else s!"{nameOf mach} {id}"

/-- `claim take [--on M|any] [--cores N|all] [--mem G] [--est S] [--ttl D] [--who W] [--id ID] [--no-wait] [--json]`: a
claim held by no process, alive for `--ttl` (15m) from its grant. `--no-wait`: one try on each machine, leaving a ticket
where it waits. -/
def takeCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (pos, fl) ← orBad h (Args.parse (sizeFlags ++ ["--id"]) ["--no-wait", "--json"] args ([], []))
  wireCheck h fl
  if let p :: _ := pos then bad h s!"unexpected {p}"
  let r ← request h fl
  let cands ← orDie h (r.f.candidates (fl.get "--on"))
  let pid := (← IO.Process.getPID).toNat
  let who := fl.get "--who" |>.getD "take"
  let id ← match fl.get "--id" with
    | some i => if Ledger.okId i then pure i else bad h s!"--id: not a claim id: {i}"
    | none => pure (newId who pid (← h.now))
  let ask := r.ask cands id who "take" pid (some r.ttl)
  let json := fl.has "--json"
  let say (state : String) : IO Unit :=
    h.out (if json then (Json.mkObj [("v", .int JSON_VERSION), ("state", .str state), ("id", .str id)]).compress
           else s!"{state} {id}")
  if fl.has "--no-wait" then
    match ← (once h ask : IO _) with
    | .granted c n g => h.out (granted json (some "granted") c id n g ((← h.now) + r.ttl)); return 0
    | .waiting _ => say "waiting"; return 0
    | .never => say "never"; return 255
    | .off => say "off"; return 255
    | .unreachable => die h "no machine answered"
  let some (c, n, g) ← (acquire h ask : IO _) | return 255
  h.out (granted json none c id n g ((← h.now) + r.ttl))
  return 0

/-- `claim renew ID[@M] [--ttl D]` and `claim drop ID[@M]`. -/
def claimOp (h : Host IO) (verb : String) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (pos, fl) ← orBad h (Args.parse ["--ttl", "--config"] [] args ([], []))
  let [x] := pos | bad h s!"usage: claim {verb} ID[@M]{if verb == "renew" then " [--ttl D]" else ""}"
  if verb == "drop" && fl.has "--ttl" then bad h "drop: no --ttl"
  let ttl ← match fl.get "--ttl" with
    | some d => do
      let s ← orBad h (Config.secondsOf "--ttl" d)
      if s < 1 then bad h "--ttl: at least a second"
      pure s
    | none => pure Ledger.TIMED
  let f ← readFile h (fl.get "--config")
  let (id, mach) ← orBad h (f.ref x)
  let r ← (callReply h (f.via {}) mach (if verb == "drop" then ["drop", id] else ["renew", id, toString ttl]) : IO _)
  if r.code == 3 then die h s!"no claim {id} on {nameOf mach}"
  if r.code != 0 then die h r.err
  return 0

/-- `claim op [--config FILE] <machine|here> [--wire VERSION] <op> args…`: the ledger op, its output as is after this claim's
`claim-op` line; a `--wire` other than this claim's is refused before the ledger is read. -/
def opCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (flag, rest) := match args with
    | "--config" :: p :: rest => (some p, rest)
    | rest => (none, rest)
  let (mach, op) ← match rest with
    | m :: op@(_ :: _) => pure (m, op)
    | _ => bad h "usage: claim op [--config FILE] <machine|here> [--wire VERSION] <op> <args…>"
  let op ← match op with
    | "--wire" :: v :: op =>
      if v != toString PROTOCOL then
        h.out opHeader
        h.err s!"claim: the caller speaks wire {v}, this claim speaks wire {PROTOCOL}"
        throw 2
      pure op
    | op => pure op
  let (c, via) ← if mach == "here" then pure (none, Via.hereOnly) else do
    let f ← readFile h flag
    pure (← orDie h (f.target mach), f.via {})
  let r ← (callReply h via c op : IO _)
  let r ← if mach == "here" && op == ["ls"] && r.code == 0 then do
      let limit ← match ← Config.load flag (pure h.config) with
        | .ok f => pure (Config.resolve f {} none).limit
        | .error _ => pure true
      pure { r with out := r.out ++ s!"enforced {(enforcement limit (← h.caps)).word}\n" }
    else pure r
  h.out opHeader
  unless r.out.isEmpty do h.out (if r.out.endsWith "\n" then String.ofList r.out.toList.dropLast else r.out)
  unless r.err.isEmpty do h.err s!"claim: {r.err}"
  return r.code

/-- `claim drain M [--deadline D] [--grace D] [--poll D] [--json]`: runs on `M` itself, through its transport when it is another
machine, and prints what it did once the machine's claims are gone. -/
def drainCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (pos, fl) ← orBad h (Args.parse ["--deadline", "--grace", "--poll", "--config", "--wire", "--as"] ["--json"] args ([], []))
  wireCheck h fl
  let [n] := pos | bad h "usage: claim drain <machine|here> [--deadline D] [--grace D] [--poll D] [--json]"
  let name := (fl.get "--as").getD n
  let f ← readFile h (fl.get "--config")
  let target ← orDie h (f.target n)
  let deadlineArg := (fl.get "--deadline").getD "10m"
  let graceArg := (fl.get "--grace").getD "30s"
  let when_ ← orBad h (Drain.parseWhen deadlineArg)
  let grace ← orBad h (Drain.parseSeconds "--grace" graceArg)
  let pollMs ← match fl.get "--poll" with
    | some p => do pure (← orBad h (Args.durationMs "--poll" p)).toNat
    | none => pure 1000
  let json := fl.has "--json"
  let report (r : Drain.Result) : IO Unit := h.out (if json then (r.json name).compress else r.text name)
  if let some m := target then
    let there ← orDie h (f.there {} m)
    let buf ← IO.mkRef ByteArray.empty
    let argv := there (["drain", "here", "--wire", toString PROTOCOL, "--as", n, "--json", "--deadline", deadlineArg,
      "--grace", graceArg, "--poll", toString pollMs ++ "ms"])
    let some code ← (h.stream argv fun b => buf.modify (·.append b) : IO _) | die h s!"{m}: the transport did not start"
    if code != 0 then
      die h s!"{m}: the drain ended with exit {code}; the machine stays off, and its deadline is enforced only while the drain runs"
    let text := (String.fromUTF8? (← buf.get)).getD ""
    let some r := (Json.parse (strip text)).toOption.bind Drain.Result.ofJson | die h s!"{m}: unreadable answer to drain: {text.quote}"
    report r
    return 0
  let now ← h.now
  let deadline ← match when_ with
    | .after s => pure (now + s)
    | .clock t =>
      let out ← (h.run ["date", "+%H:%M:%S"] : IO _)
      let some here := out.bind fun (c, o) => if c == 0 then Drain.parseTimeOfDay o else none
        | die h "cannot read the local time (date +%H:%M:%S)"
      pure (now + Drain.secondsUntil here t)
  match ← (Drain.run h name deadline grace pollMs).run with
  | .error e => die h s!"drain {name}: {e}"
  | .ok r => report r; return 0

/-- The commands that are claim's own: a plugin of the same name is never run. -/
def commands : List String :=
  ["show", "cap", "reserve", "off", "on", "run", "take", "renew", "drop", "wait", "log", "drain", "op", "supervise", "help", "version"]

/-- The help, then the plugins on PATH. -/
def helpWithPlugins (h : Host IO) : IO Unit := do
  h.out help
  let ps ← h.plugins
  h.out ""
  if ps.isEmpty then h.out "Plugins: none (an executable claim-<name> on PATH is run by claim <name> …; claim help <name> runs claim-<name> --help)"
  else
    h.out "Plugins (an executable claim-<name> on PATH is run by claim <name> …; claim help <name> runs claim-<name> --help):"
    for (n, p) in ps do h.out s!"  {n}  {p}"

/-- `claim help <name>`: a command's help, or its plugin's own. -/
def helpFor (h : Host IO) (name : String) : ExceptT UInt32 IO UInt32 := do
  if commands.contains name then h.out help; return 0
  match (← h.plugins).lookup name with
  | some p => (h.exec p ["--help"] : IO _)
  | none => bad h s!"no command or plugin {name}"

/-- `claim <name> …` for a first word that is no command of claim's: a machine of the settings (or here) is shown, else the
plugin `claim-<name>` on PATH runs with the rest of the words, its exit code claim's; else it is a usage error. -/
def named (h : Host IO) (name : String) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let flag := (args.dropWhile (· != "--config")).drop 1 |>.head?
  let parsed ← (Config.load flag (pure h.config) : IO _)
  let machines := match parsed with | .ok p => (Config.resolve p {} none).machines | .error _ => []
  if name == "here" || machines.contains name then
    compute h args
    return 0
  let plugins ← if okPluginName name then (h.plugins : IO _) else pure []
  match plugins.lookup name with
  | some p => (h.exec p (args.drop 1) : IO _)
  | none =>
    match parsed with
    | .error e => die h e
    | .ok p =>
      let f : File := { name := (flag <|> h.config).getD "the settings file (neither XDG_CONFIG_HOME nor HOME is set)", parsed := p }
      bad h s!"unknown command {name}: {f.noMachine name}, and no claim-{name} on PATH"

/-- `claim version [--json]`: claim's version and its wire version. -/
def versionCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (pos, fl) ← orBad h (Args.parse [] ["--json"] args ([], []))
  if let p :: _ := pos then bad h s!"unexpected {p}"
  h.out (if fl.has "--json" then (Json.mkObj [("v", .int JSON_VERSION), ("version", .str VERSION), ("wire", .nat PROTOCOL)]).compress
         else s!"claim {VERSION} (wire {PROTOCOL})")
  return 0

/-- `claim` on a world `h`. -/
def cli (h : Host IO) (args : List String) : IO UInt32 := do
  let r ← match args with
    | ["-h"] | ["--help"] | ["help"] => do helpWithPlugins h; pure (.ok 0)
    | "help" :: name :: _ => (helpFor h name).run
    | "op" :: rest => (opCmd h rest).run
    | "run" :: rest => (runCmd h rest).run
    | "take" :: rest => (takeCmd h rest).run
    | "wait" :: rest => (waitCmd h rest).run
    | "log" :: rest => (logCmd h rest).run
    | "supervise" :: rest => (superviseCmd h rest).run
    | "drain" :: rest => (drainCmd h rest).run
    | ["--version"] => (versionCmd h []).run
    | ["--skill"] => do h.out Skill.text; pure (.ok 0)
    | "version" :: rest => (versionCmd h rest).run
    | "renew" :: rest => (claimOp h "renew" rest).run
    | "drop" :: rest => (claimOp h "drop" rest).run
    | name :: _ =>
      if name.startsWith "-" || commands.contains name then (compute h args *> pure 0).run else (named h name args).run
    | [] => (compute h args *> pure 0).run
  match r with | .ok c => pure c | .error c => pure c

end Claims
