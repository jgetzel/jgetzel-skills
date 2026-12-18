import Claims.Args
import Claims.Remote
import Claims.View
import Claims.Acquire
import Claims.Wrap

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
  claim off|on <machine|here>                      refuses every claim / allows them again
  claim run [--cores N|all] [--mem SIZE] [--est S] [--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] -- <cmd…>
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
                                                   holds here, it runs in that claim at once, with its size
  claim op <machine|here> <try|drop|hold|ls|cap|reserve|off|on> <args…>
                                                   a ledger op, its output as is after a first line `claim-op 2` (exit 1:
                                                   failed or no answer, 2: bad args, 3: no such claim)

Every command takes --config FILE. A machine is `here` or one the settings name (`machines`, [machine.NAME] tables); an op
on one runs `<transport> <remote> op here --wire 2 …`, by default
`ssh -o BatchMode=yes -o ConnectTimeout=5 NAME claim op here --wire 2 …`."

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

/-- Whether claimed memory is enforced here, and the line that says so. -/
def enforcement (limit : Bool) (caps : Wrap.Caps) : Bool × String :=
  if !limit then (false, "  claimed memory is not enforced (limit = false)")
  else if caps.systemdRun then (true, "  claimed memory is enforced here (a systemd scope per job)")
  else (false, "  claimed memory is not enforced here (no systemd user scope): a reservation only")

/-- The object `j` with the member `k` put in its alphabetical place. -/
def withKey (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs => .obj (kvs.filter (·.1 < k) ++ #[(k, v)] ++ kvs.filter (·.1 > k))
  | j => j

/-- The show of `names` (empty: here and every configured machine), every machine asked at once; here's says whether
claimed memory is enforced. -/
def showCmd (h : Host IO) (f : File) (names : List String) (json : Bool) : ExceptT UInt32 IO Unit := do
  let s := Config.resolve f.parsed {} none
  let names := if names.isEmpty then "here" :: s.machines else names.eraseDups
  let targets ← names.mapM fun n => do pure (n, ← orDie h (f.target n))
  let via := f.via {}
  let caps ← if s.limit && targets.any (·.2.isNone) then some <$> IO.asTask h.caps .dedicated else pure none
  let tasks ← targets.mapM fun (n, c) => do
    let t ← IO.asTask (lsOf h via c) .dedicated
    pure (n, c, t)
  let here : Bool × String ← match caps with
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
      let (lines, j) := if c.isNone then (render n l now ++ [here.2], withKey (l.json now) "mem_enforced" (.bool here.1))
        else (render n l now, l.json now)
      out := out ++ lines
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

/-- Runs `cmd` under the claim `g` here, wrapped as the settings and the machine allow (`scope` false: no memory scope of its
own), the job a holder of the claim once it runs: its exit code, with a line for a job its scope stopped for memory. -/
def runJob (h : Host IO) (s : Config.Settings) (caps : Wrap.Caps) (g : Wrap.Grant) (job : List String) (scope : Bool) :
    IO UInt32 := do
  let w := Wrap.wrap caps { s with limit := s.limit && scope } g job
  let rc ← h.spawn { argv := w.argv, started := fun p => discard <| callReply h Via.hereOnly none ["hold", g.id, toString p] }
  if let some u := w.unit then
    if rc != 0 then
      let result := (← h.run ["systemctl", "--user", "show", "-p", "Result", "--value", u]).map (strip ·.2)
      let o := Wrap.finish w g rc.toNat result
      if let some msg := o.message then h.err msg
      if let some ru := o.resetFailed then discard <| h.run ["systemctl", "--user", "reset-failed", ru]
  return rc

/-- `claim run [--cores N|all] [--mem SIZE] [--est S] [--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit]
[--config FILE] -- cmd…`. Inside a claim an ancestor holds here, the command runs in it, neither claiming nor waiting. -/
def runCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (opts, cmd) := (args.takeWhile (· != "--"), (args.dropWhile (· != "--")).drop 1)
  if cmd.isEmpty then bad h "usage: claim run [--cores N|all] [--mem SIZE] [--est S] [--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] [--config FILE] -- <cmd…>"
  let (pos, fl) ← orBad h (Args.parse ["--cores", "--mem", "--est", "--who", "--poll", "--steady", "--config"]
    ["--no-nice", "--no-limit"] opts ([], []))
  if let p :: _ := pos then bad h s!"unexpected {p} before --"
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
  let o : Config.Options := {
    cores := cores?.bind id, memKib := ← opt "--mem" Args.sizeKib, pollMs := ← opt "--poll" (Args.durationMs · ·),
    steadyS := ← opt "--steady" Config.secondsOf, noNice := fl.has "--no-nice", noLimit := fl.has "--no-limit" }
  let f ← readFile h (fl.get "--config")
  let s := Config.resolve f.parsed o none
  let notFound (w : String) : ExceptT UInt32 IO Unit := do
    unless ← h.found w do h.err s!"claim: {w}: command not found"; throw 127
  let word := cmd.headD ""
  unless word.contains '{' do notFound word
  let caps ← h.caps
  let pid := (← IO.Process.getPID).toNat
  if let some (id, c, m) ← (nestedIn h pid : IO _) then
    let job := Wrap.substArgv { cores := c, memKib := m, id } cmd
    if word.contains '{' then notFound (job.headD "")
    return ← (runJob h s caps { cores := c, memKib := m, id } job false : IO _)
  let cores := if whole then "all" else toString s.cores
  let mem_kb := if whole then 0 else s.memKib
  let who := fl.get "--who" |>.getD (((cmd.headD "job").splitOn "/").getLastD "job")
  let id := s!"{String.map (fun c => if c.isAlphanum || c == '.' || c == '_' || c == '-' then c else '_') who}-{pid}-{← h.now}"
  let line := " ".intercalate cmd
  let ask : Ask := {
    cands := [none], usable := [none], stateOf := fun _ => "connected",
    id := id, cores := cores, mem_kb := mem_kb, est := est, who := who, cmd := line, pid := pid, pollMs := s.pollMs.toNat,
    coresFixed := fl.has "--cores", memFixed := fl.has "--mem" || whole, steadyS := s.steadyS, via := f.via o }
  let some (_, got, gotMem) ← (acquire h ask : IO _) | return 255
  let g : Wrap.Grant := { cores := got, memKib := gotMem, id }
  let job := Wrap.substArgv g cmd
  if word.contains '{' then
    try notFound (job.headD "") catch e => do (release h ask.via none id : IO Unit); throw e
  let rc ← (runJob h s caps g job true : IO _)
  (release h ask.via none id : IO Unit)
  return rc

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
  h.out opHeader
  unless r.out.isEmpty do h.out (if r.out.endsWith "\n" then String.ofList r.out.toList.dropLast else r.out)
  unless r.err.isEmpty do h.err s!"claim: {r.err}"
  return r.code

/-- `claim` on a world `h`. -/
def cli (h : Host IO) (args : List String) : IO UInt32 := do
  let r ← match args with
    | ["-h"] | ["--help"] | ["help"] => do h.out help; pure (.ok 0)
    | "op" :: rest => (opCmd h rest).run
    | "run" :: rest => (runCmd h rest).run
    | _ => (compute h args *> pure 0).run
  match r with | .ok c => pure c | .error c => pure c

end Claims
