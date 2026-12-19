import Claims.Cmd
import Claims.Jobs
import Claims.Json

/-! `claim wait` and `claim log`: a detached job's end and output, here or, through its transport, on another machine. -/

namespace Claims

/-- How often a remote run tries to reattach to its job before it gives up. -/
def TRIES : Nat := 5

/-- A line machine `m` wrote on stderr, as this side says it: after `claim: ` and the machine's name. -/
def farLine (m line : String) : String :=
  s!"claim: {m}: " ++ if line.startsWith "claim: " then (line.drop 7).toString else line

/-- A handler of machine `m`'s stderr lines: each non-empty one said here as `farLine`, `said` set once one is. -/
def farSay (h : Host IO) (m : String) (said : IO.Ref Bool) (line : String) : IO Unit := do
  unless line.isEmpty do
    said.set true
    h.err (farLine m line)

/-- Runs `claim <words…>` on `m` through `there`: its exit code and stdout (none when the transport did not start), and the
non-empty lines it wrote on stderr, each as this side says it (`farLine`), for the caller to say or not. -/
def farRun (h : Host IO) (there : List String → List String) (m : String) (words : List String) :
    IO (Option (Int × String) × List String) := do
  let said ← IO.mkRef ([] : List String)
  let buf ← IO.mkRef ByteArray.empty
  let code ← h.stream (there words) (fun b => buf.modify (·.append b)) fun l => do
    unless l.isEmpty do said.modify (· ++ [farLine m l])
  let out := (String.fromUTF8? (← buf.get)).getD ""
  return (code.map (·, out), ← said.get)

/-- Copies job `id`'s log on `m` from where it stands to this stdout (`-f`: until the job ends), through `there`;
a dropped connection is said on stderr and reattached from the byte it reached, `TRIES` times without progress at most. -/
def relayLog (h : Host IO) (there : List String → List String) (m id : String) (follow : Bool) (pollMs : Nat) :
    ExceptT UInt32 IO Unit := do
  let off ← IO.mkRef 0
  let mut fails := 0
  repeat
    let before ← off.get
    let said ← IO.mkRef false
    let r ← (h.stream (there (["log", "--wire", toString PROTOCOL, "--from", toString before] ++
      (if follow then ["-f"] else []) ++ [id])) (fun b => do h.write b; off.modify (· + b.size)) (farSay h m said) : IO _)
    match r with
    | some 0 => return
    | some 1 | some 2 => if ← said.get then throw 1 else die h s!"{m}: claim log {id} failed"
    | _ =>
      fails := if (← off.get) > before then 1 else fails + 1
      if fails ≥ TRIES then die h s!"{m}: the connection dropped {TRIES} times; the job runs on there: claim wait {id}@{m}"
      h.err s!"claim: {m}: the connection dropped; reattaching"
      h.sleep pollMs

/-- How a job ended, as `wait` tells it: where it stands, its claim's memory and its peak memory (KiB), its claim's cores and
its CPU use, each none when not written down. -/
structure End where
  state : Jobs.State
  mem : Option Int := none
  peak : Option Int := none
  cores : Option Int := none
  cpu : Option Wrap.Cpu := none

/-- A job's CPU use as `wait --json` carries it: `cpu_usec`, `wall_usec`, `nr_periods`, `nr_throttled`, `throttled_usec`,
each null without one. -/
def cpuFields (c : Option Wrap.Cpu) : List (String × Json) :=
  [("cpu_usec", .intOrNull (c.map (·.usec))), ("wall_usec", .intOrNull (c.map (·.wallUsec))),
   ("nr_periods", .intOrNull (c.map (·.periods))), ("nr_throttled", .intOrNull (c.map (·.throttled))),
   ("throttled_usec", .intOrNull (c.map (·.throttledUsec)))]

/-- What `claim wait --json` answered; a far side that does not carry the cores or the CPU use (an older claim) answers
none of them. -/
def waitAnswer (out : String) : Option End := do
  let j ← (Json.parse (strip out)).toOption
  let state : Jobs.State ← match (← j.get? "state").str? with
    | some "exited" => ((j.get? "rc").bind Json.int?).map .exited
    | some "drained" => some .drained
    | some "lost" => some .lost
    | _ => none
  let int (k : String) : Option Int := (j.get? k).bind Json.int?
  let cpu : Option Wrap.Cpu := do
    return { usec := ← int "cpu_usec", wallUsec := ← int "wall_usec", periods := (int "nr_periods").getD 0,
             throttled := (int "nr_throttled").getD 0, throttledUsec := (int "throttled_usec").getD 0 }
  return { state, mem := int "mem_kb", peak := int "peak_kb", cores := int "cores", cpu }

/-- The end of job `id` on `m`, asked through `there` until it answers, `TRIES` times at most. What the far side says on
stderr is said here only when it does not answer: its answer carries what its lines say. -/
def remoteWait (h : Host IO) (there : List String → List String) (m id : String) (pollMs : Nat) :
    ExceptT UInt32 IO End := do
  let mut fails := 0
  repeat
    let (r, said) ← (farRun h there m ["wait", "--wire", toString PROTOCOL, "--json", id] : IO _)
    if let some (_, out) := r then
      if let some e := waitAnswer out then return e
    for l in said do h.err l
    if let some (c, _) := r then
      if c != 255 then if said.isEmpty then die h s!"{m}: claim wait {id} failed" else throw 1
    fails := fails + 1
    if fails ≥ TRIES then die h s!"{m}: no answer to claim wait {id}"
    h.err s!"claim: {m}: the connection dropped; asking again"
    h.sleep pollMs
  return { state := .lost }

/-- A job's end as `wait` says it: its exit code, `DRAINED` for one the drain stopped, `NOT_RUN` for a lost one, with a
stderr line; and its peak memory and CPU use against its claim on stderr, where they are written down (`Wrap.usageText`). -/
def ended (h : Host IO) (id : String) (e : End) (json : Bool) : IO UInt32 := do
  let (state, rc, code, why) : String × Json × UInt32 × Option String := match e.state with
    | .exited n => ("exited", .int n, n.toNat.toUInt32, none)
    | .drained => ("drained", .int DRAINED.toNat, DRAINED, some "was stopped: its machine was drained")
    | _ => ("lost", .null, NOT_RUN, some "was lost: its supervisor ended without its exit code")
  if json then
    h.out (Json.doc ([("state", .str state), ("rc", rc), ("mem_kb", .intOrNull e.mem), ("peak_kb", .intOrNull e.peak),
      ("cores", .intOrNull e.cores)] ++ cpuFields e.cpu)).compress
  if let some w := why then h.err s!"claim: job {id} {w}"
  if let some u := Wrap.usageText e.peak e.mem e.cpu e.cores then h.err s!"claim: job {id}: {u}"
  return code

/-- `claim wait JOB[@M] [--poll D] [--json]`: waits for a detached job and exits with its code, as often as it is asked; a lost
job (its supervisor and process group ended without a code) is 255. Its peak memory and CPU use, where they are written
down, are said on stderr. `--poll`: how often it looks here (200ms), or how long it waits to ask another machine again after
a dropped connection (the settings' poll). -/
def waitCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let [x] := i.pos | bad h i.usage
  let poll ← orBad h (i.flags.opt "--poll" Args.durationMs)
  let f ← readFile h i.config
  let (id, mach) ← orBad h (f.ref x)
  let json := i.flags.has "--json"
  if let some m := mach then
    let poll := (poll.getD (Config.resolve f.parsed {} none).pollMs).toNat
    return ← (ended h x (← remoteWait h (← orDie h (f.there {} m)) m id poll) json : IO _)
  let finished (st : Jobs.State) : IO UInt32 := do
    let (mem, peak) ← Jobs.memory h.dir id
    let (cores, cpu) ← Jobs.cpu h.dir id
    ended h id { state := st, mem, peak, cores, cpu } json
  repeat
    match ← (Jobs.state h.procs h.dir id : IO _) with
    | .none => die h s!"no job {id}"
    | .running => h.sleep (poll.getD 200).toNat
    | .exited rc => return ← (finished (.exited rc) : IO _)
    | .drained => return ← (finished .drained : IO _)
    | .lost => return ← (finished .lost : IO _)
  return NOT_RUN

/-- `claim log JOB[@M] [-f] [--from N]`: a detached job's output (from byte N), `-f`: followed until the job ends. -/
def logCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let fl := i.flags
  let [x] := i.pos | bad h i.usage
  let start := (← orBad h (fl.opt "--from" Args.count0)).getD 0
  let f ← readFile h i.config
  let (id, mach) ← orBad h (f.ref x)
  if let some m := mach then
    relayLog h (← orDie h (f.there {} m)) m id (fl.has "-f") (Config.resolve f.parsed {} none).pollMs.toNat
    return 0
  if (← (Jobs.state h.procs h.dir id : IO _)) == .none then die h s!"no job {id}"
  Jobs.copyLog h.dir id start.toNat (fl.has "-f") (return (← Jobs.state h.procs h.dir id) != .running) (h.sleep 200) h.write
  return 0

end Claims
