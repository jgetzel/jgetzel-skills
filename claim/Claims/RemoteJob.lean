import Claims.Cmd
import Claims.Jobs
import Claims.Json

/-! `claim wait` and `claim log`: a detached job's end and output, here or, through its transport, on another machine. -/

namespace Claims

/-- How often a remote run tries to reattach to its job before it gives up. -/
def TRIES : Nat := 5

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

/-- A job's end as `wait` says it: its exit code, `DRAINED` for one the drain stopped, `NOT_RUN` for a lost one, with a
stderr line. -/
def ended (h : Host IO) (id : String) (st : Jobs.State) (json : Bool) : IO UInt32 := do
  let (state, rc, code, why) : String × Json × UInt32 × Option String := match st with
    | .exited n => ("exited", .int n, n.toNat.toUInt32, none)
    | .drained => ("drained", .int DRAINED.toNat, DRAINED, some "was stopped: its machine was drained")
    | _ => ("lost", .null, NOT_RUN, some "was lost: its supervisor ended without its exit code")
  if json then h.out (Json.doc [("state", .str state), ("rc", rc)]).compress
  if let some w := why then h.err s!"claim: job {id} {w}"
  return code

/-- `claim wait JOB[@M] [--poll D] [--json]`: waits for a detached job and exits with its code, as often as it is asked; a lost
job (its supervisor and process group ended without a code) is 255. `--poll`: how often it looks here (200ms), or how long
it waits to ask another machine again after a dropped connection (the settings' poll). -/
def waitCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let [x] := i.pos | bad h i.usage
  let poll ← orBad h (i.flags.opt "--poll" Args.durationMs)
  let f ← readFile h i.config
  let (id, mach) ← orBad h (f.ref x)
  let json := i.flags.has "--json"
  if let some m := mach then
    let poll := (poll.getD (Config.resolve f.parsed {} none).pollMs).toNat
    return ← (ended h x (← remoteWait h (← orDie h (f.there {} m)) m id poll) json : IO _)
  repeat
    match ← (Jobs.state h.procs h.dir id : IO _) with
    | .none => die h s!"no job {id} here"
    | .running => h.sleep (poll.getD 200).toNat
    | .exited rc => return ← (ended h id (.exited rc) json : IO _)
    | .drained => return ← (ended h id .drained json : IO _)
    | .lost => return ← (ended h id .lost json : IO _)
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
  if (← (Jobs.state h.procs h.dir id : IO _)) == .none then die h s!"no job {id} here"
  Jobs.copyLog h.dir id start.toNat (fl.has "-f") (return (← Jobs.state h.procs h.dir id) != .running) (h.sleep 200) h.write
  return 0

end Claims
