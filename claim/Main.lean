import Std.Time
import Claims.Args
import Claims.Cli
import Claims.Acquire

/-! `claim`: sized claims on a machine's cores and memory (`claim -h`). -/

open Claims

/-- The world: processes (stdin closed, stderr passed on), sleep, the standard streams, the clock. -/
def host : Host IO where
  run argv := do
    let some cmd := argv.head? | return none
    try
      let child ← IO.Process.spawn { cmd, args := argv.tail.toArray, stdin := .null, stdout := .piped, stderr := .inherit }
      let out ← child.stdout.readToEnd
      return some ((← child.wait).toNat, out)
    catch _ => return none
  sleep ms := IO.sleep ms.toUInt32
  err s := IO.eprintln s
  out s := IO.println s
  now := return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val

/-- Dies with `claim: e`, exit 1. -/
def die (e : String) : ExceptT UInt32 IO α := do IO.eprintln s!"claim: {e}"; throw 1

def orDie (r : Except String α) : ExceptT UInt32 IO α := match r with | .ok v => pure v | .error e => die e

/-- `claim run [--cores N|all] [--mem G] [--est S] [--who NAME] -- cmd…`. -/
def runCmd' (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (opts, cmd) := (args.takeWhile (· != "--"), (args.dropWhile (· != "--")).drop 1)
  if cmd.isEmpty then die "usage: claim run [--cores N|all] [--mem G] [--est S] [--who NAME] -- <cmd…>"
  let (pos, fl) ← orDie (Args.parse ["--cores", "--mem", "--est", "--who"] opts ([], []))
  if let p :: _ := pos then die s!"unexpected {p} before --"
  let cores ← match fl.get "--cores" with
    | some c => do pure ((← orDie (Args.cores "--cores" c)).elim "all" toString)
    | none => pure "2"
  if cores == "all" && fl.has "--mem" then die "--mem: not with --cores all (the available memory is claimed)"
  let est ← match fl.get "--est" with
    | some s => do pure (some (← orDie (Args.seconds "--est" s)))
    | none => pure none
  let mem_kb ← match fl.get "--mem" with
    | some g => orDie (Args.kibPositive "--mem" g)
    | none => pure (if cores == "all" then 0 else 2097152)
  let user := (← IO.getEnv "USER").getD "human"
  let who := fl.get "--who" |>.getD user
  let pid := (← IO.Process.getPID).toNat
  let poll := ((← IO.getEnv "SWARM_COMPUTE_POLL_MS").bind (·.toNat?)).getD 5000
  let id := s!"{String.map (fun c => if c.isAlphanum || c == '.' || c == '_' || c == '-' then c else '_') who}-{pid}-{← host.now}"
  let line := " ".intercalate cmd
  let ask : Ask := {
    prog := "claim", capCmd := "claim", cands := [none], usable := [none], stateOf := fun _ => "connected",
    id := id, cores := cores, mem_kb := mem_kb, est := est, who := who, cmd := line, pid := pid, pollMs := poll,
    coresFixed := fl.has "--cores", memFixed := fl.has "--mem" || cores == "all",
    steadyS := ((← IO.getEnv "SWARM_COMPUTE_STEADY_S").bind (·.toInt?)).getD STEADY }
  let some (_, got, gotMem) ← (acquire host ask : IO _) | return 255
  let cs := toString got
  let env := (jobEnv cs gotMem (← IO.getEnv "NIX_CONFIG")).map fun (k, v) => (k, some v)
  let rc ← try
      let child ← IO.Process.spawn { cmd := "sh", args := (#["-c", LOWPRIO_ARGV, "sh"] ++ cmd.toArray), env := env.toArray }
      pure (← child.wait)
    catch e => IO.eprintln s!"claim: {e}"; pure 127
  (release host none id : IO Unit)
  return rc

def runCmd (args : List String) : IO UInt32 := do
  match ← (runCmd' args).run with | .ok c => pure c | .error c => pure c

/-- `claim op <machine|here> <op> args…`: the script's op, its output as is. -/
def opCmd (mach : String) (args : List String) : IO UInt32 := do
  match ← callRaw host (if mach == "here" then none else some mach) args with
  | none => return 1
  | some (c, o) => IO.print o; return (if c == 0 then 0 else if c == 2 then 2 else 1)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["-h"] | ["--help"] | ["help"] => IO.println help; return 0
  | "op" :: mach :: op :: rest => opCmd mach (op :: rest)
  | "run" :: rest => runCmd rest
  | "queue" :: rest =>
    let (opts, cmd) := (rest.takeWhile (· != "--"), (rest.dropWhile (· != "--")).drop 1)
    match Args.parse ["--id", "--who", "--est", "--ttl", "--pid", "--owner"] opts ([], []) with
    | .error e => IO.eprintln s!"claim: {e}"; return 1
    | .ok (pos, fl) =>
      let g := fl.get
      match ← compute host "claim" ("queue" :: pos) false none none
          { id := g "--id", who := g "--who", est := g "--est", ttl := g "--ttl", pid := g "--pid", owner := g "--owner" } cmd with
      | .ok () => return 0
      | .error e => IO.eprintln s!"claim: {e}"; return 1
  | _ =>
    match Args.parse ["--cores", "--mem"] args ([], []) with
    | .error e => IO.eprintln s!"claim: {e}"; return 1
    | .ok (pos, fl) =>
      match ← compute host "claim" pos (fl.has "--json") (fl.get "--cores") (fl.get "--mem") with
      | .ok () => return 0
      | .error e => IO.eprintln s!"claim: {e}"; return 1
