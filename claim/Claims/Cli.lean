import Claims.Machines
import Claims.Args
import Claims.Store
import Claims.View
import Claims.Acquire
import Claims.Job

/-! `claim`'s commands: the show, `cap`, `reserve`, `off` and `on` over the machines' ledgers (`prog` names the command in
usage lines), `run`, and `op`, the ledger ops `claim` runs on other machines. -/

namespace Claims
open Lean (Json)

/-- `claim`'s help. -/
def help : String := "claim: sized claims on a machine's cores and memory (ledger: $XDG_STATE_HOME/claim, else
~/.local/state/claim)

  claim [--json] [here|<machine>]                  the claims, waiting claims, cap, reservation and load of every machine, or of one
  claim cap <machine|here> [--cores N|all] [--mem G|all]   the most that claims may take (all: no cap)
  claim reserve <machine|here> <cores> [--mem G]   the part of the machine kept for you, now: claims wait for the rest;
                                                   states the whole reservation, so `reserve here 0` lifts it
  claim off|on <machine|here>                      refuses every claim / allows them again
  claim run [--cores N|all] [--mem G] [--est S] [--who NAME] -- <cmd…>
                                                   claims here (default 2 cores, 2G), waits, runs the command at the lowest
                                                   priority, drops the claim; exits with the command's code, 255 when nothing
                                                   can fit. A default over the cap is lowered to it; memory that unclaimed
                                                   use keeps short for 2 minutes lowers a default and refuses a --mem. --est S (seconds the job takes) lets it start before older waiters
                                                   that cannot start sooner. --cores all: the whole machine, alone (no --mem)
  claim op <machine|here> <try|drop|hold|ls|cap|reserve|off|on> <args…>
                                                   a ledger op, its output as is (exit 1: failed or no answer, 2: bad args,
                                                   3: no such claim)

A machine is `here` or one of `hc machine ls`; ops on another run `claim op here …` there through `hc exec`."

/-- What config and flags will set: how often a waiting run asks again, and how long it waits out memory that unclaimed
use keeps short. -/
structure Settings where
  pollMs : Nat := 5000
  steadyS : Int := STEADY

/-- `<prog> …`: the show (`words` empty, or one machine), `cap <machine>` with `cores` and `mem` as given, `reserve <machine>
<cores>` with `mem`, or `off|on <machine>`. An error is the message to die with. -/
def compute {m : Type → Type} [Monad m] (h : Host m) (prog : String) (words : List String) (json : Bool)
    (cores mem : Option String) : m (Except String Unit) := do
  -- `here` alone needs no `hc`
  let ms ← if words.contains "here" then pure [] else hcMachines h
  let usage : String := s!"{prog} [--json] [here|<machine>] | cap <machine|here> [--cores N|all] [--mem G|all] | reserve <machine|here> <cores> [--mem G] | off|on <machine|here>"
  let target (n : String) : Except String (Option String) :=
    if n == "here" then .ok none
    else if (ms.lookup n).isNone then .error s!"no machine {n} in `hc machine ls`" else .ok (some n)
  let gib (what x : String) : Except String String := (Args.kib what x).map toString
  match words with
  | [] | [_] =>
    let now ← h.now
    let all : List (String × Option String) := ("here", none) :: ms.map fun (n, _) => (n, some n)
    let shown := match words with
      | [n] => all.filter fun (x : String × Option String) => x.1 == n
      | _ => all
    if shown.isEmpty then return .error (match words with
      | n :: _ => if ["cap", "reserve", "off", "on"].contains n then usage else s!"no machine {n} in `hc machine ls`"
      | [] => usage)
    let mut out := []
    let mut js := []
    for (n, c) in shown do
      let st := match c with | none => "connected" | some _ => ((ms.lookup n).bind (machineStr · "state")).getD "?"
      let l ← if st == "connected" then pure ((← call h c ["ls"]).bind parseLs) else pure none
      match l with
      | some l => out := out ++ render n l now; js := js ++ [(n, l.json now)]
      | none =>
        let s := if st == "connected" then "unreachable" else st
        out := out ++ [s!"{n}: {s}"]; js := js ++ [(n, Json.mkObj [("state", .str s)])]
    if json then h.out (Json.mkObj js).compress else for l in out do h.out l
    return .ok ()
  | ["cap", n] =>
    let c ← match target n with | .ok c => pure c | .error e => return .error e
    let cs ← match cores with
      | none => pure "="
      | some "all" => pure "-"
      | some x => match Args.count "--cores" x with | .ok _ => pure x | .error e => return .error e
    let mm ← match mem with
      | none => pure "="
      | some "all" => pure "-"
      | some x => match gib "--mem" x with | .ok v => pure v | .error e => return .error e
    if (← call h c ["cap", cs, mm]).isNone then return .error s!"{n}: no answer"
    return .ok ()
  | ["reserve", n, c] =>
    let t ← match target n with | .ok t => pure t | .error e => return .error e
    let cs ← match Args.count0 "reserve" c with | .ok x => pure (toString x) | .error e => return .error e
    let mm ← match mem with
      | none => pure "0"
      | some x => match gib "--mem" x with | .ok v => pure v | .error e => return .error e
    if (← call h t ["reserve", cs, mm]).isNone then return .error s!"{n}: no answer"
    return .ok ()
  | [w, n] =>
    if w != "off" && w != "on" then return .error usage
    let c ← match target n with | .ok c => pure c | .error e => return .error e
    if (← call h c [w]).isNone then return .error s!"{n}: no answer"
    return .ok ()
  | _ => return .error usage

/-- Dies with `claim: e`, exit 1. -/
def die (h : Host IO) (e : String) : ExceptT UInt32 IO α := do h.err s!"claim: {e}"; throw 1

def orDie (h : Host IO) (r : Except String α) : ExceptT UInt32 IO α := match r with | .ok v => pure v | .error e => die h e

/-- `claim run [--cores N|all] [--mem G] [--est S] [--who NAME] -- cmd…`. -/
def runCmd' (h : Host IO) (cfg : Settings) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (opts, cmd) := (args.takeWhile (· != "--"), (args.dropWhile (· != "--")).drop 1)
  if cmd.isEmpty then die h "usage: claim run [--cores N|all] [--mem G] [--est S] [--who NAME] -- <cmd…>"
  let (pos, fl) ← orDie h (Args.parse ["--cores", "--mem", "--est", "--who"] opts ([], []))
  if let p :: _ := pos then die h s!"unexpected {p} before --"
  let cores ← match fl.get "--cores" with
    | some c => do pure ((← orDie h (Args.cores "--cores" c)).elim "all" toString)
    | none => pure "2"
  if cores == "all" && fl.has "--mem" then die h "--mem: not with --cores all (the available memory is claimed)"
  let est ← match fl.get "--est" with
    | some s => do pure (some (← orDie h (Args.seconds "--est" s)))
    | none => pure none
  let mem_kb ← match fl.get "--mem" with
    | some g => orDie h (Args.kibPositive "--mem" g)
    | none => pure (if cores == "all" then 0 else 2097152)
  let user := (← IO.getEnv "USER").getD "human"
  let who := fl.get "--who" |>.getD user
  let pid := (← IO.Process.getPID).toNat
  let id := s!"{String.map (fun c => if c.isAlphanum || c == '.' || c == '_' || c == '-' then c else '_') who}-{pid}-{← h.now}"
  let line := " ".intercalate cmd
  let ask : Ask := {
    prog := "claim", capCmd := "claim", cands := [none], usable := [none], stateOf := fun _ => "connected",
    id := id, cores := cores, mem_kb := mem_kb, est := est, who := who, cmd := line, pid := pid, pollMs := cfg.pollMs,
    coresFixed := fl.has "--cores", memFixed := fl.has "--mem" || cores == "all", steadyS := cfg.steadyS }
  let some (_, got, gotMem) ← (acquire h ask : IO _) | return 255
  let cs := toString got
  let env := (jobEnv cs gotMem (← IO.getEnv "NIX_CONFIG")).map fun (k, v) => (k, some v)
  let rc ← h.spawn (["sh", "-c", LOWPRIO_ARGV, "sh"] ++ cmd) env
  (release h none id : IO Unit)
  return rc

def runCmd (h : Host IO) (cfg : Settings) (args : List String) : IO UInt32 := do
  match ← (runCmd' h cfg args).run with | .ok c => pure c | .error c => pure c

/-- `claim op <machine|here> <op> args…`: the ledger op, its output as is. -/
def opCmd (h : Host IO) (mach : String) (args : List String) : IO UInt32 := do
  let r ← callReply h (if mach == "here" then none else some mach) args
  unless r.out.isEmpty do h.out (if r.out.endsWith "\n" then String.ofList r.out.toList.dropLast else r.out)
  unless r.err.isEmpty do h.err s!"claim: {r.err}"
  return r.code

/-- `claim` on a world `h`. -/
def cli (h : Host IO) (cfg : Settings) (args : List String) : IO UInt32 := do
  match args with
  | ["-h"] | ["--help"] | ["help"] => h.out help; return 0
  | "op" :: mach :: op :: rest => opCmd h mach (op :: rest)
  | "run" :: rest => runCmd h cfg rest
  | _ =>
    match Args.parse ["--cores", "--mem"] args ([], []) with
    | .error e => h.err s!"claim: {e}"; return 1
    | .ok (pos, fl) =>
      match ← compute h "claim" pos (fl.has "--json") (fl.get "--cores") (fl.get "--mem") with
      | .ok () => return 0
      | .error e => h.err s!"claim: {e}"; return 1

end Claims
