import Claims.Cmd
import Claims.Jobs
import Claims.Json

/-! `claim drain`: turns a machine off with a deadline, waits for its claims to end, and at the deadline stops what is left:
TERM to the process groups of the claims' holders, KILL after the grace period. -/

namespace Claims.Drain

/-- When a drain stops the claims left, as the command line says it. -/
inductive When
  /-- this many seconds from now -/
  | after (secs : Int)
  /-- the next time the clock shows this many seconds into the day -/
  | clock (secOfDay : Nat)
  deriving BEq, Repr

/-- `10m`, `90s`, `1h` (a duration) or `HH:MM`. -/
def parseWhen (x : String) : Except String When :=
  match (strip x).splitOn ":" with
  | [hh, mm] =>
    match hh.toNat?, mm.toNat? with
    | some h, some m =>
      if (hh.length == 1 || hh.length == 2) && mm.length == 2 && h < 24 && m < 60 then .ok (.clock (h * 3600 + m * 60))
      else .error s!"--deadline: not a time HH:MM: {x}"
    | _, _ => .error s!"--deadline: not a time HH:MM: {x}"
  | _ => (Args.durationMs "--deadline" x (zero := true)).map fun ms => .after ((ms + 999) / 1000)

/-- A duration in whole seconds, rounded up. -/
def parseSeconds (what x : String) : Except String Int :=
  (Args.durationMs what x (zero := true)).map fun ms => (ms + 999) / 1000

/-- The seconds into the day of `HH:MM:SS`. -/
def parseTimeOfDay (s : String) : Option Nat :=
  match (strip s).splitOn ":" with
  | [h, m, x] => do
    let h ← h.toNat?
    let m ← m.toNat?
    let x ← x.toNat?
    if h < 24 && m < 60 && x < 61 then some (h * 3600 + m * 60 + x) else none
  | _ => none

/-- The seconds from `now` (into the day) to the next `target`, which is a day away when it is now. -/
def secondsUntil (now target : Nat) : Nat :=
  let d := (target + 86400 - now % 86400) % 86400
  if d == 0 then 86400 else d

/-- What a finished drain did. -/
structure Result where
  deadline : Int
  /-- the claims stopped at the deadline -/
  stopped : Nat := 0
  /-- the process groups sent KILL -/
  killed : Nat := 0
  deriving BEq, Repr

def Result.json (r : Result) (machine : String) : Json :=
  Json.doc [("machine", .str machine), ("state", .str "drained"), ("deadline", .int r.deadline),
    ("stopped", .nat r.stopped), ("killed", .nat r.killed)]

def Result.text (r : Result) (machine : String) : String :=
  let did := (if r.stopped > 0 then [s!"stopped {r.stopped} claims"] else []) ++
    (if r.killed > 0 then [s!"killed {r.killed} process groups"] else [])
  s!"{machine}: drained" ++ (if did.isEmpty then "" else " (" ++ ", ".intercalate did ++ ")")

def Result.ofJson (j : Json) : Option Result := do
  return { deadline := ← (← j.get? "deadline").int?, stopped := ← (← j.get? "stopped").nat?, killed := ← (← j.get? "killed").nat? }

/-- Sends `sig` to the process groups of `pids`, but not to this process's own; how many groups. -/
def signalHolders (h : Host IO) (sig : String) (pids : List Nat) : IO Nat := do
  let me := (← IO.Process.getPID).toNat
  let own := ((← h.pgids [me]).bind (·.lookup me)).getD 0
  let groups := (((← h.pgids pids).getD []).map (·.2)).eraseDups.filter fun g => g > 1 && g != own
  for g in groups do discard <| h.signalGroup sig g
  return groups.length

/-- The drain on this machine: off with `deadline` at once, written once; then polling every `pollMs` until no claim is left
(`claim on` meanwhile ends the drain, which is an error here; another drain's deadline replaces this one). At the deadline the
claims left are stopped (their jobs' records marked drained, their holders' groups sent TERM), and `grace` seconds later
the groups still running are sent KILL. An error when claims remain after that. Progress goes to stderr as `name`'s. -/
def run (h : Host IO) (name : String) (deadline grace : Int) (pollMs : Nat) : ExceptT String IO Result := do
  let say (s : String) : IO Unit := h.err s!"claim: drain {name}: {s}"
  let ask (args : List String) : ExceptT String IO String := do
    let r ← (callReply h Via.hereOnly none args : IO _)
    if r.code != 0 then throw (if r.err.isEmpty then s!"{args.headD ""} failed" else r.err)
    return r.out
  let count (out : String) : ExceptT String IO Nat :=
    match (strip out).toNat? with
    | some n => pure n
    | none => throw s!"unreadable answer {out.quote}"
  let poll : ExceptT String IO (Nat × Option Int) := do
    let out ← ask ["draining"]
    match words out with
    | [n, d] => return (← count n, if d == "-" then none else parseInt d)
    | _ => throw s!"unreadable answer {out.quote}"
  let stop : ExceptT String IO (List Nat × List String) := do
    let out ← ask ["stop"]
    match out.splitOn "\n" with
    | pids :: ids :: _ => return ((words pids).filterMap String.toNat?, words ids)
    | _ => throw s!"unreadable answer {out.quote}"
  let mut deadline := deadline
  let mut n ← count (← ask ["drain", toString deadline])
  say s!"off, deadline in {span (deadline - (← h.now))}, {n} claims to wait for"
  let mut told := n
  let mut saidAt ← h.now
  while n > 0 && (← h.now) < deadline do
    h.sleep pollMs
    let (k, d) ← poll
    n := k
    match d with
    | none => throw "claim on ended the drain"
    | some d =>
      if d != deadline then say s!"another drain moved the deadline to in {span (d - (← h.now))}"
      deadline := d
    let now ← h.now
    if n != told || now - saidAt ≥ 60 then
      say s!"{n} claims left, deadline in {span (deadline - now)}"
      told := n
      saidAt := now
  if n == 0 then return { deadline }
  let signal (sig : String) (pids : List Nat) : ExceptT String IO Nat := do
    let groups ← signalHolders h sig pids
    if groups == 0 && !pids.isEmpty then
      say s!"no process group to send {sig} to: the holders {pids} are this drain's own group, or the process table is unreadable"
    return groups
  let (pids, ids) ← stop
  let stopped := ids.length
  Jobs.markDrained h.dir ids
  let termed ← signal "TERM" pids
  say s!"deadline: stopped {ids.length} claims, TERM to {termed} process groups, KILL in {grace}s"
  let graceEnd := (← h.now) + grace
  n := (← poll).1
  while n > 0 && (← h.now) < graceEnd do
    h.sleep pollMs
    n := (← poll).1
  let mut killed := 0
  if n > 0 then
    let (pids, ids) ← stop
    Jobs.markDrained h.dir ids
    killed ← signal "KILL" pids
    say s!"grace over: KILL to {killed} process groups"
    let end_ := (← h.now) + 5
    while n > 0 && (← h.now) < end_ do
      h.sleep (min pollMs 200)
      n := (← poll).1
    if n > 0 then throw s!"{n} claims are still held after KILL"
  return { deadline, stopped := stopped, killed }

end Claims.Drain

namespace Claims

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

end Claims
