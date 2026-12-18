import Claims.Args
import Claims.Remote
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
  Json.mkObj [("v", .int 1), ("machine", .str machine), ("state", .str "drained"), ("deadline", .int r.deadline),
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

/-- The drain on this machine: off with `deadline` at once, then polling every `pollMs` until no claim is left; at the
deadline the claims left are stopped (their jobs' records marked drained, their holders' groups sent TERM), and `grace` seconds
later the groups still running are sent KILL. Progress goes to stderr as `name`'s. -/
def run (h : Host IO) (name : String) (deadline grace : Int) (pollMs : Nat) : ExceptT String IO Result := do
  let say (s : String) : IO Unit := h.err s!"claim: drain {name}: {s}"
  let left : ExceptT String IO Nat := do
    let r ← (callReply h Via.hereOnly none ["drain", toString deadline] : IO _)
    if r.code != 0 then throw (if r.err.isEmpty then "drain failed" else r.err)
    match (strip r.out).toNat? with
    | some n => return n
    | none => throw s!"unreadable answer {r.out.quote}"
  let stop : ExceptT String IO (List Nat × List String) := do
    let r ← (callReply h Via.hereOnly none ["stop"] : IO _)
    if r.code != 0 then throw (if r.err.isEmpty then "stop failed" else r.err)
    match r.out.splitOn "\n" with
    | pids :: ids :: _ => return ((words pids).filterMap String.toNat?, words ids)
    | _ => throw s!"unreadable answer {r.out.quote}"
  let mut n ← left
  say s!"off, deadline in {span (deadline - (← h.now))}, {n} claims to wait for"
  let mut told := n
  let mut saidAt ← h.now
  while n > 0 && (← h.now) < deadline do
    h.sleep pollMs
    n ← left
    let now ← h.now
    if n != told || now - saidAt ≥ 60 then
      say s!"{n} claims left, deadline in {span (deadline - now)}"
      told := n
      saidAt := now
  if n == 0 then return { deadline }
  let (pids, ids) ← stop
  let stopped := ids.length
  Jobs.markDrained h.dir ids
  let termed ← signalHolders h "TERM" pids
  say s!"deadline: stopped {ids.length} claims, TERM to {termed} process groups, KILL in {grace}s"
  let graceEnd := (← h.now) + grace
  n ← left
  while n > 0 && (← h.now) < graceEnd do
    h.sleep pollMs
    n ← left
  let mut killed := 0
  if n > 0 then
    let (pids, ids) ← stop
    Jobs.markDrained h.dir ids
    killed ← signalHolders h "KILL" pids
    say s!"grace over: KILL to {killed} process groups"
    let end_ := (← h.now) + 5
    while n > 0 && (← h.now) < end_ do
      h.sleep (min pollMs 200)
      n ← left
  return { deadline, stopped := stopped, killed }

end Claims.Drain
