import Claims.Text

/-! The records of detached jobs: `<state>/jobs/<id>/` holds `cmd` (the command), `log` (its output), `pid` (its
supervisor's `pid start`) and `rc` (its exit code, once it has ended). -/

namespace Claims.Jobs

/-- How long (s) a record of a job that has ended is kept: a week. -/
def KEEP : Int := 7 * 86400

def dir (state id : String) : String := s!"{state}/jobs/{id}"

/-- An integer file's number, none when it is missing or not one. -/
def readInt (p : String) : IO (Option Int) := do
  try return parseInt (← IO.FS.readFile p) catch _ => return none

/-- Writes `text` to `p` whole: a temporary file renamed over it. -/
def writeWhole (p text : String) : IO Unit := do
  IO.FS.writeFile (p ++ ".tmp") text
  IO.FS.rename (p ++ ".tmp") p

/-- Where a job stands. `lost`: its supervisor runs no more and left no exit code. -/
inductive State
  | none
  | running
  | exited (rc : Int)
  | lost
  deriving BEq, Repr

/-- Where job `id` stands, `procs` reading the process table (as `Host.procs`). A record whose supervisor is not yet
written down is running. -/
def state (procs : List Nat → IO (Option (List (Nat × String)))) (st id : String) : IO State := do
  let d := dir st id
  unless ← System.FilePath.pathExists d do return .none
  if let some rc ← readInt (d ++ "/rc") then return .exited rc
  let sup ← try some <$> IO.FS.readFile (d ++ "/pid") catch _ => pure none
  let some sup := sup | return .running
  let alive ← match words sup with
    | [p, s] => match p.toNat? with
      | some n => do
        match ← procs [n] with
        | some ps => pure (ps.contains (n, s))
        | none => pure true
      | none => pure false
    | _ => pure false
  if alive then return .running
  if let some rc ← readInt (d ++ "/rc") then return .exited rc
  return .lost

/-- Removes the records of jobs that ended more than `KEEP` seconds before `now`: by their exit code's time, or for a lost
job its log's. -/
def prune (procs : List Nat → IO (Option (List (Nat × String)))) (st : String) (now : Int) : IO Unit := do
  let root : System.FilePath := st ++ "/jobs"
  unless ← root.pathExists do return
  let old (p : String) : IO Bool := do
    try return (← System.FilePath.metadata p).modified.sec < now - KEEP catch _ => return false
  for e in ← root.readDir do
    let d := e.path.toString
    let gone ← match ← state procs st e.fileName with
      | .exited _ => old (d ++ "/rc")
      | .lost => old (d ++ "/log")
      | _ => pure false
    if gone then try IO.FS.removeDirAll d catch _ => pure ()

/-- Writes job `id`'s log from byte `start` with `emit`; with `follow`, goes on as it grows until the job has ended
(`ended`), `pause` between looks. -/
def copyLog (st id : String) (start : Nat) (follow : Bool) (ended : IO Bool) (pause : IO Unit)
    (emit : ByteArray → IO Unit) : IO Unit := do
  let h ← IO.FS.Handle.mk (dir st id ++ "/log") .read
  let mut skip := start
  while skip > 0 do
    let b ← h.read (min skip 65536).toUSize
    if b.isEmpty then break
    skip := skip - b.size
  repeat
    let b ← h.read 65536
    if !b.isEmpty then
      emit b
      continue
    if !follow then break
    if ← ended then
      repeat
        let b ← h.read 65536
        if b.isEmpty then break
        emit b
      break
    pause

end Claims.Jobs
