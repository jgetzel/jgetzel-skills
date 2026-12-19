import Std.Time
import Std.Async.Signal
import Claims.Host
import Claims.Jobs

/-! The real world: this machine's readings (Linux's /proc, or macOS's `sysctl`, `ps` and `vm_stat`), its process table,
the ledger file under its `flock`, processes, the clock. -/

namespace Claims.System

/-- Linux: /proc/stat twice, half a second apart, and /proc/meminfo. -/
def sampleLinux : IO (Except String Sample) := do
  try
    let a ← IO.FS.readFile "/proc/stat"
    IO.sleep 500
    let b ← IO.FS.readFile "/proc/stat"
    return Sample.linux a b (← IO.FS.readFile "/proc/meminfo")
  catch e => return .error (toString e)

/-- A command's stdout in the C locale; an error when it does not start or exits other than 0. -/
def output (cmd : String) (args : Array String) : IO String := do
  let r ← IO.Process.output { cmd, args, stdin := .null, env := #[("LC_ALL", some "C")] }
  if r.exitCode != 0 then throw (IO.userError s!"{cmd} exited with {r.exitCode}")
  return r.stdout

/-- macOS: `sysctl` for the cores and memory, `ps` for the busy cores, `vm_stat` for the available memory. -/
def sampleDarwin : IO (Except String Sample) := do
  try
    return Sample.darwin (← output "sysctl" #["-n", "hw.ncpu"]) (← output "sysctl" #["-n", "hw.memsize"])
      (← output "ps" #["-A", "-o", "%cpu"]) (← output "vm_stat" #[])
  catch e => return .error (toString e)

/-- Linux: the column `f` of each pid's /proc/<pid>/stat; a pid with none has ended. -/
def statTable (f : Sample.Field) (pids : List Nat) : IO (Option (List (Nat × String))) := do
  let mut live := []
  for p in pids do
    try
      if let some s := f.ofStat (← IO.FS.readFile s!"/proc/{p}/stat") then live := live ++ [(p, s)]
    catch e =>
      match e with
      | .noFileOrDirectory .. | .noSuchThing .. => pure ()
      | _ => return none
  return some live

/-- macOS (and any `ps` with `lstart`): the column `f` of every process from one `ps`, in the C locale so a start time
reads the same from any caller. Every process rather than `-p`: BSD `ps` rejects a whole list for one pid past its
`pid_max`. Each keyword gets its own `-o`, since BSD `ps` takes the rest of the argument as the header. -/
def psColumn (f : Sample.Field) : IO (Option (List (Nat × String))) := do
  try
    let r ← IO.Process.output { cmd := "ps", args := #["-A", "-o", "pid=", "-o", f.ps ++ "="], stdin := .null,
                                env := #[("LC_ALL", some "C")] }
    if r.exitCode != 0 then return none
    return some (Sample.psStarts r.stdout)
  catch _ => return none

/-- macOS: `psColumn` kept to the pids asked for. -/
def psTable (f : Sample.Field) (pids : List Nat) : IO (Option (List (Nat × String))) := do
  if pids.isEmpty then return some []
  return (← psColumn f).map (·.filter fun (p, _) => pids.contains p)

/-- Whether an argv starts and exits 0, its streams closed. -/
def succeeds (argv : List String) : IO Bool := do
  let some cmd := argv.head? | return false
  try
    let c ← IO.Process.spawn { cmd, args := argv.tail.toArray, stdin := .null, stdout := .null, stderr := .null }
    return (← c.wait) == 0
  catch _ => return false

/-- Linux: whether this user's systemd manager has the cpu controller, `cpu` among the controllers of its cgroup
(`user@UID.service`, which is where it is whatever cgroup this process runs in). -/
def cpuControllerLinux : IO Bool := do
  try
    let some uid := (splitlines (← IO.FS.readFile "/proc/self/status")).findSome? fun l =>
        match words l with | "Uid:" :: u :: _ => some u | _ => none
      | return false
    let cs ← IO.FS.readFile s!"/sys/fs/cgroup/user.slice/user-{uid}.slice/user@{uid}.service/cgroup.controllers"
    return (words cs).contains "cpu"
  catch _ => return false

/-- Linux's offer to a job: a systemd user scope where `systemd-run --user --scope` works (a user manager is reachable),
with `--expand-environment=no` where it takes it; the user manager's cpu controller, and where it has one, whether
systemd-run takes `CPUWeight=idle`; `ionice` where `ionice -c3` works. -/
def capsLinux : IO Wrap.Caps := do
  let probe (props : List String) :=
    IO.asTask (succeeds (["systemd-run", "--user", "--scope", "--quiet"] ++ props ++ ["true"])) .dedicated
  let cpu ← cpuControllerLinux
  let noExpand ← probe ["--expand-environment=no"]
  let idle ← if cpu then probe ["-p", "CPUWeight=idle"] else pure (Task.pure (.ok false))
  let ionice ← succeeds ["ionice", "-c3", "true"]
  let took (t : Task (Except IO.Error Bool)) : IO Bool := do return match ← IO.wait t with | .ok b => b | .error _ => false
  let noExpand ← took noExpand
  let scope ← if noExpand then pure true else succeeds ["systemd-run", "--user", "--scope", "--quiet", "true"]
  return { systemdRun := scope, ionice, noExpand, cpu, idle := ← took idle }

/-- Linux: the cgroup v2 directory of the systemd scope `unit` this process runs in; none when this process is in another
cgroup. -/
def scopeDirLinux (unit : String) : IO (Option String) := do
  try
    let some path := (splitlines (← IO.FS.readFile "/proc/self/cgroup")).findSome? fun l =>
        if l.startsWith "0::" then some (l.drop 3).toString else none
      | return none
    return if path.endsWith ("/" ++ unit) then some s!"/sys/fs/cgroup{path}" else none
  catch _ => return none

/-- Linux: the peak memory (KiB) of the systemd scope `unit` this process runs in, cgroup v2's `memory.peak`; none when
this process is in another cgroup, or without a reading (cgroup v1, a kernel before 5.19). -/
def peakLinux (unit : String) : IO (Option Int) := do
  let some d ← scopeDirLinux unit | return none
  try return (parseInt (← IO.FS.readFile s!"{d}/memory.peak")).map fun b => (b + 1023) / 1024
  catch _ => return none

/-- Linux: the `cpu.stat` of the systemd scope `unit` this process runs in; none when this process is in another cgroup. -/
def cpuLinux (unit : String) : IO (Option String) := do
  let some d ← scopeDirLinux unit | return none
  try return some (← IO.FS.readFile s!"{d}/cpu.stat")
  catch _ => return none

/-- What claim reads one way on Linux and another on macOS: the machine's reading; a column of the process table for these
pids, the running ones of them (none when the table could not be read); a process's parent, by a lookup made once and asked
per process; what the machine offers a job; and the peak memory and the CPU use of the systemd scope this process runs in. -/
structure Platform where
  sample : IO (Except String Sample)
  table : Sample.Field → List Nat → IO (Option (List (Nat × String)))
  parents : IO (Nat → IO (Option Nat))
  caps : IO Wrap.Caps
  peak : String → IO (Option Int)
  cpu : String → IO (Option String)

/-- Linux: /proc, a parent read from its stat when it is asked for. -/
def linux : Platform where
  sample := sampleLinux
  table := statTable
  parents := pure fun p => do return ((← statTable .ppid [p]).bind (·.lookup p)).bind String.toNat?
  caps := capsLinux
  peak := peakLinux
  cpu := cpuLinux

/-- macOS: `sysctl`, `ps` and `vm_stat`, every parent from one `ps`; no systemd scope, no `ionice`, no cgroup. -/
def darwin : Platform where
  sample := sampleDarwin
  table := psTable
  parents := do
    let t := (← psColumn .ppid).getD []
    return fun p => pure ((t.lookup p).bind String.toNat?)
  caps := pure { systemdRun := false, ionice := false }
  peak _ := pure none
  cpu _ := pure none

/-- This machine's platform. -/
def platform : Platform := if System.Platform.isOSX then darwin else linux

/-- Of these pids, the running ones with their start times, as Linux reads them. -/
def procsLinux (pids : List Nat) : IO (Option (List (Nat × String))) := linux.table .start pids

/-- Of these pids, the running ones with their start times, as macOS reads them. -/
def procsDarwin (pids : List Nat) : IO (Option (List (Nat × String))) := darwin.table .start pids

/-- Of these pids, the running ones with their start times, as this OS reads them. -/
def procs (pids : List Nat) : IO (Option (List (Nat × String))) := platform.table .start pids

/-- Of these pids, the running ones with their process groups, as this OS reads them. -/
def pgids (pids : List Nat) : IO (Option (List (Nat × Nat))) := do
  return (← platform.table .pgid pids).map (·.filterMap fun (p, g) => g.toNat?.map (p, ·))

/-- This process's ancestors, its parent first. -/
def ancestors : IO (List Nat) := do
  Sample.ancestryM (← platform.parents) (← IO.Process.getPID).toNat 64

/-- Whether the process group `pgid` has a process: signal 0 to the group, sent by `sh`'s builtin `kill` (written `-s 0 --`, the form
dash, bash and macOS's sh all take). -/
def groupAlive (pgid : Nat) : IO Bool := do
  if pgid ≤ 1 then return false
  try
    let r ← IO.Process.output { cmd := "sh", args := #["-c", "kill -s 0 -- -\"$1\" 2>/dev/null", "sh", toString pgid], stdin := .null }
    return r.exitCode == 0
  catch _ => return false

/-- Sends the signal `sig` (`TERM`, `KILL`) to the process group `pgid`: whether `kill` delivered it. -/
def signalGroup (sig : String) (pgid : Nat) : IO Bool := do
  if pgid ≤ 1 then return false
  try
    let r ← IO.Process.output { cmd := "sh", args := #["-c", "kill -s \"$1\" -- -\"$2\" 2>/dev/null", "sh", sig, toString pgid], stdin := .null }
    return r.exitCode == 0
  catch _ => return false

/-- This machine's processes. -/
def processes : Procs IO := ⟨procs, groupAlive⟩

/-- The ledger in `dir`: the file `ledger`, rewritten whole (a temporary file renamed over it) under an exclusive `flock`
of the file `lock`, which also covers removing the old records of detached jobs (`Jobs.prune`). The kernel drops the lock when its holder dies; the handle is kept to the end, since dropping it would
close the file and with it the lock. -/
def fileStore (dir : System.FilePath) (ps : Jobs.Procs := processes) : Store IO where
  withLock f := do
    IO.FS.createDirAll dir
    let lk ← IO.FS.Handle.mk (dir / "lock") .append
    lk.lock
    try
      Jobs.prune ps dir.toString (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
      let p := dir / "ledger"
      let txt ← if ← p.pathExists then IO.FS.readFile p else pure ""
      let (new, a) ← f txt
      if let some t := new then
        let tmp := dir / "ledger.tmp"
        IO.FS.writeFile tmp t
        IO.FS.rename tmp p
      return a
    finally
      lk.unlock

/-- The ledger's directory: `$XDG_STATE_HOME/claim`, else `~/.local/state/claim`. -/
def stateDir : IO System.FilePath := do
  if let some x ← IO.getEnv "XDG_STATE_HOME" then
    if x != "" then return (x : System.FilePath) / "claim"
  let some home ← IO.getEnv "HOME" | throw (IO.userError "neither XDG_STATE_HOME nor HOME is set")
  return (home : System.FilePath) / ".local" / "state" / "claim"

/-- Runs an argv (stdin closed, stderr passed on): its exit code and stdout, none when it did not start. -/
def runArgv (argv : List String) : IO (Option (Int × String)) := do
  let some cmd := argv.head? | return none
  try
    let child ← IO.Process.spawn { cmd, args := argv.tail.toArray, stdin := .null, stdout := .piped, stderr := .inherit }
    let out ← child.stdout.readToEnd
    return some ((← child.wait).toNat, out)
  catch _ => return none

/-- The file a command word names, as execvp finds it on the search path `path`: the word itself when it has a `/`, else
the first `dir/word` that is a file. -/
def whichIn (path cmd : String) : IO (Option String) := do
  let isFile (p : String) : IO Bool := do
    try return (← System.FilePath.metadata p).type != .dir catch _ => return false
  if cmd.contains '/' then return if ← isFile cmd then some cmd else none
  for d in path.splitOn ":" do
    let p := (if d.isEmpty then "." else d) ++ "/" ++ cmd
    if ← isFile p then return some p
  return none

/-- The plugins in the search path `path`: for each name, the first executable file `claim-<name>`, in the path's order. -/
def pluginsIn (path : String) : IO (List (String × String)) := do
  let mut found : List (String × String) := []
  for d in path.splitOn ":" do
    let dir : System.FilePath := if d.isEmpty then "." else d
    let entries ← try dir.readDir catch _ => pure #[]
    let names := (entries.map (·.fileName)).qsort (· < ·)
    for fileName in names do
      let some name := if fileName.startsWith "claim-" then some (fileName.drop 6).toString else none | continue
      if !Claims.okPluginName name || found.any (·.1 == name) then continue
      let p := (dir / fileName).toString
      let isFile ← try pure ((← System.FilePath.metadata p).type != .dir) catch _ => pure false
      if isFile && (← succeeds ["test", "-x", p]) then found := found ++ [(name, p)]
  return found

/-- Runs a file with the standard streams and the environment passed on. -/
def execFile (path : String) (args : List String) : IO UInt32 := do
  try
    let c ← IO.Process.spawn { cmd := path, args := args.toArray }
    return (← c.wait)
  catch e =>
    IO.eprintln s!"claim: {path}: {e}"
    return 127

/-- `whichIn` on PATH, the search path the job is started with. -/
def which (cmd : String) : IO (Option String) := do
  whichIn ((← IO.getEnv "PATH").getD "/usr/bin:/bin") cmd

/-- Passes each signal `w` waits for on to `pid` as `kill -<name>` while `done` is false, at most `fuel` times. -/
def forward (w : Std.Async.Signal.Waiter) (name : String) (pid : UInt32) (done : IO.Ref Bool) : Nat → IO Unit
  | 0 => pure ()
  | n + 1 => do
    let t ← w.wait
    discard <| IO.mapTask (t := t) fun r => do
      if r matches .ok _ then
        unless ← done.get do
          discard <| (IO.Process.output { cmd := "kill", args := #[s!"-{name}", toString pid], stdin := .null }).toBaseIO
          forward w name pid done n

/-- Runs a job with the standard streams passed on, in this process group, so a terminal's Ctrl-C and Ctrl-Z reach it
directly. While it runs, a TERM or HUP sent to this process is passed on to it and an INT is left to it; once it has ended,
the three are ignored, so a signal sent to the whole group cannot end this process before its caller has left the claim. -/
def spawnJob (j : Job IO) : IO UInt32 := do
  let some cmd := j.argv.head? | return 127
  if (← which cmd).isNone then
    IO.eprintln s!"claim: {cmd}: command not found"
    return 127
  let child ← try IO.Process.spawn { cmd, args := j.argv.tail.toArray, cwd := j.cwd.map (·) }
    catch e => do IO.eprintln s!"claim: {e}"; return 127
  let done ← IO.mkRef false
  for (s, name) in [(Std.Async.Signal.sigterm, "TERM"), (.sighup, "HUP"), (.sigint, "")] do
    let w ← Std.Async.Signal.Waiter.mk s true
    if name.isEmpty then discard w.wait else forward w name child.pid done 1000
  try
    j.started child.pid.toNat
    child.wait
  finally
    done.set true

/-- Starts an argv in its own session, its standard streams closed. -/
def detachArgv (argv : List String) (cwd : String) : IO (Option Nat) := do
  let some cmd := argv.head? | return none
  try
    let c ← IO.Process.spawn { cmd, args := argv.tail.toArray, cwd := some cwd, setsid := true, stdin := .null,
                               stdout := .null, stderr := .null }
    return some c.pid.toNat
  catch _ => return none

/-- Runs an argv, its stdout handed to `emit` as it comes and each line of its stderr to `line` as it comes. -/
def streamArgv (argv : List String) (emit : ByteArray → IO Unit) (line : String → IO Unit) : IO (Option Int) := do
  let some cmd := argv.head? | return none
  try
    let c ← IO.Process.spawn { cmd, args := argv.tail.toArray, stdin := .null, stdout := .piped, stderr := .piped }
    let errs ← IO.asTask (prio := .dedicated) do
      repeat
        let l ← c.stderr.getLine
        if l.isEmpty then break
        line (String.ofList (l.toList.filter (· != '\n')))
    repeat
      let b ← c.stdout.read 65536
      if b.isEmpty then break
      emit b
    discard <| IO.wait errs
    return some (← c.wait).toNat
  catch _ => return none

/-- This machine, its ledger in `dir`, its default settings file `config`, `self` the argv that runs this claim. -/
def host (dir : System.FilePath) (config : Option String) (self : List String := ["claim"]) : Host IO where
  run := runArgv
  sleep ms := IO.sleep ms.toUInt32
  err s := IO.eprintln s
  out s := IO.println s
  now := return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  sample := platform.sample
  procs := processes
  pgids := pgids
  signalGroup := signalGroup
  store := fileStore dir
  config := config
  caps := platform.caps
  peak := platform.peak
  cpu := platform.cpu
  found cmd := return (← which cmd).isSome
  plugins := do pluginsIn ((← IO.getEnv "PATH").getD "")
  exec := execFile
  spawn := spawnJob
  ancestors := ancestors
  detach := detachArgv
  stream := streamArgv
  write b := do
    let o ← IO.getStdout
    o.write b
    o.flush
  self := self
  dir := dir.toString
  cwd := return (← IO.currentDir).toString

end Claims.System
