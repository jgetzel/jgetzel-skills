import Std.Time
import Claims.Host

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

/-- Linux: each pid's /proc/<pid>/stat; a pid with none has ended. -/
def procsLinux (pids : List Nat) : IO (Option (List (Nat × String))) := do
  let mut live := []
  for p in pids do
    try
      if let some s := Sample.statStart (← IO.FS.readFile s!"/proc/{p}/stat") then live := live ++ [(p, s)]
    catch e =>
      match e with
      | .noFileOrDirectory .. | .noSuchThing .. => pure ()
      | _ => return none
  return some live

/-- macOS (and any `ps` with `lstart`): one `ps` of every process, in the C locale so a start time reads the same from
any caller, kept to the pids asked for. Every process rather than `-p`: BSD `ps` rejects a whole list for one pid past its
`pid_max`. Each keyword gets its own `-o`, since BSD `ps` takes the rest of the argument as the header. -/
def procsDarwin (pids : List Nat) : IO (Option (List (Nat × String))) := do
  if pids.isEmpty then return some []
  try
    let r ← IO.Process.output { cmd := "ps", args := #["-A", "-o", "pid=", "-o", "lstart="], stdin := .null,
                                env := #[("LC_ALL", some "C")] }
    if r.exitCode != 0 then return none
    return some ((Sample.psStarts r.stdout).filter fun (p, _) => pids.contains p)
  catch _ => return none

/-- The ledger in `dir`: the file `ledger`, rewritten whole (a temporary file renamed over it) under an exclusive `flock`
of the file `lock`. The kernel drops the lock when its holder dies; the handle is kept to the end, since dropping it would
close the file and with it the lock. -/
def fileStore (dir : System.FilePath) : Store IO where
  withLock f := do
    IO.FS.createDirAll dir
    let lk ← IO.FS.Handle.mk (dir / "lock") .append
    lk.lock
    try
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

/-- Whether an argv starts and exits 0, its streams closed. -/
def succeeds (argv : List String) : IO Bool := do
  let some cmd := argv.head? | return false
  try
    let c ← IO.Process.spawn { cmd, args := argv.tail.toArray, stdin := .null, stdout := .null, stderr := .null }
    return (← c.wait) == 0
  catch _ => return false

/-- This machine's offer to a job: a systemd user scope where `systemd-run --user --scope` works (a user manager is
reachable), `ionice` where `ionice -c3` works. -/
def caps : IO Wrap.Caps := do
  if System.Platform.isOSX then return { systemdRun := false, ionice := false, os := .darwin }
  let scope ← IO.asTask (succeeds ["systemd-run", "--user", "--scope", "--quiet", "true"]) .dedicated
  let ionice ← succeeds ["ionice", "-c3", "true"]
  let scope := match ← IO.wait scope with | .ok b => b | .error _ => false
  return { systemdRun := scope, ionice, os := if System.Platform.isWindows then .other else .linux }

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

/-- `whichIn` on PATH, the search path the job is started with. -/
def which (cmd : String) : IO (Option String) := do
  whichIn ((← IO.getEnv "PATH").getD "/usr/bin:/bin") cmd

/-- This machine, its ledger in `dir`, its default settings file `config`. -/
def host (dir : System.FilePath) (config : Option String) : Host IO where
  run := runArgv
  sleep ms := IO.sleep ms.toUInt32
  err s := IO.eprintln s
  out s := IO.println s
  now := return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
  sample := if System.Platform.isOSX then sampleDarwin else sampleLinux
  procs := if System.Platform.isOSX then procsDarwin else procsLinux
  store := fileStore dir
  config := config
  caps := caps
  found cmd := return (← which cmd).isSome
  spawn argv := do
    let some cmd := argv.head? | return 127
    if (← which cmd).isNone then
      IO.eprintln s!"claim: {cmd}: command not found"
      return 127
    try
      let child ← IO.Process.spawn { cmd, args := argv.tail.toArray }
      child.wait
    catch e =>
      IO.eprintln s!"claim: {e}"
      return 127

end Claims.System
