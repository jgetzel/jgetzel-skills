import Claims.Sample
import Claims.Wrap

/-! What `claim` needs of the world, as a record: `Claims.System` fills it with `IO`, the tests with fakes. -/

namespace Claims

/-- The ledger's text under the machine's lock. `withLock f` holds the lock while `f` reads the text and returns the text
to write back (none: unchanged) and its result. -/
structure Store (m : Type → Type) where
  withLock : {α : Type} → (String → m (Option String × α)) → m α

/-- A job to start: its argv, its working directory (none: this process's) and what to do with its pid once it runs. -/
structure Job (m : Type → Type) where
  argv : List String
  cwd : Option String := none
  started : Nat → m Unit

/-- The processes as the ledger and the jobs' records ask about them. -/
structure Procs (m : Type → Type) where
  /-- Of these pids, the running ones with their start times; none when the process table could not be read. -/
  table : List Nat → m (Option (List (Nat × String)))
  /-- Whether the process group with this id has a process. -/
  group : Nat → m Bool

/-- The world. `run`: an argv's exit code and stdout, none when it did not start. -/
structure Host (m : Type → Type) where
  run : List String → m (Option (Int × String))
  /-- Sleeps `ms` milliseconds. -/
  sleep : Nat → m Unit
  /-- A line to stderr. -/
  err : String → m Unit
  /-- A line to stdout. -/
  out : String → m Unit
  /-- Epoch seconds. -/
  now : m Int
  /-- This machine's reading, or why it failed. -/
  sample : m (Except String Sample)
  procs : Procs m
  /-- Of these pids, the running ones with their process groups; none when the process table could not be read. -/
  pgids : List Nat → m (Option (List (Nat × Nat)))
  /-- Sends a signal (`TERM`, `KILL`) to a process group: whether it was delivered. -/
  signalGroup : String → Nat → m Bool
  store : Store m
  /-- The default settings file (none: neither XDG_CONFIG_HOME nor HOME is set). -/
  config : Option String
  /-- Runs a job with this environment and the standard streams passed on, in this process group, a TERM or HUP sent to
  this process passed on to it: its exit code, 127 when it did not start. -/
  spawn : Job m → m UInt32
  /-- This process's ancestors, its parent first. -/
  ancestors : m (List Nat)
  /-- Starts an argv in its own session (`setsid`), in the directory given, its standard streams closed: its pid, none when
  it did not start. -/
  detach : List String → String → m (Option Nat)
  /-- Runs an argv, its stdin closed, handing its stdout on as it comes and each line of its stderr as it comes: its exit
  code, none when it did not start. -/
  stream : List String → (ByteArray → m Unit) → (String → m Unit) → m (Option Int)
  /-- Bytes to stdout, as they are. -/
  write : ByteArray → m Unit
  /-- The argv that runs this claim. -/
  self : List String
  /-- The ledger's directory, where the records of detached jobs are kept too. -/
  dir : String
  /-- The current directory. -/
  cwd : m String
  /-- What this machine offers a job: a systemd user scope, `ionice`. -/
  caps : m Wrap.Caps
  /-- The peak memory (KiB) of the systemd scope `unit` this process runs in, none where it runs in no such scope or there is
  no reading. -/
  peak : String → m (Option Int)
  /-- The `cpu.stat` of the systemd scope `unit` this process runs in, none where it runs in no such scope or there is none. -/
  cpu : String → m (Option String)
  /-- Whether a command word names a file to run, as execvp finds it. -/
  found : String → m Bool
  /-- The plugins on PATH: for each name, the first executable file `claim-<name>` (`[a-z0-9-]+`), in PATH's order. -/
  plugins : m (List (String × String))
  /-- Runs a file with these arguments, the standard streams and the environment passed on: its exit code, 127 when it did
  not start. -/
  exec : String → List String → m UInt32

end Claims
