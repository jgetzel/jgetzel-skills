import Claims.Text

/-! How a job runs: at the lowest CPU priority and, where `ionice` works, idle I/O; or capped in memory by a systemd scope. -/

namespace Claims

/-- The command `cmd` as `sh -c` runs it, at the lowest CPU priority and, where `ionice` works, idle I/O. The exit code is
the command's. -/
def lowPrioWith (tail : String) : String :=
  s!"if ionice -c3 true 2>/dev/null; then exec ionice -c3 nice -n 19 {tail}; else exec nice -n 19 {tail}; fi"

/-- `sh -c (lowPrio cmd)` runs the shell command `cmd` at the lowest priority. -/
def lowPrio (cmd : String) : String := lowPrioWith ("sh -c " ++ shquote cmd)

/-- `sh -c (memCap unit memKb cmd)` runs the shell command `cmd` in its own systemd user scope `unit` with
`MemoryMax=memKb` KiB and no swap, where the machine has one; elsewhere it warns on stderr and runs `cmd` uncapped. -/
def memCap (unit : String) (memKb : Int) (cmd : String) : String :=
  s!"if systemd-run --user --scope --quiet true 2>/dev/null; then exec systemd-run --user --scope --quiet --collect --unit={unit} -p MemoryMax={memKb}K -p MemorySwapMax=0 -- sh -c {shquote cmd}; " ++
  s!"else echo 'claim: memory not capped here (no systemd user scope); --mem is a reservation only' >&2; exec sh -c {shquote cmd}; fi"

/-- The same for an argv: `sh -c LOWPRIO_ARGV sh cmd args…`. -/
def LOWPRIO_ARGV : String := lowPrioWith "\"$@\""

end Claims
