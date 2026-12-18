import Claims.System
import Claims.Cli

/-! `claim`: sized claims on a machine's cores and memory (`claim -h`). -/

def main (args : List String) : IO UInt32 := do
  Claims.cli (Claims.System.host (← Claims.System.stateDir) (← Claims.Config.defaultPath) [(← IO.appPath).toString]) args
