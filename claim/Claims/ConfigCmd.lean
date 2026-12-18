import Claims.Cmd

/-! `claim config`: the settings as claim resolves them, read only. -/

namespace Claims

/-- The settings of the file `f` as JSON: the file and whether it exists, the size, poll, steady, nice and limit every
command starts from, and each machine in the settings' order with its host, transport and remote command. -/
def File.settingsJson (f : File) : Json :=
  let s := Config.resolve f.parsed {} none
  Json.doc [("file", .str f.name), ("exists", .bool f.parsed.isSome), ("cores", .int s.cores), ("mem_kb", .int s.memKib),
    ("poll_ms", .int s.pollMs), ("steady_s", .int s.steadyS), ("nice", .bool s.nice), ("limit", .bool s.limit),
    ("machines", .arr (s.machines.toArray.map fun n =>
      let m := Config.resolve f.parsed {} (some n)
      Json.mkObj [("name", .str n), ("host", .str m.host), ("transport", .str m.transport), ("remote", .str m.remote)]))]

/-- The settings of the file `f` as lines: the file, what every command starts from, then a line per machine. -/
def File.settingsLines (f : File) : List String :=
  let s := Config.resolve f.parsed {} none
  let onOff (b : Bool) : String := if b then "on" else "off"
  [s!"settings: {f.name}{if f.parsed.isSome then "" else " (none: the defaults)"}",
   s!"  cores {s.cores}, mem {gi s.memKib}G, poll {s.pollMs}ms, steady {s.steadyS}s, nice {onOff s.nice}, limit {onOff s.limit}"] ++
  s.machines.map fun n =>
    let m := Config.resolve f.parsed {} (some n)
    s!"{n}: host {m.host}, transport {m.transport}, remote {m.remote}"

/-- `claim config [--json]`: the settings as claim reads them (`--config FILE`, else the default file), read only. -/
def configCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  unless i.pos.isEmpty do bad h i.usage
  let f ← readFile h i.config
  if i.flags.has "--json" then h.out f.settingsJson.compress else for l in f.settingsLines do h.out l
  return 0

end Claims
