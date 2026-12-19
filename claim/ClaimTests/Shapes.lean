import ClaimTests.Drain

/-! The JSON of every command that prints data: one object with `"v":2`, its exact text kept here, so a change of shape is a
change of these tests. -/

namespace Claims.Tests.Shapes
open Claims Claims.Tests Claims.Tests.Cli Claims.Tests.Job Claims.Tests.Drain

private def machine (name claims queue drain : String) (draining off : Bool := false) (enforcement := "\"no-scope\"")
    (cores := "false") (claimed : Int × Int := (0, 0)) : String :=
  "{\"name\":" ++ name.quote ++ ",\"state\":\"up\",\"avail_kb\":16777216,\"busy\":0,\"cap_cores\":8,\"cap_mem_kb\":16777216," ++
  s!"\"claimed_cores\":{claimed.1},\"claimed_mem_kb\":{claimed.2},\"claims\":" ++ claims ++ ",\"cores_enforced\":" ++ cores ++
  ",\"drain_deadline\":" ++ drain ++ s!",\"draining\":{draining},\"enforcement\":" ++ enforcement ++
  ",\"limit_cores\":8,\"limit_mem_kb\":16777216,\"ncpu\":8,\"off\":" ++ toString off ++ ",\"queue\":" ++ queue ++
  ",\"reserve_cores\":0,\"reserve_mem_kb\":0,\"total_kb\":16777216}"

/-- `show --json` of `machines`. -/
private def shown (machines : List String) : String := "{\"v\":3,\"machines\":[" ++ ",".intercalate machines ++ "]}\n"

/-- `claim --json`: every field of a machine, here and a machine that does not answer, each with its name and state. -/
def test_shapes_show (t : T) : IO Unit := do
  let w ← World.new t
  let j (a : List String) : IO String := return (← claim w a).stdout
  eq (← j ["--json", "here"]) (shown [machine "here" "[]" "[]" "null"])
  holder w 4242 "hog"
  discard <| op w ["try", "w1", "8", "1024", "-", "t", "60", "waiter", "x"]
  eq (← j ["show", "--json", "here"]) (shown [machine "here"
    ("[{\"cmd\":\"cmd\",\"cores\":2,\"est_s\":null,\"holder\":\"p4242@s4242\",\"id\":\"hog\",\"mem_kb\":1024," ++
      "\"start\":1000000,\"who\":\"w\"}]")
    ("[{\"cores\":8,\"exclusive\":false,\"first\":1000000,\"held\":false,\"id\":\"w1\",\"mem_kb\":1024,\"since\":null," ++
      "\"who\":\"waiter\"}]") "null" (claimed := (2, 1024))])
  discard <| op w ["drain", "1000600"]
  has (← j ["--json", "here"]) ",\"drain_deadline\":1000600,\"draining\":true,"
  oneDeadMachine t
  eq (← j ["--json", "laptop"]) (shown ["{\"name\":\"laptop\",\"state\":\"unreachable\",\"why\":\"unreachable (no claim-op reply, exit 1)\"}"])

/-- A machine that answers says whether claimed memory and cores are enforced on it: a far side's own answer, its keys in
place. -/
def test_shapes_show_far (t : T) : IO Unit := do
  let w ← World.new t
  let far ← farReply t "far-claim" (idleLs (some .scope) (some true))
  farConfig t ["laptop"] s!"[machine.laptop]\nremote = {far.quote}\n"
  eq (← claim w ["--json", "laptop"]).stdout
    (shown [machine "laptop" "[]" "[]" "null" (enforcement := "\"scope\"") (cores := "true")])

/-- `take --json`: a grant, and each state `--no-wait` answers. -/
def test_shapes_take (t : T) : IO Unit := do
  let w ← World.new t
  let j (a : List String) : IO R := claim w ("take" :: "--json" :: a)
  eq (← j ["--id", "g1", "--cores", "1"]).stdout "{\"v\":3,\"machine\":\"here\",\"id\":\"g1\",\"cores\":1,\"mem_kb\":2097152,\"expires\":1000900}\n"
  eq (← j ["--no-wait", "--id", "g2", "--cores", "1", "--ttl", "60s"]).stdout
    "{\"v\":3,\"state\":\"granted\",\"machine\":\"here\",\"id\":\"g2\",\"cores\":1,\"mem_kb\":2097152,\"expires\":1000060}\n"
  let r ← j ["--no-wait", "--id", "g3", "--cores", "8"]
  eq r.code 0; eq r.stdout "{\"v\":3,\"state\":\"waiting\",\"id\":\"g3\"}\n"
  let r ← j ["--no-wait", "--id", "g4", "--cores", "9"]
  eq r.code 255; eq r.stdout "{\"v\":3,\"state\":\"never\",\"id\":\"g4\"}\n"
  discard <| op w ["off"]
  let r ← j ["--no-wait", "--id", "g5"]
  eq r.code 255; eq r.stdout "{\"v\":3,\"state\":\"off\",\"id\":\"g5\"}\n"

/-- `run --detach --json`: the machine, the claim and the job. -/
def test_shapes_run_detach (t : T) : IO Unit := do
  let w ← World.new t
  discard <| claim w ["take", "--id", "c1"]
  let r ← claim w ["run", "--claim", "c1", "--keep", "--detach", "--json", "--", "true"]
  eq r.code 0; eq r.stdout "{\"v\":3,\"machine\":\"here\",\"claim\":\"c1\",\"job\":\"c1.1\"}\n"
  let r ← claim w ["run", "--claim", "c1", "--keep", "--detach", "--", "true"]
  eq r.stdout "c1.2\n"
  eq (← claim w ["run", "--json", "--", "true"]).code 2
  farConfig t ["laptop"]
  seedFar t "laptop" "f1"
  let r ← claim w ["run", "--claim", "f1@laptop", "--detach", "--json", "--", "true"]
  eq r.code 0; eq r.stdout "{\"v\":3,\"machine\":\"laptop\",\"claim\":\"f1\",\"job\":\"f1.1\"}\n"

/-- `wait --json`: a job that exited (with its claim's cores and memory, its peak and its CPU use written down), one the drain
stopped, one that was lost. -/
def test_shapes_wait (t : T) : IO Unit := do
  let w ← World.new t
  let cpu := "wall_usec 3000000\nusage_usec 11700000\nnr_periods 30\nnr_throttled 12\nthrottled_usec 900000\n"
  for (j, files) in [("done.1", [("rc", "3\n"), ("cores", "4\n"), ("mem", "1048576\n"), ("peak", "308224\n"), ("cpu", cpu)]),
      ("drn.1", [("drained", "")]), ("gone.1", [])] do
    mkdir s!"{w.dir}/jobs/{j}"
    put s!"{w.dir}/jobs/{j}/pid" "4000000 sx\n"
    for (f, c) in files do put s!"{w.dir}/jobs/{j}/{f}" c
  let r ← claim w ["wait", "--json", "done.1"]
  eq r.code 3
  eq r.stdout ("{\"v\":3,\"state\":\"exited\",\"rc\":3,\"mem_kb\":1048576,\"peak_kb\":308224,\"cores\":4,\"cpu_usec\":11700000," ++
    "\"wall_usec\":3000000,\"nr_periods\":30,\"nr_throttled\":12,\"throttled_usec\":900000}\n")
  let nulls := ",\"cores\":null" ++ cpuNull
  let r ← claim w ["wait", "--json", "drn.1"]
  eq r.code 75; eq r.stdout ("{\"v\":3,\"state\":\"drained\",\"rc\":75,\"mem_kb\":null,\"peak_kb\":null" ++ nulls)
  let r ← claim w ["wait", "--json", "gone.1"]
  eq r.code 255; eq r.stdout ("{\"v\":3,\"state\":\"lost\",\"rc\":null,\"mem_kb\":null,\"peak_kb\":null" ++ nulls)

/-- `drain --json`, and `version --json` with its text. -/
def test_shapes_drain_and_version (t : T) : IO Unit := do
  let w ← World.new t
  let r ← claim w ["drain", "here", "--deadline", "10m", "--json"]
  eq r.code 0
  eq r.stdout "{\"v\":3,\"machine\":\"here\",\"state\":\"drained\",\"deadline\":1000600,\"stopped\":0,\"killed\":0}\n"
  eq (← claim w ["version", "--json"]).stdout "{\"v\":3,\"version\":\"0.1.0\",\"wire\":4}\n"
  eq (← claim w ["version"]).stdout "claim 0.1.0 (wire 4)\n"
  eq (← claim w ["--version"]).stdout "claim 0.1.0 (wire 4)\n"
  eq (← claim w ["version", "x"]).code 2

def tests : List Case := tests%

end Claims.Tests.Shapes
