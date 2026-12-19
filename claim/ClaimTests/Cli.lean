import ClaimTests.Fake
import Claims.Cli

/-! `claim`'s command line, run in-process on a fake world (an idle 8-core, 16G machine at a fixed time; the real ledger
store, lock and jobs in the test's dir), and the built `claim` where a test needs the binary itself. -/

namespace Claims.Tests.Cli
open Claims Claims.Tests

#guard (Args.duration "--ttl" "90").toOption == some 90
#guard (Args.duration "--ttl" "10m").toOption == some 600
#guard (Args.duration "--ttl" "1500ms").toOption == some 2
#guard (Args.duration "--ttl" "2h").toOption == some 7200
#guard (Args.duration "--ttl" "0").toOption == none
#guard (Args.duration "--ttl" "5x").toOption == none
#guard (Args.duration "--ttl" "-5").toOption == none
#guard (Args.duration0 "--steady" "0").toOption == some 0
#guard (Args.durationMs "--poll" "1500ms").toOption == some 1500
#guard (Args.durationMs "--poll" "2").toOption == some 2000
#guard (Args.durationMs "--poll" "0ms").toOption == none
#guard (Args.size "--mem" "512M").toOption == some 524288
#guard (Args.size "--mem" "1.5").toOption == some 1572864
#guard (Args.size "--mem" "100K").toOption == some 100
#guard (Args.size "--mem" "0").toOption == none
#guard (Args.size "--mem" "lots").toOption == none
#guard (Args.size0 "--mem" "0").toOption == some 0
#guard (Args.parse { valued := ["--a"], bare := ["--b"] } ["x", "--a", "1", "--b", "y", "--a", "2"]).toOption ==
  some ⟨["x", "y"], [("--a", some "2"), ("--b", none), ("--a", some "1")], []⟩
#guard (Args.parse { valued := ["--a"], tail := .dashes } ["--a", "1", "--", "--a", "x"]).toOption ==
  some ⟨[], [("--a", some "1")], ["--a", "x"]⟩
#guard (Args.parse { valued := ["--a"], tail := .after 1 } ["--a", "1", "m", "--a", "2", "op", "--a", "x"]).toOption ==
  some ⟨["m"], [("--a", some "2"), ("--a", some "1")], ["op", "--a", "x"]⟩
#guard (Args.parse {} ["--"]).toOption == none
#guard (Args.parse { valued := ["--a"] } ["--a"]).toOption == none
#guard commandWord ["--config", "f", "run", "--", "x"] == some ("run", ["--config", "f", "--", "x"])
#guard commandWord ["--who", "run", "run", "--", "x"] == some ("run", ["--who", "run", "--", "x"])
#guard commandWord ["--json", "--", "run"] == none

/-- A `run` polling every 200 ms, with `steady` as the memory wait. -/
def quick (args : List String) (steady : Int) : List String :=
  match args with
  | "run" :: rest => ["run", "--poll", "200ms", "--steady", s!"{steady}s"] ++ rest
  | _ => args

/-- `claim args…` in-process in `w` (a `run` as `quick`): its code, stdout and stderr. -/
def claim (w : World) (args : List String) (steady : Int := Config.defaultSteadyS) : IO R := do
  let w ← w.fresh
  let code ← Claims.cli w.host (quick args steady)
  return { stdout := ← w.out.get, stderr := ← w.err.get, code := code.toNat }

/-- `claim args…` in-process in `w` in the background (a `run` as `quick`): its world, whose `out` and `err` are its own,
and its exit code to come. -/
def bg (w : World) (args : List String) : IO (World × Task (Except IO.Error UInt32)) := do
  let w ← w.fresh
  return (w, ← IO.asTask (Claims.cli w.host (quick args Config.defaultSteadyS)) .dedicated)

/-- Waits (100 ms steps, up to 20 s) for `p`. -/
def until_ (p : IO Bool) : IO Unit := do
  for _ in [0:200] do
    if ← p then return
    IO.sleep 100
  fail "timed out"

def saysErr (w : World) (s : String) : IO Bool := return subIn (← w.err.get) s

/-- The background run's exit code, once it ends. -/
def ended (task : Task (Except IO.Error UInt32)) : IO UInt32 := do
  until_ (IO.hasFinished task)
  IO.ofExcept (← IO.wait task)

def test_claim_help_and_op_from_the_binary (t : T) : IO Unit := do
  has (← t.exec [← bin, "-h"]).stdout "claim: sized claims"
  -- this machine's real reading, and its ledger under XDG_STATE_HOME
  let r ← t.exec [← bin, "op", "here", "ls"]
  let x := opText ["ls"] r.stdout
  eq r.code 0; eq ((splitlines x).headD "") "claim-op 4"; eq (words ((splitlines x).getD 1 "")).length 9
  has x "\nenforced "; has x "\ncores_enforced "
  eq ((splitlines (← t.exec [← bin, "op", "here", "bogus"]).stdout).headD "") "claim-op 4"
  eq (← t.exec [← bin, "op", "here", "bogus"]).code 2
  eq (← t.exec [← bin, "op", "here", "off"]).code 0
  let r ← t.exec [← bin, "here"]
  eq ((splitlines r.stdout).headD "") "here: off"; has r.stdout "  claimed "; has r.stdout " enforced"
  has (← ledgerAt [t.d, ".state", "claim", "ledger"]) "off 1"
  -- the default settings file is under XDG_CONFIG_HOME
  let r ← t.exec [← bin, "nowhere"]
  eq r.code 2; has r.stderr s!"no machine nowhere: {t.d}/.config/claim/config.toml does not exist"

def test_claim_show_and_op (t : T) : IO Unit := do
  let w ← World.new t
  has (← claim w []).stdout "here: 0 of 8 cores claimed (cap 8 of 8, 0.0 busy), 0.0 of 16.0G claimed (16.0G available)"
  eq ((splitlines (opText ["ls"] (← claim w ["op", "here", "ls"]).stdout)).take 2) ["claim-op 4", "8 0.00 16777216 16777216 8 16777216 0 0 0"]
  has (← claim w ["--json"]).stdout "\"ncpu\":8"
  has (← claim w ["--json"]).stdout "{\"v\":3,\"machines\":[{\"name\":\"here\",\"state\":\"up\",\"avail_kb\":16777216,\"busy\":0,"
  eq (← claim w ["op", "here", "bogus"]).code 2

def test_claim_cap_off_on (t : T) : IO Unit := do
  let w ← World.new t
  discard <| claim w ["cap", "here", "--cores", "3"]
  has (← claim w []).stdout "cap 3 of 8"
  discard <| claim w ["off", "here"]
  eq (splitlines (← claim w []).stdout)
    ["here: off", "  claimed cores and memory are not enforced here (no systemd user scope): a reservation only"] "off, nothing claimed"
  discard <| claim w ["on", "here"]
  discard <| claim w ["cap", "here", "--cores", "all"]
  has (← claim w []).stdout "cap 8 of 8"
  eq (← claim w ["cap", "nowhere", "--cores", "2"]).code 1

def test_claim_run_holds_the_claim_while_it_runs (t : T) : IO Unit := do
  let w ← World.new t
  let b ← bin
  let r ← claim w ["run", "--cores", "3", "--mem", "1.5", "--", "sh", "-c", s!"echo {"{"}cores} {"{"}mem} {"{"}claim} $$; {shquote b} op here ls"]
  eq r.code 0
  let id := s!"sh-{← IO.Process.getPID}-1000000"
  has r.stdout s!"3 1536 {id} "
  let job := (words ((splitlines r.stdout).headD "")).getD 3 ""
  -- held by this process and the job, each by its pid and start time
  has (lsIn r.stdout) s!"c {id} 3 1572864 p{(← IO.Process.getPID)}@"
  has (lsIn r.stdout) s!",p{job}@"
  -- and drops it
  eq (← rows w "c").length 0

def test_claim_run_exits_with_the_commands_code (t : T) : IO Unit := do
  let w ← World.new t
  eq (← claim w ["run", "--cores", "1", "--", "sh", "-c", "exit 7"]).code 7
  eq (← claim w ["run", "--cores", "1", "--", "true"]).code 0

/-- A command that is not there is 127, said before anything is claimed, even on a full machine; one named by a placeholder
is looked for once it is known, and its claim is dropped. -/
def test_claim_run_a_missing_command_is_127 (t : T) : IO Unit := do
  let w ← World.new t
  for flags in [[], ["--no-nice", "--no-limit"]] do
    let r ← claim w (["run", "--cores", "1"] ++ flags ++ ["--", "no-such-command-x", "a"])
    eq r.code 127; has r.stderr "claim: no-such-command-x: command not found"
  has (← op w ["try", "hog", "8", "1024", "-", "t", "60", "w", "cmd"]).out "ok 8"
  eq (← claim w ["run", "--cores", "1", "--", "no-such-command-x"]).code 127
  discard <| op w ["drop", "hog"]
  let r ← claim w ["run", "--cores", "1", "--", "x{cores}"]
  eq r.code 127; has r.stderr "claim: x1: command not found"
  eq (← rows w "c").length 0; eq (← rows w "q").length 0
  eq (← w.spawned.get) []

def test_claim_run_nothing_fits_is_255 (t : T) : IO Unit := do
  let w ← World.new t
  let r ← claim w ["run", "--cores", "9", "--", "true"]
  eq r.code 255
  has r.stderr "nothing can run this job"; has r.stderr "needs more than the cap (8 cores"

def test_claim_run_at_the_lowest_priority_and_with_its_claim (t : T) : IO Unit := do
  let w ← World.new t
  let niced := strip (← t.exec ["nice", "-n", "19", "sh", "-c", "ps -o nice= -p $$ | tr -d ' '"]).stdout
  let r ← claim w ["run", "--cores", "2", "--", "sh", "-c", "echo {cores} nice=$(ps -o nice= -p $$ | tr -d ' ')"]
  eq r.stdout s!"2 nice={niced}\n"; eq r.code 0
  eq (← rows w "c").length 0
  -- where ionice works the job's I/O class is idle
  if (← t.exec ["ionice", "-c3", "true"]).code == 0 then
    w.caps.modify ({ · with ionice := true })
    has (← claim w ["run", "--", "sh", "-c", "ionice -p $$"]).stdout "idle"

def test_claim_run_est_is_in_the_claim_line (t : T) : IO Unit := do
  let w ← World.new t
  let b ← bin
  has (lsIn (← claim w ["run", "--est", "90", "--", "sh", "-c", s!"{shquote b} op here ls"]).stdout) " ~90 "
  eq (← claim w ["run", "--est", "x", "--", "true"]).code 2

def test_claim_run_waits_while_the_ledger_is_full (t : T) : IO Unit := do
  let w ← World.new t
  has (← op w ["try", "hog", "8", "1024", "-", "t", "60", "w", "cmd"]).out "ok 8"
  let (r, task) ← bg w ["run", "--cores", "2", "--", "echo", "ran"]
  until_ (saysErr r "waiting for room")
  IO.sleep 600
  eq (← IO.hasFinished task) false
  discard <| op w ["drop", "hog"]
  eq (← ended task) 0
  eq (strip (← r.out.get)) "ran"

/-- The wait line says what the head waits on: a claim without an estimate, by name, and unclaimed use with the yield's
time left. -/
def test_claim_run_wait_line_names_what_the_head_waits_on (t : T) : IO Unit := do
  let w ← World.new t
  has (← op w ["try", "ci", "4", "1024", "-", "t", "60", "hpl-ci", "bisect"]).out "ok 4"
  let (r, task) ← bg w ["run", "--cores", "all", "--", "echo", "alone"]
  until_ (saysErr r "waiting for room: here: whole machine waits on hpl-ci (4 cores, no estimate, ")
  discard <| op w ["drop", "ci"]
  eq (← ended task) 0
  eq (strip (← r.out.get)) "alone"
  -- 4 busy cores no claim explains
  w.sample.set { IDLE with busy := 400 }
  let (r, task) ← bg w ["run", "--cores", "all", "--", "echo", "alone"]
  until_ (saysErr r "waiting for room: here: whole machine waits on 4.0 cores unclaimed use, yields in 10m")
  discard <| op w ["off"]
  eq (← ended task) 255

/-- A reading that fails is asked again, not taken for "nothing can run". -/
def test_claim_run_a_failed_reading_is_asked_again (t : T) : IO Unit := do
  let w ← World.new t
  -- the store tries three times per op; the first op of the run fails whole
  w.fails.set 3
  let r ← claim w ["run", "--cores", "1", "--", "echo", "ran"]
  eq r.code 0; eq r.stdout "ran\n"
  has r.stderr "here: reading the machine failed 3 times: the fake reading failed; asking again"

/-- Writes the default settings file. -/
def configure (t : T) (text : String) : IO Unit := do
  mkdir (t.d ++ "/.config/claim")
  put (t.d ++ "/.config/claim/config.toml") text

/-- One configured machine that never answers. -/
def oneDeadMachine (t : T) : IO Unit := configure t "machines = [\"laptop\"]\ntransport = \"false {host}\"\n"

/-- A transport that hands its words to `sh -c` as ssh hands them to the far shell, on a machine whose state and settings
are `far/<host>` in the test's dir; a host named `dead…` waits two seconds and fails as ssh does when it cannot connect. -/
def fakeTransport (t : T) : IO String := do
  let p := t.d ++ "/bin/fake-ssh"
  let far := shquote (t.d ++ "/far") ++ "/\"$host\""
  put p ("#!/bin/sh\nhost=$1; shift\ncase $host in dead*) sleep 2; exit 255;; esac\n" ++
    s!"mkdir -p {far}\nXDG_STATE_HOME={far} XDG_CONFIG_HOME={far} exec sh -c \"$*\"\n")
  discard <| t.exec ["chmod", "+x", p]
  return p

/-- Settings naming `machines`, reached through `fakeTransport` with the built `claim` as the remote, then `extra`. -/
def farConfig (t : T) (machines : List String) (extra : String := "") : IO Unit := do
  let tr ← fakeTransport t
  configure t (s!"machines = [{", ".intercalate (machines.map (·.quote))}]\ntransport = {(tr ++ " {host}").quote}\n" ++
    s!"remote = {(shquote (← bin)).quote}\n" ++ extra)

/-- An executable script in the test's `bin`. -/
def script (t : T) (name body : String) : IO String := do
  let p := t.d ++ "/bin/" ++ name
  put p ("#!/bin/sh\n" ++ body)
  discard <| t.exec ["chmod", "+x", p]
  return p

/-- A far side in the test's `bin` that answers every op with `r` as this claim prints it, and exits with its code. -/
def farReply (t : T) (name : String) (r : Ledger.Reply) : IO String := do
  let f := t.d ++ s!"/{name}.reply"
  put f (replyLines r)
  script t name s!"cat {shquote f}\nexit {r.code}\n"

def test_claim_reserve_and_the_one_machine_view (t : T) : IO Unit := do
  let w ← World.new t
  oneDeadMachine t
  eq (← claim w ["reserve", "here", "3", "--mem", "2"]).code 0
  let j ← claim w ["--json", "here"]
  has j.stdout "\"reserve_cores\":3"; has j.stdout "\"reserve_mem_kb\":2097152"; has j.stdout "\"limit_cores\":5"
  has j.stdout "{\"v\":3,\"machines\":[{\"name\":\"here\","; hasnt j.stdout "laptop"
  has (← claim w ["--json"]).stdout "laptop"
  let x ← claim w ["here"]
  has x.stdout "3 reserved, "; has x.stdout "2.0G reserved, "; has x.stdout "0 of 5 cores claimed"
  -- the reservation is the whole of it: no --mem is no memory
  eq (← claim w ["reserve", "here", "1"]).code 0
  has (← claim w ["--json", "here"]).stdout "\"reserve_mem_kb\":0"
  eq (← claim w ["reserve", "here", "0"]).code 0
  let j ← claim w ["--json", "here"]
  has j.stdout "\"reserve_cores\":0"; has j.stdout "\"limit_cores\":8"
  hasnt (← claim w ["here"]).stdout "reserved"
  eq (← claim w ["reserve", "here", "-1"]).code 2
  eq (← claim w ["reserve", "here", "x"]).code 2
  eq (← claim w ["reserve", "here", "2", "--mem", "x"]).code 2
  eq (← claim w ["reserve", "nowhere", "2"]).code 1
  eq (← claim w ["nowhere"]).code 2
  eq (← claim w ["show", "nowhere"]).code 1

/-- Another machine's ledger ops run `claim op here …` there through the transport, every word reaching the far side as
written though its shell reads the line again. -/
def test_claim_ops_on_another_machine_run_claim_there (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop"]
  eq (← claim w ["cap", "laptop", "--cores", "3"]).code 0
  has (← ledgerAt [t.d, "far", "laptop", "claim", "ledger"]) "cap 3 -"
  has (← claim w ["laptop"]).stdout "laptop: 0 of 3 cores claimed (cap 3 of "
  has (← claim w ["--json"]).stdout "{\"name\":\"laptop\",\"state\":\"up\","
  eq (← claim w ["op", "laptop", "bogus"]).code 2
  eq (← claim w ["op", "laptop", "hold", "none", "t"]).code 3
  let odd := ["a b", "\"q\"", "$HOME", "it's", "*", "{cores}", ";", "\\", "`id`"]
  let r ← claim w (["op", "laptop", "try", "x", "1", "1024", "-", "t", "60", "who"] ++ odd)
  eq r.code 0; eq (splitlines r.stdout) ["claim-op 4", "{\"code\":0,\"err\":\"\",\"out\":{\"answer\":\"ok\",\"cores\":1,\"mem_kb\":1024}}"]
  has (← ledgerAt [t.d, "far", "laptop", "claim", "ledger"]) (" who " ++ " ".intercalate odd ++ "\n")
  -- this machine's ledger is untouched
  has (← claim w ["here"]).stdout "cap 8 of 8"

/-- A far side's error comes back in its reply and is said once, after the machine's name: in the show and by a command. -/
def test_claim_a_far_error_is_said_once (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop"]
  eq (← claim w ["cap", "laptop", "--cores", "3"]).code 0
  put (t.d ++ "/far/laptop/claim/ledger") "not a ledger\n"
  let .error why := Ledger.parse "not a ledger\n" | fail "the ledger reads"
  has (← claim w ["laptop"]).stdout s!"laptop: {why}\n"
  let r ← claim w ["cap", "laptop", "--cores", "1"]
  eq r.code 1; eq r.stderr s!"claim: laptop: {why}\n"
  let r ← claim w ["op", "laptop", "ls"]
  eq r.code 1; eq r.stderr ""; eq (replyIn ["ls"] r.stdout) (some { code := 1, err := s!"laptop: {why}" })

/-- `claim config` prints the settings as claim resolves them and changes nothing: the defaults without a file, else the
file's, each machine with its host, transport and remote, in the settings' order. -/
def test_claim_config_prints_the_resolved_settings (t : T) : IO Unit := do
  let w ← World.new t
  let file := t.d ++ "/.config/claim/config.toml"
  let dflt := s!"\"poll_ms\":{Config.defaultPollMs},\"steady_s\":{Config.defaultSteadyS},"
  let r ← claim w ["config", "--json"]
  eq r.code 0
  eq r.stdout ("{\"v\":3,\"file\":" ++ file.quote ++ s!",\"exists\":false,\"cores\":{Config.defaultCores}," ++
    s!"\"mem_kb\":{Config.defaultMemKib}," ++ dflt ++ "\"nice\":true,\"limit\":true,\"machines\":[]}\n")
  configure t ("machines = [\"laptop\", \"desk\"]\ncores = 4\nmem = \"3G\"\nlimit = false\ntransport = \"ssh -p 2222 {host}\"\n" ++
    "[machine.desk]\nhost = \"desk.lan\"\nremote = \"/opt/claim\"\n")
  eq (← claim w ["config", "--json"]).stdout ("{\"v\":3,\"file\":" ++ file.quote ++ ",\"exists\":true,\"cores\":4,\"mem_kb\":3145728," ++
    dflt ++ "\"nice\":true,\"limit\":false,\"machines\":[" ++
    "{\"name\":\"laptop\",\"host\":\"laptop\",\"transport\":\"ssh -p 2222 {host}\",\"remote\":" ++ Config.defaultRemote.quote ++ "}," ++
    "{\"name\":\"desk\",\"host\":\"desk.lan\",\"transport\":\"ssh -p 2222 {host}\",\"remote\":\"/opt/claim\"}]}\n")
  eq (splitlines (← claim w ["config"]).stdout) [s!"settings: {file}",
    s!"  cores 4, mem 3.0G, poll {Config.defaultPollMs}ms, steady {Config.defaultSteadyS}s, nice on, limit off",
    "laptop: host laptop, transport ssh -p 2222 {host}, remote " ++ Config.defaultRemote,
    "desk: host desk.lan, transport ssh -p 2222 {host}, remote /opt/claim"]
  put (t.d ++ "/other.toml") "cores = 6\n"
  has (← claim w ["config", "--json", "--config", t.d ++ "/other.toml"]).stdout ",\"exists\":true,\"cores\":6,"
  eq (← claim w ["config", "--config", t.d ++ "/missing.toml"]).code 1
  eq (← claim w ["config", "here"]).code 2
  eq (← exists_ (w.dir ++ "/ledger")) false

/-- A machine the settings do not name is an error naming the settings file, before anything is asked. -/
def test_claim_an_unknown_machine (t : T) : IO Unit := do
  let w ← World.new t
  let r ← claim w ["nowhere"]
  eq r.code 2; has r.stderr s!"no machine nowhere: {t.d}/.config/claim/config.toml does not exist"
  farConfig t ["laptop"]
  let r ← claim w ["nowhere"]
  eq r.code 2; has r.stderr s!"no machine nowhere in {t.d}/.config/claim/config.toml"; eq r.stdout ""
  for args in [["show", "nowhere"], ["show", "here", "nowhere"], ["cap", "nowhere", "--cores", "2"], ["reserve", "nowhere", "1"],
      ["off", "nowhere"], ["op", "nowhere", "ls"]] do
    let r ← claim w args
    eq r.code 1; has r.stderr s!"no machine nowhere in {t.d}/.config/claim/config.toml"; eq r.stdout ""
  eq (← exists_ (t.d ++ "/far/nowhere")) false
  put (t.d ++ "/other.toml") "machines = [\"desk\"]\n"
  has (← claim w ["--config", t.d ++ "/other.toml", "laptop"]).stderr s!"no machine laptop in {t.d}/other.toml"
  configure t "machines = [\"here\"]\n"
  let r ← claim w []
  eq r.code 1; has r.stderr "machines: here names this machine"

/-- Each op carries its wire version. A far side in another version refuses it before it reads the ledger, and a far side
too old to know `--wire` fails it as a usage error; either way this side names both versions. A reply with none is no answer. -/
def test_claim_a_different_protocol_version_is_refused (t : T) : IO Unit := do
  let w ← World.new t
  let b ← bin
  let old ← script t "old-claim" "echo claim-op 1\necho 'claim: unknown op: --wire' >&2\nexit 2\n"
  let new ← script t "new-claim" "echo claim-op 5\necho '{}'\n"
  let other ← script t "not-claim" "echo hello\n"
  -- the binary itself, as a far side, sent wire 1
  let older ← script t "older-caller" s!"for a; do shift; [ \"$a\" = 4 ] && [ \"$prev\" = --wire ] && a=1; set -- \"$@\" \"$a\"; prev=$a; done\nexec {shquote b} \"$@\"\n"
  farConfig t ["laptop", "old", "new", "other", "older"]
    s!"[machine.old]\nremote = {old.quote}\n[machine.new]\nremote = {new.quote}\n[machine.other]\nremote = {other.quote}\n[machine.older]\nremote = {older.quote}\n"
  let r ← claim w ["cap", "old", "--cores", "1"]
  eq r.code 1; has r.stderr "old: claim there speaks claim-op 1, this claim speaks claim-op 4"
  let r ← claim w ["cap", "new", "--cores", "1"]
  eq r.code 1; has r.stderr "new: claim there speaks claim-op 5, this claim speaks claim-op 4"
  let r ← claim w ["op", "new", "ls"]
  eq r.code 1; eq ((splitlines r.stdout).headD "") "claim-op 4"; eq r.stderr ""
  eq (replyIn ["ls"] r.stdout) (some { code := 1, err := "new: claim there speaks claim-op 5, this claim speaks claim-op 4" })
  -- the far side refuses a wire it does not speak before it reads or writes its ledger
  let r ← claim w ["cap", "older", "--cores", "1"]
  eq r.code 1
  eq (← exists_ (t.d ++ "/far/older/claim/ledger")) false
  let r ← t.exec [b, "op", "here", "--wire", "1", "off"]
  eq r.code 2; eq r.stdout "claim-op 4\n"; has r.stderr "the caller speaks wire 1, this claim speaks wire 4"
  eq (← exists_ (t.d ++ "/.state/claim/ledger")) false
  eq (← t.exec [b, "op", "here", "--wire", "2", "off"]).code 2
  eq (← t.exec [b, "op", "here", "--wire", "3", "off"]).code 2
  eq (← exists_ (t.d ++ "/.state/claim/ledger")) false
  eq (← t.exec [b, "op", "here", "--wire", "4", "off"]).code 0
  has (← ledgerAt [t.d, ".state", "claim", "ledger"]) "off 1"
  let r ← claim w ["old", "new", "other", "laptop"]
  eq r.code 0
  has r.stdout "laptop: 0 of "
  has r.stdout "old: claim there speaks claim-op 1, this claim speaks claim-op 4"
  has r.stdout "new: claim there speaks claim-op 5, this claim speaks claim-op 4"
  has r.stdout "other: unreachable (no claim-op reply"
  let j ← claim w ["--json", "new", "other"]
  has j.stdout "{\"name\":\"new\",\"state\":\"refused\""; has j.stdout "{\"name\":\"other\",\"state\":\"unreachable\""

/-- `claim` asks here and every configured machine at once, and shows them in the settings' order; a machine that does not
answer is unreachable and holds up no other. -/
def test_claim_show_asks_every_machine_at_once (t : T) : IO Unit := do
  let w ← World.new t
  farConfig t ["laptop", "dead1", "desk", "dead2"]
  let t0 ← IO.monoMsNow
  let r ← claim w []
  let took := (← IO.monoMsNow) - t0
  eq r.code 0
  let heads := (splitlines r.stdout).filter (!·.startsWith " ")
  eq (heads.map fun l : String => (l.splitOn ":").headD "") ["here", "laptop", "dead1", "desk", "dead2"]
  has r.stdout "laptop: 0 of "; has r.stdout "desk: 0 of "
  has r.stdout "dead1: unreachable"; has r.stdout "dead2: unreachable"
  unless took < 3500 do fail s!"the show took {took} ms: the dead machines' two seconds each were not waited at once"
  eq ((← claim w ["show", "here", "here"]).stdout.splitOn "here: ").length 2
  let j ← claim w ["show", "--json", "dead2", "here", "dead2"]
  has j.stdout "{\"v\":3,\"machines\":[{\"name\":\"dead2\",\"state\":\"unreachable\""; has j.stdout "{\"name\":\"here\",\"state\":\"up\""

/-- The size comes from the flags, then the settings file (`--config` or the default), then 2 cores and 2G; a machine's
table wins over the top level. -/
def test_claim_settings_through_the_command_line (t : T) : IO Unit := do
  let w ← World.new t
  let size := ["sh", "-c", "echo {cores} {mem}"]
  eq (← claim w (["run", "--"] ++ size)).stdout "2 2048\n"
  configure t "cores = 3\nmem = \"3G\"\n"
  eq (← claim w (["run", "--"] ++ size)).stdout "3 3072\n"
  eq (← claim w (["run", "--cores", "5", "--mem", "1", "--"] ++ size)).stdout "5 1024\n"
  eq (← claim w (["run", "--mem", "512M", "--"] ++ size)).stdout "3 512\n"
  put (t.d ++ "/other.toml") "cores = 4\n"
  eq (← claim w (["run", "--config", t.d ++ "/other.toml", "--"] ++ size)).stdout "4 2048\n"
  put (t.d ++ "/bad.toml") "cores = 2\nbogus = 1\n"
  let r ← claim w ["run", "--config", t.d ++ "/bad.toml", "--", "true"]
  eq r.code 1; has r.stderr s!"{t.d}/bad.toml:2: unknown key bogus"
  let r ← claim w ["--config", t.d ++ "/missing.toml"]
  eq r.code 1; has r.stderr s!"{t.d}/missing.toml: no such file"
  eq (← claim w ["run", "--poll", "0s", "--", "true"]).code 2
  eq (← claim w ["run", "--no-such-flag", "--", "true"]).code 2
  farConfig t ["laptop"] "[machine.desk]\nhost = \"far-desk\"\n"
  eq (← claim w ["cap", "desk", "--cores", "2"]).code 0
  has (← ledgerAt [t.d, "far", "far-desk", "claim", "ledger"]) "cap 2 -"
  eq (← exists_ (t.d ++ "/far/desk")) false

def test_claim_run_all_is_exclusive_and_refuses_mem (t : T) : IO Unit := do
  let w ← World.new t
  eq (← claim w ["run", "--cores", "all", "--mem", "1", "--", "true"]).code 2
  let r ← claim w ["run", "--cores", "all", "--", "sh", "-c", "echo {cores} {mem}"]
  eq r.stdout "8 16384\n"
  -- held by a reservation: it waits, and runs when that is lifted
  discard <| claim w ["reserve", "here", "1"]
  let (r, task) ← bg w ["run", "--cores", "all", "--", "echo", "alone"]
  until_ (saysErr r "waiting for room")
  discard <| claim w ["reserve", "here", "0"]
  eq (← ended task) 0
  eq (strip (← r.out.get)) "alone"

/-- The fixture's available memory, in KiB. -/
def availKb (w : World) (kb : Int) : IO Unit := w.sample.set { IDLE with avail_kb := kb }

/-- A request short of memory by unclaimed use does not wait for it. A given --mem is refused with the reason;
a defaulted one is lowered to what is free, or refused under 1 GiB; the wait line says which and when. -/
def test_claim_run_short_of_memory_by_unclaimed_use (t : T) : IO Unit := do
  let w ← World.new t
  availKb w 4718592
  let r ← claim w ["run", "--cores", "1", "--mem", "10", "--", "echo", "ran"] (steady := 0)
  eq r.code 255; hasnt r.stdout "ran"
  has r.stderr "nothing can run this job: it needs 10.0G, and unclaimed use leaves at most 4.5G with every claim ended"
  has r.stderr "Lower --mem."
  eq (← rows w "q").length 0
  -- the default 2G, with 1.5G free: lowered to nine tenths of it
  availKb w 1572864
  let r ← claim w ["run", "--cores", "1", "--", "sh", "-c", s!"echo {"{"}mem}; {shquote (← bin)} op here ls"] (steady := 0)
  eq r.code 0; has r.stdout "claim-op 4\n"; eq ((splitlines r.stdout).headD "") "1382"
  has (lsIn r.stdout) s!" 1 1415577 p{(← IO.Process.getPID)}@"
  has r.stderr "not 2.0G: unclaimed use leaves at most 1.5G with every claim ended"
  -- with 0.5G free there is nothing to lower it to
  availKb w 524288
  let r ← claim w ["run", "--cores", "1", "--", "echo", "ran"] (steady := 0)
  eq r.code 255; has r.stderr "under the 1.0G it could be lowered to"
  -- before the steady time: the wait line says what will happen and when
  availKb w 1572864
  let (r, task) ← bg w ["run", "--cores", "1", "--", "echo", "ran"]
  until_ (saysErr r "held by unclaimed memory use; younger jobs go first; unclaimed use leaves at most 1.5G with every claim ended: lowered to ")
  discard <| claim w ["off", "here"]
  eq (← ended task) 255

/-- A defaulted core count over the cap is lowered to it, with a line; a given one is refused. -/
def test_claim_run_defaulted_cores_over_the_cap_are_lowered (t : T) : IO Unit := do
  let w ← World.new t
  discard <| claim w ["cap", "here", "--cores", "1"]
  let r ← claim w ["run", "--", "sh", "-c", "echo {cores}"]
  eq r.code 0; eq r.stdout "1\n"
  has r.stderr "claiming 1 cores, 2.0G, not 2 cores, 2.0G: here's cap is 1 cores"
  eq (← claim w ["run", "--cores", "2", "--", "true"]).code 255

/-- The job gets its size only through its words: its environment has the names a command started the same way has, and
no `jobVars` variable. -/
def test_claim_run_sets_no_variables (t : T) : IO Unit := do
  let w ← World.new t
  let names (out : String) := ((splitlines out).filterMap fun l => (l.splitOn "=").head?).toArray.qsort (· < ·)
  let r ← claim w ["run", "--cores", "3", "--", "env"]
  eq r.code 0; has r.stdout "XDG_STATE_HOME="
  let some (_, plain) ← w.host.run ["env"] | throw (IO.userError "env did not run")
  eq (names r.stdout) (names plain)
  for v in jobVars do hasnt r.stdout (v ++ "=")

/-- Fakes for systemd-run and ionice that write their words to a file and run the rest, and a systemctl that logs its words
and answers `show` with the files `result` (else success) and `mempeak` (else not set). -/
def fakeSystemd (t : T) : IO Unit := do
  let d := shquote t.d
  discard <| script t "systemd-run" s!"printf '%s\\n' \"$@\" > {d}/systemd-run.args\nwhile [ \"$1\" != -- ]; do shift; done; shift\nexec \"$@\"\n"
  discard <| script t "ionice" s!"echo \"$@\" > {d}/ionice.args\nshift\nexec \"$@\"\n"
  discard <| script t "systemctl" s!"echo \"$@\" >> {d}/systemctl.log\ncase $2 in show) echo \"Result=$(cat {d}/result 2>/dev/null || echo success)\"; echo \"MemoryPeak=$(cat {d}/mempeak 2>/dev/null || echo '[not set]')\";; esac\n"

/-- The job's argv as each offer of the machine and each setting make it: systemd-run outermost with the claimed memory as
MemoryMax and, where the user manager has the cpu controller, the claimed cores as CPUQuota at the lowest CPU weight, then
`claim peak` inside the scope, then ionice, then nice. -/
def test_claim_run_wraps_the_job_as_the_machine_allows (t : T) : IO Unit := do
  let w ← World.new t
  fakeSystemd t
  let pid ← IO.Process.getPID
  let job := ["sh", "-c", "echo {cores}"]
  let ran := ["sh", "-c", "echo 2"]
  let mem := ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=1073741824", "-p", "MemorySwapMax=0"]
  let rest := [s!"--unit=claim-sh-{pid}-1000000.scope", "--"] ++
    [w.bin, "peak", "--id", s!"sh-{pid}-1000000", "--to", s!"{w.dir}/claim-sh-{pid}-1000000.scope.peak", "--cpu",
      s!"{w.dir}/claim-sh-{pid}-1000000.scope.cpu", "--"]
  let scope := mem ++ rest
  let prio := ["ionice", "-c3", "nice", "-n", "19"]
  for (sd, io, flags, want) in [
      (true, true, [], scope ++ prio ++ ran),
      (true, false, [], scope ++ ["nice", "-n", "19"] ++ ran),
      (false, true, [], prio ++ ran),
      (false, false, [], ["nice", "-n", "19"] ++ ran),
      (true, true, ["--no-nice"], scope ++ ran),
      (true, true, ["--no-limit"], prio ++ ran),
      (true, true, ["--no-nice", "--no-limit"], ran)] do
    w.caps.set { systemdRun := sd, ionice := io }
    w.spawned.set []
    let r ← claim w (["run", "--cores", "2", "--mem", "1"] ++ flags ++ ["--"] ++ job)
    eq r.code 0 s!"{sd} {io} {flags}"; eq r.stdout "2\n"
    eq (← w.spawned.get) [want] s!"systemd {sd}, ionice {io}, {flags}"
  has (← readF [t.d, "systemd-run.args"]) "MemoryMax=1073741824\n"
  eq (strip (← readF [t.d, "ionice.args"])) "-c3 nice -n 19 sh -c echo 2"
  for (idle, flags, want) in [
      (true, [], mem ++ ["-p", "CPUQuota=200%", "-p", "CPUWeight=idle"] ++ rest ++ prio ++ ran),
      (false, [], mem ++ ["-p", "CPUQuota=200%", "-p", "CPUWeight=1"] ++ rest ++ prio ++ ran),
      (true, ["--no-nice"], mem ++ ["-p", "CPUQuota=200%"] ++ rest ++ ran),
      (true, ["--no-limit"], prio ++ ran)] do
    w.caps.set { systemdRun := true, ionice := true, cpu := true, idle }
    w.spawned.set []
    eq (← claim w (["run", "--cores", "2", "--mem", "1"] ++ flags ++ ["--"] ++ job)).code 0
    eq (← w.spawned.get) [want] s!"cpu, idle {idle}, {flags}"
  configure t "nice = false\nlimit = false\n"
  w.spawned.set []
  discard <| claim w (["run", "--cores", "2", "--mem", "1", "--"] ++ job)
  eq (← w.spawned.get) [ran]

/-- A job its scope stopped for memory says so with its claim's size and keeps its code; a failed scope is reset; a job
that exits 0 leaves systemctl alone. A peak nothing inside the scope wrote down is the one systemd keeps of the failed
scope. -/
def test_claim_run_reports_an_oom_kill_and_resets_the_scope (t : T) : IO Unit := do
  let w ← World.new t
  fakeSystemd t
  w.caps.set { systemdRun := true, ionice := false }
  let unit := s!"claim-sh-{← IO.Process.getPID}-1000000.scope"
  eq (← claim w ["run", "--mem", "1", "--", "sh", "-c", "exit 0"]).code 0
  eq (← exists_ (t.d ++ "/systemctl.log")) false
  put (t.d ++ "/result") "oom-kill\n"
  let r ← claim w ["run", "--mem", "1", "--", "sh", "-c", "exit 137"]
  eq r.code 137
  eq r.stderr "claim: the job used more than its 1.0G claim and was stopped; claim more with --mem\n"
  let shown := s!"--user show -p Result -p MemoryPeak -p ActiveState {unit}"
  eq (splitlines (← readF [t.d, "systemctl.log"])) [shown, s!"--user reset-failed {unit}"]
  put (t.d ++ "/mempeak") "1073741824\n"
  let r ← claim w ["run", "--mem", "1", "--", "sh", "-c", "exit 137"]
  eq r.code 137
  eq r.stderr "claim: the job used more than its 1.0G claim (peak 1.0G) and was stopped; claim more with --mem\n"
  put (t.d ++ "/result") "exit-code\n"
  put (t.d ++ "/mempeak") "524288000\n"
  put (t.d ++ "/systemctl.log") ""
  let r ← claim w ["run", "--mem", "1", "--", "sh", "-c", "exit 3"]
  eq r.code 3; eq r.stderr "claim: peak 500M of the 1.0G claim\n"
  eq (splitlines (← readF [t.d, "systemctl.log"])) [shown, s!"--user reset-failed {unit}"]
  eq (← rows w "c").length 0

/-- The show says whether claimed memory is enforced here, and claimed cores, in text and JSON: cores only where a scope works
and the user manager has the cpu controller. -/
def test_claim_show_says_whether_memory_is_enforced_here (t : T) : IO Unit := do
  let w ← World.new t
  oneDeadMachine t
  w.caps.set { systemdRun := true, ionice := true, cpu := true }
  let r ← claim w []
  eq ((splitlines r.stdout).take 2).getLast? (some "  claimed cores and memory are enforced here (a systemd scope per job)")
  hasnt ((splitlines r.stdout).drop 2 |> "\n".intercalate) "claimed "
  let j := (← claim w ["--json"]).stdout
  has j "\"claims\":[],\"cores_enforced\":true,\"drain_deadline\""
  has j "\"draining\":false,\"enforcement\":\"scope\",\"limit_cores\":8"
  hasnt (← claim w ["--json", "laptop"]).stdout "enforce"
  w.caps.set { systemdRun := true, ionice := true }
  has (← claim w ["here"]).stdout
    "  claimed memory is enforced here (a systemd scope per job), claimed cores are not (no cpu controller)"
  has (← claim w ["--json"]).stdout "\"cores_enforced\":false,"
  w.caps.set { systemdRun := false, ionice := true, cpu := true }
  has (← claim w ["here"]).stdout "  claimed cores and memory are not enforced here (no systemd user scope): a reservation only"
  has (← claim w ["--json"]).stdout "\"enforcement\":\"no-scope\""; has (← claim w ["--json"]).stdout "\"cores_enforced\":false,"
  configure t "limit = false\n"
  w.caps.set { systemdRun := true, ionice := true, cpu := true }
  has (← claim w ["here"]).stdout "  claimed cores and memory are not enforced (limit = false)"
  has (← claim w ["--json"]).stdout "\"enforcement\":\"limit-off\""; has (← claim w ["--json"]).stdout "\"cores_enforced\":false,"

/-- A machine that answers `ls` says whether claimed memory is enforced on it, and claimed cores, in text and JSON; one that
does not say is null. An older claim says nothing of cores, which it does not enforce. -/
def test_claim_show_says_whether_memory_is_enforced_there (t : T) : IO Unit := do
  let w ← World.new t
  let on ← farReply t "far-on" (idleLs (some .scope) (some true))
  let memOnly ← farReply t "far-mem" (idleLs (some .scope) (some false))
  let noScope ← farReply t "far-no-scope" (idleLs (some .noScope) (some false))
  let off ← farReply t "far-off" (idleLs (some .unlimited) (some false))
  let silent ← farReply t "far-silent" (idleLs none)
  let old ← farReply t "far-old" (idleLs (some .scope))
  let oldText := (replyLines (idleLs (some .scope))).replace ",\"cores_enforced\":null" ""
  hasnt oldText "cores_enforced"
  put (t.d ++ "/far-old.reply") oldText
  let names := ["scoped", "memonly", "noscope", "unlimited", "silent", "old"]
  farConfig t names (String.join ((names.zip [on, memOnly, noScope, off, silent, old]).map fun (n, f) =>
    s!"[machine.{n}]\nremote = {f.quote}\n"))
  let r ← claim w names
  let said := (splitlines r.stdout).filter (·.startsWith "  claimed ")
  eq said ["  claimed cores and memory are enforced there (a systemd scope per job)",
    "  claimed memory is enforced there (a systemd scope per job), claimed cores are not (no cpu controller)",
    "  claimed cores and memory are not enforced there (no systemd user scope): a reservation only",
    "  claimed cores and memory are not enforced (limit = false)",
    "  claimed memory is enforced there (a systemd scope per job), claimed cores are not (an older claim)"]
  let j := (← claim w ("--json" :: names)).stdout
  has j "{\"name\":\"scoped\",\"state\":\"up\","; has j "\"draining\":false,\"enforcement\":\"scope\",\"limit_cores\":8"
  has j "\"cores_enforced\":true,"; has j "\"cores_enforced\":false,"
  has j "\"enforcement\":\"no-scope\""; has j "\"enforcement\":\"limit-off\""
  has j "\"cores_enforced\":null,\"drain_deadline\":null,\"draining\":false,\"enforcement\":null"
  has j "\"cores_enforced\":null,\"drain_deadline\":null,\"draining\":false,\"enforcement\":\"scope\""

/-- `--config FILE` and `--wire VERSION` stand anywhere before the words a command passes on: before the command, after it
and after its positionals, every command reads the one and refuses another wire; after `--`, or from `op`'s op on, they are
the job's or the op's own words. -/
def test_claim_global_flags_anywhere_before_the_tail (t : T) : IO Unit := do
  let w ← World.new t
  let missing := t.d ++ "/missing.toml"
  let lines : List (List String × List Nat) := [
    (["show"], [0, 1]), (["here"], [0, 1]), (["cap", "here", "--cores", "2"], [0, 1, 2, 4]), (["reserve", "here", "1"], [0, 1, 2, 3]),
    (["off", "here"], [0, 1, 2]), (["on", "here"], [0, 1, 2]), (["version"], [0, 1]), (["run", "--cores", "1", "--", "true"], [0, 1, 3]),
    (["take", "--id", "k"], [0, 1, 3]), (["renew", "k"], [0, 1, 2]), (["drop", "k"], [0, 1, 2]), (["wait", "j"], [0, 1, 2]),
    (["log", "j"], [0, 1, 2]), (["drain", "here"], [0, 1, 2]), (["op", "laptop", "ls"], [0, 1, 2])]
  for (args, spots) in lines do
    for k in spots do
      let at' (g : List String) := args.take k ++ g ++ args.drop k
      if args != ["version"] then
        let r ← claim w (at' ["--config", missing])
        eq r.code 1 s!"{at' ["--config", missing]}"; has r.stderr s!"{missing}: no such file"
      let r ← claim w (at' ["--wire", "1"])
      eq r.code 2 s!"{at' ["--wire", "1"]}"; has r.stderr "the caller speaks wire 1, this claim speaks wire 4"
      eq r.stdout (if args.head? == some "op" then "claim-op 4\n" else "")
  eq (← claim w ["--wire", "4", "version"]).stdout s!"claim {VERSION} (wire 4)\n"
  let r ← claim w ["op", "here", "--bogus", "ls"]
  eq r.code 2; eq r.stdout "claim-op 4\n"; has r.stderr "unknown option --bogus"
  put (t.d ++ "/other.toml") "cores = 4\n"
  let size := ["sh", "-c", "echo {cores}"]
  for args in [["--config", t.d ++ "/other.toml", "run", "--"] ++ size, ["run", "--config", t.d ++ "/other.toml", "--"] ++ size,
      ["--wire", "4", "run", "--wire", "4", "--config", t.d ++ "/other.toml", "--"] ++ size] do
    eq (← claim w args).stdout "4\n"
  let r ← claim w ["run", "--cores", "1", "--", "echo", "--config", "x", "--wire", "9"]
  eq r.code 0; eq r.stdout "--config x --wire 9\n"
  farConfig t ["laptop"]
  for args in [["--config", t.d ++ "/.config/claim/config.toml", "op", "laptop"], ["op", "--wire", "4", "laptop"], ["op", "laptop", "--wire", "4"]] do
    let tw := ["try", "x", "1", "1024", "-", "t", "60", "who", "tool", "--config", "y", "--wire", "9"]
    let r ← claim w (args ++ tw)
    eq r.code 0; eq (splitlines (opText tw r.stdout)) ["claim-op 4", "ok 1 1024"]
    has (← ledgerAt [t.d, "far", "laptop", "claim", "ledger"]) " who tool --config y --wire 9\n"
    eq (← claim w ["op", "laptop", "drop", "x"]).code 0

/-- Every duration reads alike (a count with ms, s, m or h, a bare count being seconds, rounded up where seconds are meant),
and every size alike (a number with K, M or G, a bare one being G). -/
def test_claim_durations_and_sizes_read_alike (t : T) : IO Unit := do
  let w ← World.new t
  eq (← claim w ["take", "--id", "a", "--ttl", "90", "--est", "10m"]).code 0
  has ("\n".intercalate (← rows w "c")) "c a 2 2097152 t1000090 1000000 ~600 "
  eq (← claim w ["take", "--id", "b", "--ttl", "1500ms", "--est", "90"]).code 0
  has ("\n".intercalate (← rows w "c")) "c b 2 2097152 t1000002 1000000 ~90 "
  eq (← claim w ["renew", "a", "--ttl", "2"]).code 0
  has ("\n".intercalate (← rows w "c")) "c a 2 2097152 t1000002 "
  for (flag, v) in [("--ttl", "0"), ("--est", "0"), ("--mem", "0"), ("--poll", "0")] do
    eq (← claim w ["take", "--id", "z", flag, v]).code 2 s!"{flag} {v}"
  eq (← claim w ["wait", "nojob", "--poll", "0"]).code 2
  let r ← claim w ["take", "--id", "z", "--ttl", "5x"]
  eq r.code 2; has r.stderr "--ttl: not a duration (a count with ms, s, m or h; a bare count is seconds): 5x"
  eq (← claim w ["run", "--steady", "90", "--poll", "1", "--cores", "1", "--", "true"]).code 0
  eq (← claim w ["cap", "here", "--mem", "512M"]).code 0
  has (← claim w ["--json", "here"]).stdout "\"cap_mem_kb\":524288"
  eq (← claim w ["cap", "here", "--mem", "1.5"]).code 0
  has (← claim w ["--json", "here"]).stdout "\"cap_mem_kb\":1572864"
  let r ← claim w ["cap", "here", "--mem", "0"]
  eq r.code 2; has r.stderr "--mem: under 1K: 0"
  eq (← claim w ["cap", "here", "--mem", "all"]).code 0
  eq (← claim w ["reserve", "here", "1", "--mem", "512M"]).code 0
  has (← claim w ["--json", "here"]).stdout "\"reserve_mem_kb\":524288"
  eq (← claim w ["reserve", "here", "0", "--mem", "0"]).code 0
  has (← claim w ["--json", "here"]).stdout "\"reserve_mem_kb\":0"
  for x in ["a", "b"] do discard <| claim w ["drop", x]
  let r ← claim w ["drain", "here", "--deadline", "90", "--grace", "5", "--poll", "1", "--json"]
  eq r.code 0; has r.stdout "\"deadline\":1000090"

/-- `claim help NAME` prints that command's rows, and a command's usage error its rows' usage. -/
def test_claim_help_of_a_command_and_usage_errors (t : T) : IO Unit := do
  let w ← World.new t
  let r ← claim w ["help", "cap"]
  eq r.code 0; eq r.stdout "  claim cap <machine|here> [--cores N|all] [--mem SIZE|all]   the most that claims may take (all: no cap)\n"
  eq (← claim w ["help", "on"]).stdout (← claim w ["help", "off"]).stdout
  has (← claim w ["help", "on"]).stdout "claim off|on <machine|here>"
  eq ((← claim w ["help"]).stdout.splitOn "claim off|on").length 2
  has (← claim w ["help"]).stdout "|off|on|drain|draining|stop> <args…>"
  for (args, usage) in [(["wait"], "claim: usage: claim wait JOB[@M] [--poll D] [--json]\n"),
      (["drop", "a", "b"], "claim: usage: claim drop ID[@M]\n"), (["cap"], "claim: usage: claim cap <machine|here> [--cores N|all] [--mem SIZE|all]\n"),
      (["op", "here"], "claim: usage: claim op <machine|here> <try|drop|hold|unhold|held|renew|ls|cap|reserve|off|on|drain|draining|stop> <args…>\n"),
      (["run", "--cores", "1"], "claim: usage: claim run [--on M|any] [--claim ID[@M] [--keep] [--ttl D]] [--dir DIR] [--detach] [--cores N|all] [--mem SIZE] [--est D] [--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] [--json] -- <cmd…>\n")] do
    let r ← claim w args
    eq r.code 2 s!"{args}"; eq r.stderr usage

def tests : List Case := tests%

end Claims.Tests.Cli
