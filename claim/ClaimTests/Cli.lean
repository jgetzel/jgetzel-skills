import ClaimTests.Fake
import Claims.Cli

/-! `claim`'s command line, run in-process on a fake world (an idle 8-core, 16G machine at a fixed time; the real ledger
store, lock and jobs in the test's dir), and the built `claim` where a test needs the binary itself. -/

namespace Claims.Tests.Cli
open Claims Claims.Tests

/-- The `claim` next to claim-tests. -/
def bin : IO String := return ((← IO.appPath).parent.getD ".").toString ++ "/claim"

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

/-- A ledger op here, as another process would make it. -/
def op (w : World) (args : List String) : IO Ledger.Reply := runOp w.host args

/-- The `ls` lines of a kind (`c` or `q`). -/
def rows (w : World) (tag : String) : IO (List String) :=
  return (splitlines (← claim w ["op", "here", "ls"]).stdout).filter (·.startsWith (tag ++ " "))

/-- `claim run …` in the background: its world, whose `out` and `err` are its own, and its exit code to come. -/
def bgRun (w : World) (args : List String) (steady : Int := Config.defaultSteadyS) : IO (World × Task (Except IO.Error UInt32)) := do
  let w ← w.fresh
  let task ← IO.asTask (Claims.cli w.host (quick ("run" :: args) steady)) .dedicated
  return (w, task)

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
  eq r.code 0; eq ((splitlines r.stdout).headD "") "claim-op 3"; eq (words ((splitlines r.stdout).getD 1 "")).length 9
  has r.stdout "\nenforced "
  eq ((splitlines (← t.exec [← bin, "op", "here", "bogus"]).stdout).headD "") "claim-op 3"
  eq (← t.exec [← bin, "op", "here", "bogus"]).code 2
  eq (← t.exec [← bin, "op", "here", "off"]).code 0
  let r ← t.exec [← bin, "here"]
  eq ((splitlines r.stdout).headD "") "here: off"; has r.stdout "  claimed memory is "
  has (← readF [t.d, ".state", "claim", "ledger"]) "off 1"
  -- the default settings file is under XDG_CONFIG_HOME
  let r ← t.exec [← bin, "nowhere"]
  eq r.code 2; has r.stderr s!"no machine nowhere: {t.d}/.config/claim/config.toml does not exist"

def test_claim_show_and_op (t : T) : IO Unit := do
  let w ← World.new t
  has (← claim w []).stdout "here: 0 of 8 cores claimed (cap 8 of 8, 0.0 busy), 0.0 of 16.0G claimed (16.0G available)"
  eq ((splitlines (← claim w ["op", "here", "ls"]).stdout).take 2) ["claim-op 3", "8 0.00 16777216 16777216 8 16777216 0 0 0"]
  has (← claim w ["--json"]).stdout "\"ncpu\":8"
  has (← claim w ["--json"]).stdout "{\"v\":1,\"here\":{\"avail_kb\":16777216,\"busy\":0,"
  eq (← claim w ["op", "here", "bogus"]).code 2

def test_claim_cap_off_on (t : T) : IO Unit := do
  let w ← World.new t
  discard <| claim w ["cap", "here", "--cores", "3"]
  has (← claim w []).stdout "cap 3 of 8"
  discard <| claim w ["off", "here"]
  eq (splitlines (← claim w []).stdout) ["here: off", "  claimed memory is not enforced here (no systemd user scope): a reservation only"] "off, nothing claimed"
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
  has r.stdout s!"c {id} 3 1572864 p{(← IO.Process.getPID)}@"
  has r.stdout s!",p{job}@"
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
  has (← claim w ["run", "--est", "90", "--", "sh", "-c", s!"{shquote b} op here ls"]).stdout " ~90 "
  eq (← claim w ["run", "--est", "x", "--", "true"]).code 2

def test_claim_run_waits_while_the_ledger_is_full (t : T) : IO Unit := do
  let w ← World.new t
  has (← op w ["try", "hog", "8", "1024", "-", "t", "60", "w", "cmd"]).out "ok 8"
  let (r, task) ← bgRun w ["--cores", "2", "--", "echo", "ran"]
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
  let (r, task) ← bgRun w ["--cores", "all", "--", "echo", "alone"]
  until_ (saysErr r "waiting for room: here: whole machine waits on hpl-ci (4 cores, no estimate, ")
  discard <| op w ["drop", "ci"]
  eq (← ended task) 0
  eq (strip (← r.out.get)) "alone"
  -- 4 busy cores no claim explains
  w.sample.set { IDLE with busy := 400 }
  let (r, task) ← bgRun w ["--cores", "all", "--", "echo", "alone"]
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

def test_claim_reserve_and_the_one_machine_view (t : T) : IO Unit := do
  let w ← World.new t
  oneDeadMachine t
  eq (← claim w ["reserve", "here", "3", "--mem", "2"]).code 0
  let j ← claim w ["--json", "here"]
  has j.stdout "\"reserve_cores\":3"; has j.stdout "\"reserve_mem_kb\":2097152"; has j.stdout "\"limit_cores\":5"
  has j.stdout "{\"v\":1,\"here\":"; hasnt j.stdout "laptop"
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
  has (← readF [t.d, "far", "laptop", "claim", "ledger"]) "cap 3 -"
  has (← claim w ["laptop"]).stdout "laptop: 0 of 3 cores claimed (cap 3 of "
  has (← claim w ["--json"]).stdout "\"laptop\":{"
  eq (← claim w ["op", "laptop", "bogus"]).code 2
  eq (← claim w ["op", "laptop", "hold", "none", "t"]).code 3
  let odd := ["a b", "\"q\"", "$HOME", "it's", "*", "{cores}", ";", "\\", "`id`"]
  let r ← claim w (["op", "laptop", "try", "x", "1", "1024", "-", "t", "60", "who"] ++ odd)
  eq r.code 0; eq (splitlines r.stdout) ["claim-op 3", "ok 1 1024"]
  has (← readF [t.d, "far", "laptop", "claim", "ledger"]) (" who " ++ " ".intercalate odd ++ "\n")
  -- this machine's ledger is untouched
  has (← claim w ["here"]).stdout "cap 8 of 8"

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
  let new ← script t "new-claim" "echo claim-op 4\necho '8 0.00 16777216 16777216 8 16777216 0 0 0'\n"
  let other ← script t "not-claim" "echo hello\n"
  -- the binary itself, as a far side, sent wire 1
  let older ← script t "older-caller" s!"for a; do shift; [ \"$a\" = 3 ] && [ \"$prev\" = --wire ] && a=1; set -- \"$@\" \"$a\"; prev=$a; done\nexec {shquote b} \"$@\"\n"
  farConfig t ["laptop", "old", "new", "other", "older"]
    s!"[machine.old]\nremote = {old.quote}\n[machine.new]\nremote = {new.quote}\n[machine.other]\nremote = {other.quote}\n[machine.older]\nremote = {older.quote}\n"
  let r ← claim w ["cap", "old", "--cores", "1"]
  eq r.code 1; has r.stderr "old: claim there speaks claim-op 1, this claim speaks claim-op 3"
  let r ← claim w ["cap", "new", "--cores", "1"]
  eq r.code 1; has r.stderr "new: claim there speaks claim-op 4, this claim speaks claim-op 3"
  let r ← claim w ["op", "new", "ls"]
  eq r.code 1; eq r.stdout "claim-op 3\n"; has r.stderr "new: claim there speaks claim-op 4, this claim speaks claim-op 3"
  -- the far side refuses a wire it does not speak before it reads or writes its ledger
  let r ← claim w ["cap", "older", "--cores", "1"]
  eq r.code 1
  eq (← exists_ (t.d ++ "/far/older/claim/ledger")) false
  let r ← t.exec [b, "op", "here", "--wire", "1", "off"]
  eq r.code 2; eq r.stdout "claim-op 3\n"; has r.stderr "the caller speaks wire 1, this claim speaks wire 3"
  eq (← exists_ (t.d ++ "/.state/claim/ledger")) false
  eq (← t.exec [b, "op", "here", "--wire", "2", "off"]).code 2
  eq (← t.exec [b, "op", "here", "--wire", "3", "off"]).code 0
  has (← readF [t.d, ".state", "claim", "ledger"]) "off 1"
  let r ← claim w ["old", "new", "other", "laptop"]
  eq r.code 0
  has r.stdout "laptop: 0 of "
  has r.stdout "old: claim there speaks claim-op 1, this claim speaks claim-op 3"
  has r.stdout "new: claim there speaks claim-op 4, this claim speaks claim-op 3"
  has r.stdout "other: unreachable (no claim-op reply"
  let j ← claim w ["--json", "new", "other"]
  has j.stdout "\"new\":{\"state\":\"refused\""; has j.stdout "\"other\":{\"state\":\"unreachable\""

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
  has j.stdout "{\"v\":1,\"dead2\":{\"state\":\"unreachable\""; has j.stdout "\"here\":{"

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
  has (← readF [t.d, "far", "far-desk", "claim", "ledger"]) "cap 2 -"
  eq (← exists_ (t.d ++ "/far/desk")) false

def test_claim_run_all_is_exclusive_and_refuses_mem (t : T) : IO Unit := do
  let w ← World.new t
  eq (← claim w ["run", "--cores", "all", "--mem", "1", "--", "true"]).code 2
  let r ← claim w ["run", "--cores", "all", "--", "sh", "-c", "echo {cores} {mem}"]
  eq r.stdout "8 16384\n"
  -- held by a reservation: it waits, and runs when that is lifted
  discard <| claim w ["reserve", "here", "1"]
  let (r, task) ← bgRun w ["--cores", "all", "--", "echo", "alone"]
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
  eq r.code 0; has r.stdout "claim-op 3\n"; eq ((splitlines r.stdout).headD "") "1382"
  has r.stdout s!" 1 1415577 p{(← IO.Process.getPID)}@"
  has r.stderr "not 2.0G: unclaimed use leaves at most 1.5G with every claim ended"
  -- with 0.5G free there is nothing to lower it to
  availKb w 524288
  let r ← claim w ["run", "--cores", "1", "--", "echo", "ran"] (steady := 0)
  eq r.code 255; has r.stderr "under the 1.0G it could be lowered to"
  -- before the steady time: the wait line says what will happen and when
  availKb w 1572864
  let (r, task) ← bgRun w ["--cores", "1", "--", "echo", "ran"]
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
and answers `show` with the file `result` (else success). -/
def fakeSystemd (t : T) : IO Unit := do
  let d := shquote t.d
  discard <| script t "systemd-run" s!"printf '%s\\n' \"$@\" > {d}/systemd-run.args\nwhile [ \"$1\" != -- ]; do shift; done; shift\nexec \"$@\"\n"
  discard <| script t "ionice" s!"echo \"$@\" > {d}/ionice.args\nshift\nexec \"$@\"\n"
  discard <| script t "systemctl" s!"echo \"$@\" >> {d}/systemctl.log\ncase $2 in show) cat {d}/result 2>/dev/null || echo success;; esac\n"

/-- The job's argv as each offer of the machine and each setting make it: systemd-run outermost with the claimed memory as
MemoryMax, then ionice, then nice. -/
def test_claim_run_wraps_the_job_as_the_machine_allows (t : T) : IO Unit := do
  let w ← World.new t
  fakeSystemd t
  let pid ← IO.Process.getPID
  let job := ["sh", "-c", "echo {cores}"]
  let ran := ["sh", "-c", "echo 2"]
  let scope := ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=1073741824", "-p", "MemorySwapMax=0",
    s!"--unit=claim-sh-{pid}-1000000.scope", "--"]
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
  configure t "nice = false\nlimit = false\n"
  w.spawned.set []
  discard <| claim w (["run", "--cores", "2", "--mem", "1", "--"] ++ job)
  eq (← w.spawned.get) [ran]

/-- A job its scope stopped for memory says so with its claim's size and keeps its code; a failed scope is reset; a job
that exits 0 leaves systemctl alone. -/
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
  has r.stderr "claim: the job used more than its 1.0G claim and was stopped; claim more with --mem"
  eq (splitlines (← readF [t.d, "systemctl.log"])) [s!"--user show -p Result --value {unit}", s!"--user reset-failed {unit}"]
  put (t.d ++ "/result") "exit-code\n"
  put (t.d ++ "/systemctl.log") ""
  let r ← claim w ["run", "--mem", "1", "--", "sh", "-c", "exit 3"]
  eq r.code 3; hasnt r.stderr "claim more"
  eq (splitlines (← readF [t.d, "systemctl.log"])) [s!"--user show -p Result --value {unit}", s!"--user reset-failed {unit}"]
  eq (← rows w "c").length 0

/-- The show says whether claimed memory is enforced here, in text and JSON. -/
def test_claim_show_says_whether_memory_is_enforced_here (t : T) : IO Unit := do
  let w ← World.new t
  oneDeadMachine t
  w.caps.set { systemdRun := true, ionice := true }
  let r ← claim w []
  eq ((splitlines r.stdout).take 2).getLast? (some "  claimed memory is enforced here (a systemd scope per job)")
  hasnt ((splitlines r.stdout).drop 2 |> "\n".intercalate) "claimed memory"
  has (← claim w ["--json"]).stdout "\"limit_mem_kb\":16777216,\"mem_enforced\":true,\"ncpu\":8"
  hasnt (← claim w ["--json", "laptop"]).stdout "mem_enforced"
  w.caps.set { systemdRun := false, ionice := true }
  has (← claim w ["here"]).stdout "  claimed memory is not enforced here (no systemd user scope): a reservation only"
  has (← claim w ["--json"]).stdout "\"mem_enforced\":false"
  configure t "limit = false\n"
  w.caps.set { systemdRun := true, ionice := true }
  has (← claim w ["here"]).stdout "  claimed memory is not enforced (limit = false)"
  has (← claim w ["--json"]).stdout "\"mem_enforced\":false"

/-- A machine that answers `ls` says whether claimed memory is enforced on it, in text and JSON; one that does not say is null. -/
def test_claim_show_says_whether_memory_is_enforced_there (t : T) : IO Unit := do
  let w ← World.new t
  let ls := "echo claim-op 3\necho '8 0.00 16777216 16777216 8 16777216 0 0 0'\n"
  let on ← script t "far-on" (ls ++ "echo enforced scope\n")
  let noScope ← script t "far-no-scope" (ls ++ "echo enforced no-scope\n")
  let off ← script t "far-off" (ls ++ "echo enforced limit-off\n")
  let silent ← script t "far-silent" ls
  farConfig t ["scoped", "noscope", "unlimited", "silent"]
    s!"[machine.scoped]\nremote = {on.quote}\n[machine.noscope]\nremote = {noScope.quote}\n[machine.unlimited]\nremote = {off.quote}\n[machine.silent]\nremote = {silent.quote}\n"
  let r ← claim w ["scoped", "noscope", "unlimited", "silent"]
  has r.stdout "  claimed memory is enforced there (a systemd scope per job)"
  has r.stdout "  claimed memory is not enforced there (no systemd user scope): a reservation only"
  has r.stdout "  claimed memory is not enforced (limit = false)"
  eq ((splitlines r.stdout).filter (·.startsWith "  claimed memory")).length 3
  let j := (← claim w ["--json", "scoped", "noscope", "unlimited", "silent"]).stdout
  has j "\"scoped\":{"; has j "\"limit_mem_kb\":16777216,\"mem_enforced\":true,\"ncpu\":8"
  has j "\"mem_enforced\":false"
  has j "\"mem_enforced\":null"

def tests : List Case := [
  ("test_claim_help_and_op_from_the_binary", test_claim_help_and_op_from_the_binary),
  ("test_claim_show_and_op", test_claim_show_and_op),
  ("test_claim_show_says_whether_memory_is_enforced_there", test_claim_show_says_whether_memory_is_enforced_there),
  ("test_claim_cap_off_on", test_claim_cap_off_on),
  ("test_claim_run_holds_the_claim_while_it_runs", test_claim_run_holds_the_claim_while_it_runs),
  ("test_claim_run_exits_with_the_commands_code", test_claim_run_exits_with_the_commands_code),
  ("test_claim_run_a_missing_command_is_127", test_claim_run_a_missing_command_is_127),
  ("test_claim_run_nothing_fits_is_255", test_claim_run_nothing_fits_is_255),
  ("test_claim_run_at_the_lowest_priority_and_with_its_claim", test_claim_run_at_the_lowest_priority_and_with_its_claim),
  ("test_claim_run_est_is_in_the_claim_line", test_claim_run_est_is_in_the_claim_line),
  ("test_claim_run_waits_while_the_ledger_is_full", test_claim_run_waits_while_the_ledger_is_full),
  ("test_claim_run_wait_line_names_what_the_head_waits_on", test_claim_run_wait_line_names_what_the_head_waits_on),
  ("test_claim_run_a_failed_reading_is_asked_again", test_claim_run_a_failed_reading_is_asked_again),
  ("test_claim_reserve_and_the_one_machine_view", test_claim_reserve_and_the_one_machine_view),
  ("test_claim_ops_on_another_machine_run_claim_there", test_claim_ops_on_another_machine_run_claim_there),
  ("test_claim_an_unknown_machine", test_claim_an_unknown_machine),
  ("test_claim_a_different_protocol_version_is_refused", test_claim_a_different_protocol_version_is_refused),
  ("test_claim_show_asks_every_machine_at_once", test_claim_show_asks_every_machine_at_once),
  ("test_claim_settings_through_the_command_line", test_claim_settings_through_the_command_line),
  ("test_claim_run_all_is_exclusive_and_refuses_mem", test_claim_run_all_is_exclusive_and_refuses_mem),
  ("test_claim_run_short_of_memory_by_unclaimed_use", test_claim_run_short_of_memory_by_unclaimed_use),
  ("test_claim_run_defaulted_cores_over_the_cap_are_lowered", test_claim_run_defaulted_cores_over_the_cap_are_lowered),
  ("test_claim_run_sets_no_variables", test_claim_run_sets_no_variables),
  ("test_claim_run_wraps_the_job_as_the_machine_allows", test_claim_run_wraps_the_job_as_the_machine_allows),
  ("test_claim_run_reports_an_oom_kill_and_resets_the_scope", test_claim_run_reports_an_oom_kill_and_resets_the_scope),
  ("test_claim_show_says_whether_memory_is_enforced_here", test_claim_show_says_whether_memory_is_enforced_here)]

end Claims.Tests.Cli
