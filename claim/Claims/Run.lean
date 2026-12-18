import Claims.Request
import Claims.RemoteJob

/-! `claim run`: a command under a claim, which `claim run` and the job both hold; detached, under `claim supervise`; or on
another machine, run detached there and followed from here. -/

namespace Claims

/-- The claim here that one of this process's ancestors holds, joined: this process holds it too. Its id, cores and memory. -/
def nestedIn (h : Host IO) (pid : Nat) : IO (Option (String × Int × Int)) := do
  let anc ← h.ancestors
  if anc.isEmpty then return none
  let r ← callReply h Via.hereOnly none ("held" :: anc.map toString)
  let [id, c, m] := words r.out | return none
  let (some c, some m) := (parseInt c, parseInt m) | return none
  let j ← callReply h Via.hereOnly none ["hold", id, toString pid]
  return if j.code == 0 then some (id, c, m) else none

/-- Runs `job` under the claim `g` here, in `dir`, wrapped as the settings and the machine allow (`scope` false: no memory
scope of its own), the job a holder of the claim once it runs: its exit code, with a line for a job its scope stopped for
memory. -/
def runJob (h : Host IO) (s : Config.Settings) (caps : Wrap.Caps) (g : Wrap.Grant) (job : List String) (scope : Bool)
    (dir : String) : IO UInt32 := do
  let w := Wrap.wrap caps { s with limit := s.limit && scope } g job
  let rc ← h.spawn { argv := w.argv, cwd := some dir,
                     started := fun p => discard <| callReply h Via.hereOnly none ["hold", g.id, toString p] }
  if let some u := w.unit then Wrap.endScope h.run h.err u g rc
  return rc

/-- Starts `job` under the claim `g` here, in `dir`, detached, as a job of its own (`Jobs.create`): a supervisor
(`claim supervise`) in its own session holds the claim, runs the job with its output in the job's `log`, ends its part in the
claim as `leave` does and then writes the job's exit code to `rc`, so a job `wait` saw end has left its claim. Its pid and
start time are in `pid` before this returns. The job's id. -/
def detachJob (h : Host IO) (s : Config.Settings) (caps : Wrap.Caps) (g : Wrap.Grant) (job : List String) (scope : Bool)
    (dir : String) (keep : Bool) (ttl : Int) : ExceptT UInt32 IO String := do
  let jid ← (Jobs.create h.dir g.id job : IO _)
  let d := Jobs.dir h.dir jid
  let w := Wrap.wrap caps { s with limit := s.limit && scope } g job
  let argv := h.self ++ ["supervise", "--id", g.id, "--job", jid, "--mem", toString g.memKib, "--ttl", toString ttl] ++
    (w.unit.elim [] fun u => ["--unit", u]) ++ (if keep then ["--keep"] else []) ++
    ["--", "sh", "-c", "exec \"$@\" >>\"$0\" 2>&1", d ++ "/log"] ++ w.argv
  let some sp ← (h.detach argv dir : IO _) | do
    Jobs.remove h.dir jid
    die h "the job's supervisor did not start"
  discard <| (callReply h Via.hereOnly none ["hold", g.id, toString sp] : IO _)
  let st := ((← h.procs.table [sp]).bind (·.lookup sp)).getD "-"
  Jobs.supervised h.dir jid sp st
  return jid

/-- Ends this process's part in claim `id` here, which it holds: when no other process holds it, it is dropped, or with
`keep` timed for `ttl` seconds from now, in the same step that takes this holder off (a claim the drain stopped is dropped). Whether the claim was stopped by the drain. -/
def leave (h : Host IO) (id : String) (pid : Nat) (keep : Bool) (ttl : Int) : IO Bool := do
  let r ← callReply h Via.hereOnly none (["unhold", id, toString pid] ++ if keep then [toString ttl] else [])
  if r.code != 0 then return false
  let [live, stopped] := words r.out | return false
  if live == "0" && (!keep || stopped == "1") then release h Via.hereOnly none id
  return stopped == "1"

/-- What `run --detach` prints of the job it started under claim `claim`: its id (`JOB@M` on another machine), or its JSON. -/
def detached (json : Bool) (mach : Option String) (claim job : String) : String :=
  if json then
    (Json.doc [("machine", .str (nameOf mach)), ("claim", .str claim), ("job", .str job)]).compress
  else match mach with
    | some m => s!"{job}@{m}"
    | none => job

/-- Runs `cmd` on `m` under its claim `id`: `claim run --claim id --dir dir --detach` there, which answers the job's id, then,
unless `--detach`, its log followed and its exit code. A claim that this run `took` is dropped when the job does not start. -/
def remoteRun (h : Host IO) (r : Request) (fl : Args.Flags) (m id : String) (cmd : List String) (dir : String)
    (took : Bool) : ExceptT UInt32 IO UInt32 := do
  let there ← orDie h (r.f.there r.o m)
  let pass := (if fl.has "--no-nice" then ["--no-nice"] else []) ++ (if fl.has "--no-limit" then ["--no-limit"] else []) ++
    (if fl.has "--keep" then ["--keep", "--ttl", s!"{r.ttl}s"] else [])
  let started ← (h.run (there (["run", "--wire", toString PROTOCOL, "--claim", id, "--dir", dir, "--detach"] ++ pass ++
    ["--"] ++ cmd)) : IO _)
  let jid := started.bind fun (c, out) => if c == 0 && Ledger.okId (strip out) then some (strip out) else none
  let some jid := jid | do
    if took then (release h (r.f.via r.o) (some m) id : IO Unit)
    h.err s!"claim: {m}: the job did not start"
    throw ((started.bind fun (c, _) => [NOT_FOUND, NOT_RUN].find? (·.toNat == c)).getD 1)
  if fl.has "--detach" then
    h.out (detached (fl.has "--json") (some m) id jid)
    return 0
  relayLog h there m jid true r.s.pollMs.toNat
  return ← (ended h s!"{jid}@{m}" (← remoteWait h there m jid r.s.pollMs.toNat) false : IO _)

/-- `claim run [--on M|any] [--claim ID[@M]] [--keep] [--ttl D] [--dir D] [--detach] [--cores N|all] [--mem SIZE] [--est S]
[--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] [--config FILE] -- cmd…`. With `--claim`, the command runs
under that claim, which this process and the job then hold; inside a claim an ancestor holds here, it runs in that one.
Either way it neither claims nor waits, and drops the claim at the end only when no other process holds it (`--keep`:
times it for `--ttl`). On another machine the command runs detached there and is followed from here. -/
def runCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (opts, cmd) := (args.takeWhile (· != "--"), (args.dropWhile (· != "--")).drop 1)
  let usage := "usage: claim run [--on M|any] [--claim ID[@M]] [--keep] [--ttl D] [--dir D] [--detach] [--cores N|all] [--mem SIZE] [--est S] [--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] [--json] [--config FILE] -- <cmd…>"
  if cmd.isEmpty then bad h usage
  let (pos, fl) ← orBad h (Args.parse (sizeFlags ++ ["--claim", "--dir"]) ["--no-nice", "--no-limit", "--keep", "--detach", "--json"]
    opts ([], []))
  wireCheck h fl
  if let p :: _ := pos then bad h s!"unexpected {p} before --"
  if fl.has "--keep" && !fl.has "--claim" then bad h "--keep: only with --claim"
  if fl.has "--json" && !fl.has "--detach" then bad h "--json: only with --detach (otherwise the job's own output is what is printed)"
  if fl.has "--claim" && (fl.has "--on" || fl.has "--cores" || fl.has "--mem" || fl.has "--est") then
    bad h "--claim: the claim's own size and machine; no --on, --cores, --mem or --est"
  let r ← request h fl
  let cands ← orDie h (r.f.candidates (fl.get "--on"))
  let claimRef ← match fl.get "--claim" with
    | some x => do pure (some (← orBad h (r.f.ref x)))
    | none => pure none
  let remote := cands.all (·.isSome) || claimRef.any (·.2.isSome)
  let dir ← match fl.get "--dir" with
    | some d =>
      if remote || cands.length > 1 || (← System.FilePath.isDir d) then pure d
      else die h s!"{d}: no such directory here; name the job's directory with --dir"
    | none => h.cwd
  let notFound (w : String) : ExceptT UInt32 IO Unit := do
    unless ← h.found w do h.err s!"claim: {w}: command not found"; throw NOT_FOUND
  let word := cmd.headD ""
  unless remote || word.contains '{' do notFound word
  let caps ← h.caps
  let pid := (← IO.Process.getPID).toNat
  let detach := fl.has "--detach"
  let under (id : String) (c m : Int) (others : Bool) (keep : Bool) : ExceptT UInt32 IO UInt32 := do
    unless ← System.FilePath.isDir dir do
      discard (leave h id pid keep r.ttl : IO Bool)
      die h s!"{dir}: no such directory here; name the job's directory with --dir"
    let g : Wrap.Grant := { cores := c, memKib := m, id }
    let job := Wrap.substArgv g cmd
    if word.contains '{' then
      try notFound (job.headD "") catch e => do discard (leave h id pid keep r.ttl : IO Bool); throw e
    if detach then
      let jid ← try detachJob h r.s caps g job (!others) dir keep r.ttl
        catch e => do discard (leave h id pid keep r.ttl : IO Bool); throw e
      discard (leave h id pid keep r.ttl : IO Bool)
      h.out (detached (fl.has "--json") none id jid)
      return 0
    let rc ← (runJob h r.s caps g job (!others) dir : IO _)
    if ← (leave h id pid keep r.ttl : IO Bool) then
      h.err "claim: the job was stopped: this machine was drained"
      return DRAINED
    return rc
  if let some (id, mach) := claimRef then
    if let some m := mach then return ← remoteRun h r fl m id cmd dir false
    let j ← (callReply h Via.hereOnly none ["hold", id, toString pid] : IO _)
    if j.code == 3 then
      h.err s!"claim: no claim {id} here (it ended, or its time ran out)"
      return NOT_RUN
    if j.code != 0 then die h (if j.err.isEmpty then s!"hold {id} failed" else j.err)
    let [some c, some m, some o] := (words j.out).map parseInt | die h s!"hold {id}: {j.out.quote}"
    return ← under id c m (o != 0) (fl.has "--keep")
  if cands == [none] then
    if let some (id, c, m) ← (nestedIn h pid : IO _) then return ← under id c m true false
  let who := fl.get "--who" |>.getD (((cmd.headD "job").splitOn "/").getLastD "job")
  let id := newId who pid (← h.now)
  let ask := r.ask cands id who (" ".intercalate cmd) pid none
  let some (chosen, got, gotMem) ← (acquire h ask : IO _) | return NOT_RUN
  if let some m := chosen then return ← remoteRun h r fl m id cmd dir true
  under id got gotMem false false

/-- `claim supervise --id CLAIM --job JOB --mem KIB --ttl S [--unit U] [--keep] -- argv…`: a detached job's supervisor (`detachJob`). -/
def superviseCmd (h : Host IO) (args : List String) : ExceptT UInt32 IO UInt32 := do
  let (opts, argv) := (args.takeWhile (· != "--"), (args.dropWhile (· != "--")).drop 1)
  let (_, fl) ← orBad h (Args.parse ["--id", "--job", "--mem", "--ttl", "--unit"] ["--keep"] opts ([], []))
  let some id := fl.get "--id" | bad h "supervise: no --id"
  let some job := fl.get "--job" | bad h "supervise: no --job"
  let mem ← orBad h (Args.count0 "--mem" ((fl.get "--mem").getD "0"))
  let ttl ← orBad h (Args.count "--ttl" ((fl.get "--ttl").getD (toString Ledger.TIMED)))
  let note := Jobs.note h.dir job
  let h := { h with err := note }
  let pid := (← IO.Process.getPID).toNat
  let rc : UInt32 ← (h.spawn { argv, cwd := none, started := fun p => discard <| callReply h Via.hereOnly none ["hold", id, toString p] } : IO UInt32)
  if let some u := fl.get "--unit" then (Wrap.endScope h.run note u { cores := 0, memKib := mem, id } rc : IO Unit)
  let drained ← (leave h id pid (fl.has "--keep") ttl : IO Bool)
  Jobs.finish h.dir job (if drained then DRAINED else rc).toNat drained
  return 0

end Claims
