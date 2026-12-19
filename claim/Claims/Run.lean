import Claims.Request
import Claims.RemoteJob

/-! `claim run`: a command under a claim, which `claim run` and the job both hold; detached, under `claim supervise`; or on
another machine, run detached there and followed from here. -/

namespace Claims

/-- The claim here that one of this process's ancestors holds, joined: this process holds it too. Its id, cores and memory. -/
def nestedIn (h : Host IO) (pid : Nat) : IO (Option (String × Int × Int)) := do
  let anc ← h.ancestors
  if anc.isEmpty then return none
  let .held (some (id, c, m)) := (← callReply h Via.hereOnly none ("held" :: anc.map toString)).out | return none
  let j ← callReply h Via.hereOnly none ["hold", id, toString pid]
  return if j.code == 0 then some (id, c, m) else none

/-- The argv that runs a scoped job inside its scope, before the job's own words (`claim peak`): the job a holder of the claim
`g` too, and once it has ended, the scope's peak memory written to `file` and its CPU use to `cpu`. -/
def peakArgv (h : Host IO) (g : Wrap.Grant) (file cpu : String) : List String :=
  h.self ++ ["peak", "--id", g.id, "--to", file, "--cpu", cpu, "--"]

/-- Removes a file; its absence is no error. -/
def removeFile (p : String) : IO Unit := do
  try IO.FS.removeFile p catch _ => pure ()

/-- Runs `job` under the claim `g` here, in `dir`, wrapped as the settings and the machine allow (`scope` false: no memory
scope of its own), the job a holder of the claim once it runs: its exit code, with a line for a job its scope stopped for
memory, else a line with the scope's peak memory and CPU use. -/
def runJob (h : Host IO) (s : Config.Settings) (caps : Wrap.Caps) (g : Wrap.Grant) (job : List String) (scope : Bool)
    (dir : String) : IO UInt32 := do
  let peak := s!"{h.dir}/{Wrap.unitName g.id}.peak"
  let cpu := s!"{h.dir}/{Wrap.unitName g.id}.cpu"
  let w := Wrap.wrap caps { s with limit := s.limit && scope } g (peakArgv h g peak cpu) job
  if w.unit.isSome then
    removeFile peak
    removeFile cpu
  let rc ← h.spawn { argv := w.argv, cwd := some dir,
                     started := fun p => discard <| callReply h Via.hereOnly none ["hold", g.id, toString p] }
  if let some u := w.unit then
    let kb ← Jobs.readInt peak
    let used ← Jobs.readCpu cpu
    removeFile peak
    removeFile cpu
    discard <| Wrap.endScope h.run h.sleep h.err h.err u g rc kb used
  return rc

/-- Starts `job` under the claim `g` here, in `dir`, detached, as a job of its own (`Jobs.create`): a supervisor
(`claim supervise`) in its own session holds the claim, runs the job with its output in the job's `log`, ends its part in the
claim as `leave` does and then writes the job's exit code to `rc`, so a job `wait` saw end has left its claim. Its pid and
start time are in `pid` before this returns. The job's id. -/
def detachJob (h : Host IO) (s : Config.Settings) (caps : Wrap.Caps) (g : Wrap.Grant) (job : List String) (scope : Bool)
    (dir : String) (keep : Bool) (ttl : Int) : ExceptT UInt32 IO String := do
  let jid ← (Jobs.create h.dir g.id g.cores g.memKib job : IO _)
  let d := Jobs.dir h.dir jid
  let w := Wrap.wrap caps { s with limit := s.limit && scope } g (peakArgv h g (d ++ "/peak") (d ++ "/cpu")) job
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

/-- Ends process `pid`'s part in claim `id` on `mach` (here by default): when no other running process holds it, it is
dropped, or with `keep` timed for `ttl` seconds from now, in the same step that takes this holder off (a claim the drain
stopped is dropped). Whether the claim was stopped by the drain. From another machine, `pid` is 0, which no process there
has: the claim ends only when no running process there holds it. -/
def leave (h : Host IO) (id : String) (pid : Nat) (keep : Bool) (ttl : Int) (via : Via := Via.hereOnly)
    (mach : Option String := none) : IO Bool := do
  let .unhold live stopped := (← callReply h via mach (["unhold", id, toString pid] ++ if keep then [toString ttl] else [])).out
    | return false
  if live == 0 && (!keep || stopped) then release h via mach id
  return stopped

/-- What `run --detach` prints of the job it started under claim `claim`: its id (`JOB@M` on another machine), or its JSON. -/
def detached (json : Bool) (mach : Option String) (claim job : String) : String :=
  if json then
    (Json.doc [("machine", .str (nameOf mach)), ("claim", .str claim), ("job", .str job)]).compress
  else match mach with
    | some m => s!"{job}@{m}"
    | none => job

/-- Runs `cmd` on `m` under its claim `id`: `claim run --claim id --dir dir --detach` there, which answers the job's id, then,
unless `--detach`, its log followed, its exit code, and its peak memory and CPU use where they are written down there. What
the far side says on stderr is said here after the machine's name. When the job does not start, the claim ends there unless
`--keep`: the far side's `run --claim` ends it once it holds it, and this side ends it too, for a far side that refused
before it held it, unless a running process there holds it. -/
def remoteRun (h : Host IO) (r : Request) (fl : Args.Flags) (m id : String) (cmd : List String) (dir : String) :
    ExceptT UInt32 IO UInt32 := do
  let there ← orDie h (r.f.there r.o m)
  let pass := (if fl.has "--no-nice" then ["--no-nice"] else []) ++ (if fl.has "--no-limit" then ["--no-limit"] else []) ++
    (if fl.has "--keep" then ["--keep", "--ttl", s!"{r.ttl}s"] else [])
  let (started, said) ← (farRun h there m (["run", "--wire", toString PROTOCOL, "--claim", id, "--dir", dir, "--detach"] ++
    pass ++ ["--"] ++ cmd) : IO _)
  for l in said do h.err l
  let jid := started.bind fun (c, out) => if c == 0 && Ledger.okId (strip out) then some (strip out) else none
  let some jid := jid | do
    unless fl.has "--keep" do discard (leave h id 0 false 0 (r.f.via r.o) (some m) : IO Bool)
    if said.isEmpty then h.err s!"claim: {m}: the job did not start"
    throw ((started.bind fun (c, _) => [NOT_FOUND, NOT_RUN].find? (·.toNat == c)).getD 1)
  if fl.has "--detach" then
    h.out (detached (fl.has "--json") (some m) id jid)
    return 0
  relayLog h there m jid true r.s.pollMs.toNat
  return ← (ended h s!"{jid}@{m}" (← remoteWait h there m jid r.s.pollMs.toNat) false : IO _)

/-- `claim run [--on M|any] [--claim ID[@M]] [--keep] [--ttl D] [--dir DIR] [--detach] [--cores N|all] [--mem SIZE] [--est D]
[--who NAME] [--poll D] [--steady D] [--no-nice] [--no-limit] -- cmd…`. With `--claim`, the command runs
under that claim, which this process and the job then hold; inside a claim an ancestor holds here, it runs in that one.
Either way it neither claims nor waits. A claim given with `--claim` is held first, then ends when `claim run` ends, whether
the job started or not: dropped when no other process holds it (`--keep`: timed for `--ttl`). Without one, a directory or
command that is not there is refused before anything is claimed. On another machine the command runs detached there and is
followed from here. -/
def runCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let (fl, cmd) := (i.flags, i.tail)
  if cmd.isEmpty then bad h i.usage
  if let p :: _ := i.pos then bad h s!"unexpected {p} before --"
  if fl.has "--keep" && !fl.has "--claim" then bad h "--keep: only with --claim"
  if fl.has "--json" && !fl.has "--detach" then bad h "--json: only with --detach (otherwise the job's own output is what is printed)"
  if fl.has "--claim" && (fl.has "--on" || fl.has "--cores" || fl.has "--mem" || fl.has "--est") then
    bad h "--claim: the claim's own size and machine; no --on, --cores, --mem or --est"
  let r ← request h i
  let cands ← orDie h (r.f.candidates (fl.get "--on"))
  let claimRef ← match fl.get "--claim" with
    | some x => do pure (some (← orBad h (r.f.ref x)))
    | none => pure none
  let remote := cands.all (·.isSome) || claimRef.any (·.2.isSome)
  let given := claimRef.any (·.2.isNone)
  let dir ← match fl.get "--dir" with
    | some d =>
      if remote || given || cands.length > 1 || (← System.FilePath.isDir d) then pure d
      else die h s!"no such directory {d}; name the job's directory with --dir"
    | none => h.cwd
  let notFound (w : String) : ExceptT UInt32 IO Unit := do
    unless ← h.found w do h.err s!"claim: {w}: command not found"; throw NOT_FOUND
  let word := cmd.headD ""
  unless remote || given || word.contains '{' do notFound word
  let caps ← h.caps
  let pid := (← IO.Process.getPID).toNat
  let detach := fl.has "--detach"
  let under (id : String) (c m : Int) (others : Bool) (keep : Bool) : ExceptT UInt32 IO UInt32 := do
    unless ← System.FilePath.isDir dir do
      discard (leave h id pid keep r.ttl : IO Bool)
      die h s!"no such directory {dir}; name the job's directory with --dir"
    let g : Wrap.Grant := { cores := c, memKib := m, id }
    let job := Wrap.substArgv g cmd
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
    if let some m := mach then return ← remoteRun h r fl m id cmd dir
    let j ← (callReply h Via.hereOnly none ["hold", id, toString pid] : IO _)
    if j.code == 3 then
      h.err s!"claim: no claim {id} (it ended, or its time ran out)"
      return NOT_RUN
    if j.code != 0 then die h (if j.err.isEmpty then s!"hold {id} failed" else j.err)
    let .hold c m o := j.out | die h s!"hold {id}: no answer"
    return ← under id c m (o != 0) (fl.has "--keep")
  if cands == [none] then
    if let some (id, c, m) ← (nestedIn h pid : IO _) then return ← under id c m true false
  let who := fl.get "--who" |>.getD (((cmd.headD "job").splitOn "/").getLastD "job")
  let id := newId who pid (← h.now)
  let ask := r.ask cands id who (" ".intercalate cmd) pid none
  let some (chosen, got, gotMem) ← (acquire h ask : IO _) | return NOT_RUN
  if let some m := chosen then return ← remoteRun h r fl m id cmd dir
  under id got gotMem false false

/-- `claim supervise --id CLAIM --job JOB --mem KIB --ttl S [--unit U] [--keep] -- argv…`: a detached job's supervisor (`detachJob`). -/
def superviseCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let (fl, argv) := (i.flags, i.tail)
  let some id := fl.get "--id" | bad h "supervise: no --id"
  let some job := fl.get "--job" | bad h "supervise: no --job"
  let mem ← orBad h (Args.count0 "--mem" ((fl.get "--mem").getD "0"))
  let ttl := (← orBad h (fl.opt "--ttl" Args.duration)).getD Ledger.TIMED
  let note := Jobs.note h.dir job
  let h := { h with err := note }
  let pid := (← IO.Process.getPID).toNat
  let rc : UInt32 ← (h.spawn { argv, cwd := none, started := fun p => discard <| callReply h Via.hereOnly none ["hold", id, toString p] } : IO UInt32)
  if let some u := fl.get "--unit" then
    let (_, written) ← (Jobs.memory h.dir job : IO _)
    let peak ← (Wrap.endScope h.run h.sleep note (fun _ => pure ()) u { cores := 0, memKib := mem, id } rc written none : IO _)
    if written.isNone then
      if let some kb := peak then (Jobs.writeWhole (Jobs.dir h.dir job ++ "/peak") s!"{kb}\n" : IO Unit)
  let drained ← (leave h id pid (fl.has "--keep") ttl : IO Bool)
  Jobs.finish h.dir job (if drained then DRAINED else rc).toNat drained
  return 0

/-- `claim peak --id CLAIM --to FILE [--cpu FILE] -- argv…`: a scoped job's first process inside its scope (`peakArgv`). Runs
argv, which holds claim CLAIM too once it runs, as `claim run` runs a job; once it has ended, writes the scope's peak memory
(KiB) to the `--to` file and the scope's `cpu.stat` after the job's `wall_usec` to the `--cpu` file (`Wrap.Cpu.parse`);
exits with argv's code. -/
def peakCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let some id := i.flags.get "--id" | bad h "peak: no --id"
  let some file := i.flags.get "--to" | bad h "peak: no --to"
  let ran ← IO.mkRef false
  let start ← IO.monoNanosNow
  let rc ← (h.spawn { argv := i.tail, cwd := none, started := fun p => do
    ran.set true
    discard <| callReply h Via.hereOnly none ["hold", id, toString p] } : IO UInt32)
  let wall := ((← IO.monoNanosNow) - start) / 1000
  if ← ran.get then
    let write (p text : String) : IO Unit := try IO.FS.writeFile p text catch _ => pure ()
    if let some kb ← (h.peak (Wrap.unitName id) : IO _) then write file s!"{kb}\n"
    if let some c := i.flags.get "--cpu" then
      if let some st ← (h.cpu (Wrap.unitName id) : IO _) then write c (s!"wall_usec {wall}\n" ++ st)
  return rc

end Claims
