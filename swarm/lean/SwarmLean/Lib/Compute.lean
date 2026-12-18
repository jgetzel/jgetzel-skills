import Claims.Ledger
import SwarmLean.Sys
import SwarmLean.Lib.Json
import SwarmLean.Lib.Cost

/-! sw-compute.md: sized claims on a machine's cores and memory. The ledger, its script and the claim loop are the `claim` tool
(vendor/claim, `Claims`); this file sizes a job from the cmd-cost history and gives the tool swarm's `Proc`/`Sys`/`Clock`/`Env`. -/

namespace SwarmLean.Compute
open Lean (Json)

/-- With no history, what a job claims. -/
def DEFAULT_CORES : Int := 2
/-- ... and its memory (KiB): 2 GiB. -/
def DEFAULT_MEM_KB : Int := 2097152

/-- The tool's world, from swarm's classes: argv runs as `Proc.output` runs it. -/
def host {m : Type → Type} [Monad m] [Proc m] [Sys m] [Clock m] [Env m] : Claims.Host m where
  run argv := return (← Proc.output argv none []).map fun r => (Int.ofNat r.code.toNat, r.stdout)
  sleep ms := Sys.sleep ms
  err s := Env.err s
  out s := Env.out s
  now := Clock.now

/-- How many of the newest rows with a wall time `size` reads: a command that got lighter stops asking for an old peak
once that many lighter runs follow it (board #104). -/
def RECENT : Nat := 10

/-- What a job claims, from its history rows (wall_s, cpu_s, peak_kb, source) on any machine, newest first, of which it
reads the newest `RECENT` with a wall time: cores are the default or the largest `cpu_s / wall_s` rounded up over those
with a CPU reading (0 is none), whichever is more, so history only raises it; memory is their largest peak × 1.25; none
without a row that has a wall time. -/
def size (rows : List (Int × Int × Int × String)) : Option (Int × Int) :=
  let rs := (rows.filter (·.1 > 0)).take RECENT
  if rs.isEmpty then none else
  let cores := rs.foldl (fun a r => if r.2.1 > 0 then max a ((r.2.1 + r.1 - 1) / r.1) else a) DEFAULT_CORES
  let peak := rs.foldl (fun a r => max a r.2.2.1) 0
  some (cores, if peak ≤ 0 then DEFAULT_MEM_KB else (peak * 5 + 3) / 4)

/-- A request's expected wall time (s): the nearest-rank 90th percentile (the ⌈0.9 n⌉-th, 1-based, of the walls sorted
ascending) of the `run` rows with a wall time; none without such a row. With under 10 rows that is the largest. -/
def estimate (rows : List (Int × Int × Int × String)) : Option Int :=
  let w := (rows.filter fun r => r.2.2.2 == "run" && r.1 > 0).map (·.1) |>.mergeSort (· ≤ ·)
  if w.isEmpty then none else w[(9 * w.length + 9) / 10 - 1]?

/-- The newest cmd-cost rows (wall_s, cpu_s, peak_kb, source) of this repo's command `line`, from any machine, newest first: the window
(`Cost.WINDOW`) `size` and `estimate` read. -/
def history {m : Type → Type} [Monad m] [Env m] [Sys m] [Git m] (line : String) : m (List (Int × Int × Int × String)) := do
  if !(← Cost.exists?) then return []
  let some repo ← Cost.repoName | return []
  let rows := ((← Sys.sqlAt (← Cost.path) Cost.SCHEMA [("select wall_s,cpu_s,peak_kb,source from cmd where repo=? and key=? order by id desc limit ?",
    [.text repo, .text (Cost.key line), .int Cost.WINDOW])]).headD #[]).toList
  return rows.map fun r => (Cost.vi (r.getD 0 .null), Cost.vi (r.getD 1 .null), Cost.vi (r.getD 2 .null), Cost.vs (r.getD 3 .null))

end SwarmLean.Compute
