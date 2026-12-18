import Claims.Text

/-! A machine's reading (cores, busy cores, memory) and the process table, read from the text Linux's /proc and macOS's
`sysctl`, `ps` and `vm_stat` print. Pure: `Claims.System` does the reading. -/

namespace Claims

/-- What a machine has now: `busy` in hundredths of a core, memory in KiB. -/
structure Sample where
  ncpu : Int
  busy : Int
  total_kb : Int
  avail_kb : Int
  deriving BEq, Repr

namespace Sample

/-- The `cpuN` lines of /proc/stat. -/
def statCpus (stat : String) : Int :=
  ((splitlines stat).filter fun l => l.startsWith "cpu" && (l.toList.drop 3).head?.any Char.isDigit).length

/-- The first line of /proc/stat as (total, idle) jiffies: the first seven counters, and idle plus iowait. -/
def statTimes (line : String) : Option (Int × Int) :=
  match words line with
  | "cpu" :: u :: n :: s :: i :: w :: q :: sq :: _ => do
    let xs ← [u, n, s, i, w, q, sq].mapM parseInt
    return (xs.sum, (← parseInt i) + (← parseInt w))
  | _ => none

/-- Busy cores between two first lines of /proc/stat, in hundredths: `ncpu * Δnon-idle / Δtotal`, rounded. -/
def busyOf (ncpu : Int) (a b : String) : Option Int := do
  let (t1, i1) ← statTimes a
  let (t2, i2) ← statTimes b
  let dt := t2 - t1
  if dt ≤ 0 then return 0
  let x := max 0 (100 * ncpu * (dt - (i2 - i1)))
  return (2 * x + dt) / (2 * dt)

/-- MemTotal and MemAvailable (KiB) of /proc/meminfo. -/
def meminfo (s : String) : Option (Int × Int) := do
  let field (k : String) : Option Int := (splitlines s).findSome? fun l => match words l with
    | k' :: v :: _ => if k' == k then parseInt v else none
    | _ => none
  return (← field "MemTotal:", ← field "MemAvailable:")

/-- Linux: two reads of /proc/stat half a second apart, and /proc/meminfo. -/
def linux (stat1 stat2 mem : String) : Except String Sample := do
  let ncpu := statCpus stat1
  if ncpu < 1 then throw "no cpu lines in /proc/stat"
  let some busy := busyOf ncpu ((splitlines stat1).headD "") ((splitlines stat2).headD "") | throw "unreadable /proc/stat"
  let some (total_kb, avail_kb) := meminfo mem | throw "no MemTotal or MemAvailable in /proc/meminfo"
  return { ncpu, busy, total_kb, avail_kb }

/-- Available KiB from macOS `vm_stat`: free + inactive + speculative + purgeable pages. -/
def vmAvail (vm : String) : Option Int := do
  let ls := splitlines vm
  let ps ← ls.findSome? fun l => if (l.splitOn "page size of").length > 1 then (words l).findSome? parseInt else none
  let pages := ls.filterMap fun l => match l.splitOn ":" with
    | [k, v] => if ["Pages free", "Pages inactive", "Pages speculative", "Pages purgeable"].contains k then parseInt (v.replace "." "") else none
    | _ => none
  return pages.sum * ps / 1024

/-- Busy cores in hundredths from `ps -A -o %cpu` (a header line, then a percentage per process). -/
def psBusy (out : String) : Option Int := do
  let xs ← (((splitlines out).drop 1).filter fun l => !(strip l).isEmpty).mapM fun l => parseFloat (strip l)
  return (xs.foldl (· + ·) 0).round.toInt64.toInt

/-- macOS: `sysctl -n hw.ncpu`, `sysctl -n hw.memsize`, `ps -A -o %cpu` and `vm_stat`. -/
def darwin (ncpu memsize ps vm : String) : Except String Sample := do
  let some n := parseInt ncpu | throw "unreadable hw.ncpu"
  let some ms := parseInt memsize | throw "unreadable hw.memsize"
  let some busy := psBusy ps | throw "unreadable ps -A -o %cpu"
  let some avail_kb := vmAvail vm | throw "unreadable vm_stat"
  if n < 1 then throw "hw.ncpu is not positive"
  return { ncpu := n, busy, total_kb := ms / 1024, avail_kb }

/-- A process's start time from its /proc/<pid>/stat (field 22, counted after the command name, which may hold spaces and
parentheses); none for a zombie, which has ended. -/
def statStart (stat : String) : Option String :=
  let w := words ((stat.splitOn ")").getLast?.getD "")
  if w.head? == some "Z" then none else (w.drop 19).head?

/-- A process's parent from its /proc/<pid>/stat (field 4, counted after the command name). -/
def statPpid (stat : String) : Option Nat :=
  (words ((stat.splitOn ")").getLast?.getD "")).getD 1 "" |>.toNat?

/-- A process's group from its /proc/<pid>/stat (field 5, counted after the command name). -/
def statPgrp (stat : String) : Option Nat :=
  (words ((stat.splitOn ")").getLast?.getD "")).getD 2 "" |>.toNat?

/-- `ps -o pid=,ppid=`'s lines as pid and parent. -/
def psParents (out : String) : List (Nat × Nat) :=
  (splitlines out).filterMap fun l => match words l with
    | [p, q] => do pure (← p.toNat?, ← q.toNat?)
    | _ => none

/-- `ps -o pid=,pgid=`'s lines as pid and process group. -/
def psGroups (out : String) : List (Nat × Nat) := psParents out

/-- The ancestors of `pid` by `parent`, nearest first, up to init; at most `fuel` of them. -/
def ancestry (parent : Nat → Option Nat) (pid : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 => match parent pid with
    | some q => if q ≤ 1 || q == pid then [] else q :: ancestry parent q fuel
    | none => []

/-- `ps -o pid=,lstart=`'s lines as pid and start time, the time's words joined by `_`. -/
def psStarts (out : String) : List (Nat × String) :=
  (splitlines out).filterMap fun l => match words l with
    | p :: rest@(_ :: _) => p.toNat?.map (·, "_".intercalate rest)
    | _ => none

end Sample
end Claims
