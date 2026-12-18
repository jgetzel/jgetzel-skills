import Claims.Text
import Claims.Admit
import Claims.Types
import Claims.Sample

/-! The ledger of one machine and user: the cap, the reservation, the off switch, the claims and the waiting tickets, kept
as one versioned text file. Here are its rows, the file's text, the cleaning and the ops, as pure functions; `Claims.Store`
runs an op under the lock.

```
claim-ledger 1
cap <cores|-> <mem_kb|->
reserve <cores> <mem_kb>
off <0|1>
drain <deadline>                                  (only while the machine is draining)
c <id> <cores> <mem_kb> <start> <est|-> <expires|-> <pid@start,…|-> <who> <cmd…>
s <id>                                            (a claim stopped by the drain)
q <id> <first> <cores|all> <mem_kb> <since|-> <expires> <who>
``` -/

namespace Claims

/-- A process that keeps a claim alive, known by its pid and its start time, since a pid alone may be reused. -/
structure Holder where
  pid : Nat
  start : String
  deriving BEq, Repr

def Holder.text (h : Holder) : String := s!"{h.pid}@{h.start}"

def Holder.parse (s : String) : Option Holder :=
  match s.splitOn "@" with
  | p :: st@(_ :: _) => do
    let start := "@".intercalate st
    if start.isEmpty then none else return ⟨← p.toNat?, start⟩
  | _ => none

namespace Ledger

/-- A claim: alive while one of its holders runs, or until it expires. -/
structure Claim where
  id : String
  cores : Int
  mem_kb : Int
  start : Int
  /-- the estimate (s) the request carried -/
  est : Option Int := none
  expires : Option Int := none
  holders : List Holder := []
  who : String
  cmd : String
  /-- the machine's drain stopped it: no new holder joins, and its processes were sent TERM -/
  stopped : Bool := false
  deriving BEq, Repr

/-- A waiting request's place in line; `cores` none: exclusive. It lapses at `expires` unless its request tries again;
`since` as `Admit.Ticket.since`. -/
structure Ticket where
  id : String
  first : Int
  cores : Option Int
  mem_kb : Int
  since : Option Int := none
  expires : Int
  who : String
  deriving BEq, Repr

/-- The admission model's claim. -/
def Claim.model (c : Claim) : Admit.Claim := ⟨c.cores, c.mem_kb, c.start, c.est⟩

/-- The admission model's ticket. -/
def Ticket.model (t : Ticket) : Admit.Ticket := ⟨t.id, t.first, t.cores, t.mem_kb, t.since⟩

end Ledger

structure Ledger where
  /-- none: no cap on that one -/
  cap : Option Int × Option Int := (none, none)
  /-- (0, 0): none -/
  res : Int × Int := (0, 0)
  off : Bool := false
  /-- the deadline of the machine's drain, which keeps it off until `on` -/
  drain : Option Int := none
  claims : List Ledger.Claim := []
  tickets : List Ledger.Ticket := []
  deriving BEq, Repr

namespace Ledger

def HEADER : String := "claim-ledger 1"

/-- How long (s) a claim with no holder lives from its grant or renewal. -/
def TIMED : Int := 900

def optText (o : Option Int) : String := o.elim "-" toString

def isNum (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- Digits only, as a number. -/
def num? (s : String) : Option Int := if isNum s then parseInt s else none

def okId (s : String) : Bool := !s.isEmpty && s.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- A name as one word of `[A-Za-z0-9._:-]`. -/
def cleanWho (s : String) : String :=
  let t := String.ofList (s.toList.map fun c => if c.isAlphanum || c == '.' || c == '_' || c == ':' || c == '-' then c else '_')
  if t.isEmpty then "_" else t

/-- A command on one line, at most 200 characters. -/
def cleanCmd (s : String) : String :=
  String.ofList ((s.toList.map fun c => if c == '\n' || c == '\t' || c == '\r' then ' ' else c).take 200)

def Claim.holdersText (c : Claim) : String := if c.holders.isEmpty then "-" else ",".intercalate (c.holders.map Holder.text)

def print (l : Ledger) : String :=
  s!"{HEADER}\ncap {optText l.cap.1} {optText l.cap.2}\nreserve {l.res.1} {l.res.2}\noff {if l.off then 1 else 0}\n" ++
  l.drain.elim "" (s!"drain {·}\n") ++
  String.join (l.claims.map fun c =>
    s!"c {c.id} {c.cores} {c.mem_kb} {c.start} {optText c.est} {optText c.expires} {c.holdersText} {c.who} {c.cmd}\n") ++
  String.join ((l.claims.filter (·.stopped)).map fun c => s!"s {c.id}\n") ++
  String.join (l.tickets.map fun t =>
    s!"q {t.id} {t.first} {t.cores.elim "all" toString} {t.mem_kb} {optText t.since} {t.expires} {t.who}\n")

def int (s : String) : Except String Int := match parseInt s with | some n => .ok n | none => .error s!"ledger: not a number: {s.quote}"

def optInt (s : String) : Except String (Option Int) := if s == "-" then .ok none else some <$> int s

/-- The file's text; an empty file is an empty ledger, another version or a line that does not read is an error. -/
def parse (s : String) : Except String Ledger := do
  match splitlines s with
  | [] => return {}
  | h :: rest =>
    unless h == HEADER do throw s!"ledger: not a {HEADER} file (its first line is {h.quote})"
    let mut l : Ledger := {}
    for line in rest do
      match line.splitOn " " with
      | ["cap", c, m] => l := { l with cap := (← optInt c, ← optInt m) }
      | ["reserve", c, m] => l := { l with res := (← int c, ← int m) }
      | ["off", v] => l := { l with off := v == "1" }
      | ["drain", d] => l := { l with drain := some (← int d) }
      | ["s", id] =>
        unless l.claims.any (·.id == id) do throw s!"ledger: no claim {id.quote} to stop"
        l := { l with claims := l.claims.map fun c => if c.id == id then { c with stopped := true } else c }
      | ["q", id, first, cores, mem, since, exp, who] =>
        let cores ← if cores == "all" then pure none else some <$> int cores
        let t : Ticket :=
          { id, first := ← int first, cores, mem_kb := ← int mem, since := ← optInt since, expires := ← int exp, who }
        l := { l with tickets := l.tickets ++ [t] }
      | "c" :: id :: cores :: mem :: start :: est :: exp :: hs :: who :: cmd =>
        let holders ← if hs == "-" then pure [] else (hs.splitOn ",").mapM fun x => match Holder.parse x with
          | some h => pure h
          | none => throw s!"ledger: not a holder: {x.quote}"
        let c : Claim :=
          { id, cores := ← int cores, mem_kb := ← int mem, start := ← int start, est := ← optInt est,
            expires := ← optInt exp, holders, who, cmd := " ".intercalate cmd }
        l := { l with claims := l.claims ++ [c] }
      | [""] => pure ()
      | _ => throw s!"ledger: not a ledger line: {line.quote}"
    return l

/-- Without the holders that do not run (`alive`), the claims left with none whose expiry has passed, and the lapsed
tickets. -/
def clean (l : Ledger) (now : Int) (alive : Holder → Bool) : Ledger :=
  { l with claims := (l.claims.map fun c => { c with holders := c.holders.filter alive }).filter
             (fun c => !c.holders.isEmpty || c.expires.any (· > now)),
           tickets := l.tickets.filter (·.expires > now) }

/-- The pids that hold claims. -/
def holderPids (l : Ledger) : List Nat := (l.claims.flatMap fun c => c.holders.map (·.pid)).eraseDups

/-- The admission model's machine: this ledger on a machine read as `s`, at `now`. -/
def model (l : Ledger) (s : Sample) (now : Int) : Admit.Machine where
  ncpu := s.ncpu
  total := s.total_kb
  busy := s.busy
  avail := s.avail_kb
  cap := l.cap
  res := l.res
  off := l.off
  now
  claims := l.claims.map (·.model)
  tickets := l.tickets.map (·.model)

/-- A claim's holders as `ls` shows them in one word: `p<pid@start>` each, and `t<expires>`. -/
def Claim.holderWord (c : Claim) : String :=
  let ws := c.holders.map (s!"p{·.text}") ++ c.expires.toList.map (s!"t{·}")
  if ws.isEmpty then "-" else ",".intercalate ws

/-- What `ls` shows of this ledger on a machine read as `s`. -/
def toLs (l : Ledger) (s : Sample) : Ls :=
  { ncpu := s.ncpu, busy := Float.ofInt s.busy / 100, total_kb := s.total_kb, avail_kb := s.avail_kb,
    cap_cores := l.cap.1.getD s.ncpu, cap_mem_kb := l.cap.2.getD s.total_kb, off := l.off, drain := l.drain,
    res_cores := min l.res.1 s.ncpu, res_mem_kb := min l.res.2 s.total_kb,
    claims := l.claims.map fun c =>
      { id := c.id, cores := c.cores, mem_kb := c.mem_kb, holder := c.holderWord, start := c.start, est := c.est, who := c.who,
        cmd := c.cmd },
    queue := l.tickets.map fun t =>
      { id := t.id, first := t.first, cores := t.cores, mem_kb := t.mem_kb, since := t.since, who := t.who } }

/-- A request to `try`: `holder` the pid whose claim it is (none: a claim timed for `ttl` seconds), `wait_s` how long its
ticket keeps its place without another try. -/
structure Req extends Admit.Req where
  est := none
  holder : Option Nat := none
  ttl : Int := TIMED
  wait_s : Int
  who : String
  cmd : String
  deriving BEq, Repr

/-- `try`: `Admit.decide` on this ledger, and the ledger it leaves (`Admit.after`): a grant adds the claim, held by
`holder` or timed, and drops the ticket; a wait writes the ticket, expiring `wait_s` from now; never and off drop it. -/
def admit (l : Ledger) (s : Sample) (now : Int) (holder : Option Holder) (r : Req) : Ledger × Admit.Answer :=
  let m := l.model s now
  let ar : Admit.Req := { r.toReq with toSize := .of r.cores r.mem }
  let rest := l.tickets.filter (·.id != r.id)
  let d := Admit.decide m ar
  match d with
  | .ok c g =>
    let (expires, holders) := match holder with
      | some h => (none, [h])
      | none => (some (now + r.ttl), [])
    let claim : Claim :=
      { id := r.id, cores := c, mem_kb := g, start := now, est := r.est, expires, holders, who := r.who, cmd := r.cmd }
    ({ l with claims := l.claims.filter (·.id != r.id) ++ [claim], tickets := rest }, d)
  | .wait .. =>
    let ticket : Ticket :=
      { id := r.id, first := Admit.first m ar, cores := r.cores, mem_kb := ar.mem, since := Admit.sinceOf m ar,
        expires := now + r.wait_s, who := r.who }
    ({ l with tickets := rest ++ [ticket] }, d)
  | _ => ({ l with tickets := rest }, d)

/-- What an op answers when it succeeds. -/
inductive Out
  /-- nothing: `drop`, `cap`, `reserve`, `off`, `on`, and an op that failed -/
  | done
  /-- `try`: the rule's decision -/
  | answer (a : Admit.Answer)
  /-- `try`: the machine could not decide now (its reading or its process table failed); asking again may -/
  | undecided (why : String)
  /-- `hold`: the claim's cores and memory, and how many other running processes hold it -/
  | hold (cores mem_kb : Int) (others : Nat)
  /-- `unhold`: how many running holders are left, and whether the drain stopped the claim -/
  | unhold (live : Nat) (stopped : Bool)
  /-- `held`: the claim the first of the processes holds, with its cores and memory -/
  | held (claim : Option (String × Int × Int))
  /-- `renew`: when the claim expires now -/
  | renew (expires : Int)
  /-- `drain`: how many claims are left -/
  | drain (claims : Nat)
  /-- `draining`: how many claims are left, and the drain's deadline (none once `on` lifted it) -/
  | draining (claims : Nat) (deadline : Option Int)
  /-- `stop`: the pids of the running holders, and the ids of the claims it stopped -/
  | stop (pids : List Nat) (ids : List String)
  /-- `ls` -/
  | ls (l : Ls)
  deriving BEq, Repr

/-- An op's exit code, answer and error: 0 done, 1 failed, 2 bad arguments, 3 no such claim. -/
structure Reply where
  code : UInt32 := 0
  out : Out := .done
  err : String := ""
  deriving BEq, Repr

/-- The ledger's ops, as `claim op` takes them. `try`'s holder is a pid or `t`, `t<seconds>`: a claim timed for 15 minutes or
those seconds. `drop` fails on an id that is neither a claim nor a ticket. `hold id pid` adds a holder, which keeps the claim
alive while it runs, past the claim's expiry too; `hold id t` starts a timed claim's time again; both answer the claim's cores, memory and how many other
running processes hold it. `unhold id pid [secs]` takes a holder off and answers how many running ones are left and whether the claim is stopped; with `secs`, when none is left and the claim is not stopped, it also times the claim for `secs` from now, in the same step. `held pid…` names the claim the first of these processes holds, with its cores and memory.
`cap`: none keeps a field, `some none` lifts it. `drain d` turns the machine off with the deadline `d` and answers how many claims are
left; `draining` changes nothing and answers that count and the deadline (`-` once `on` lifted the drain); `on` lifts both. `stop` marks every claim stopped (a claim no process holds ends at once; a stopped claim takes no new
holder, and `hold`, `renew` of it answer no such claim) and answers the pids of the running holders, then the ids of the claims it stopped. -/
inductive Op
  | try_ (r : Req)
  | drop (id : String)
  | hold (id : String) (pid : Option Nat)
  | held (pids : List Nat)
  | renew (id : String) (secs : Int)
  | unhold (id : String) (pid : Nat) (keep : Option Int)
  | ls
  | cap (cores mem : Option (Option Int))
  | reserve (cores mem : Int)
  | off
  | on
  | drain (deadline : Int)
  | draining
  | stop
  deriving BEq, Repr

def usage : String :=
  "ops: try <id> <cores|all> <mem_kb> <est|-> <pid|t|t<s>> <wait_s> <who> <cmd…> | drop <id> | hold <id> <pid|t> | " ++
  "held <pid…> | renew <id> <seconds> | unhold <id> <pid> [seconds] | ls | " ++
  "cap <cores|-|=> <mem_kb|-|=> | reserve <cores> <mem_kb> | off | on | drain <deadline> | draining | stop"

def Op.parse (args : List String) : Except Reply Op :=
  let bad (msg : String) : Except Reply Op := .error { code := 2, err := msg }
  match args with
  | ["ls"] => .ok .ls
  | ["off"] => .ok .off
  | ["on"] => .ok .on
  | ["stop"] => .ok .stop
  | ["draining"] => .ok .draining
  | ["drain", d] => match num? d with
    | some n => .ok (.drain n)
    | none => bad "bad deadline"
  | ["drop", id] => if okId id then .ok (.drop id) else bad "bad id"
  | ["hold", id, p] =>
    if !okId id then bad "bad id"
    else if p == "t" then .ok (.hold id none)
    else match num? p with
      | some n => .ok (.hold id (some n.toNat))
      | none => bad "bad pid"
  | ["renew", id, s] =>
    if !okId id then bad "bad id"
    else match num? s with
      | some n => if n ≥ 1 then .ok (.renew id n) else bad "bad seconds"
      | none => bad "bad seconds"
  | "unhold" :: id :: p :: rest =>
    if !okId id then bad "bad id"
    else match num? p, rest with
      | some n, [] => .ok (.unhold id n.toNat none)
      | some n, [s] => match num? s with
        | some k => if k ≥ 1 then .ok (.unhold id n.toNat (some k)) else bad "bad seconds"
        | none => bad "bad seconds"
      | _, _ => bad "bad pid"
  | "held" :: ps =>
    match ps.mapM num? with
    | some ns => .ok (.held (ns.map Int.toNat))
    | none => bad "bad pid"
  | ["cap", c, m] =>
    let f (x : String) : Option (Option (Option Int)) :=
      if x == "=" then some none else if x == "-" then some (some none) else (num? x).map fun n => some (some n)
    match f c, f m with
    | some c, some m => .ok (.cap c m)
    | _, _ => bad "bad cap"
  | ["reserve", c, m] =>
    match num? c, num? m with
    | some c, some m => .ok (.reserve c m)
    | _, _ => bad "bad reserve"
  | "try" :: id :: cores :: mem :: est :: holder :: wait :: rest =>
    if !okId id then bad "bad id" else
    let size : Option (Option Int × Int × Option Int) := do
      let c ← if cores == "all" then pure none else do
        let n ← num? cores
        if n ≥ 1 then pure (some n) else none
      let m ← if c.isNone then pure 0 else num? mem
      let e ← if est == "-" then pure none else some <$> num? est
      return (c, m, e)
    match size with
    | none => bad "bad size"
    | some (c, m, e) =>
      let h : Option (Option Nat × Int) :=
        if holder == "t" then some (none, TIMED)
        else if holder.startsWith "t" then (num? (holder.drop 1).toString).bind fun n => if n ≥ 1 then some (none, n) else none
        else (num? holder).map fun n => (some n.toNat, TIMED)
      match h, num? wait with
      | none, _ => bad "bad pid"
      | some _, none => bad "bad wait"
      | some (h, ttl), some w =>
        if w < 1 then bad "bad wait" else
        let r : Req :=
          { id, cores := c, mem := m, est := e, holder := h, ttl, wait_s := w, who := cleanWho (rest.headD ""),
            cmd := cleanCmd (" ".intercalate (rest.drop 1)) }
        .ok (.try_ r)
  | op :: _ => bad s!"unknown op: {op}; {usage}"
  | [] => bad usage

/-- `try` and `ls` read the machine. -/
def Op.reads : Op → Bool
  | .try_ _ | .ls => true
  | _ => false

/-- The pids whose start times the op needs. -/
def Op.pids : Op → List Nat
  | .try_ r => r.holder.toList
  | .hold _ p => p.toList
  | .held ps => ps
  | _ => []

/-- The op on a cleaned ledger, the machine read as `s` (for `try` and `ls`) at `now`, with `procs` the running
processes among `Op.pids` (none: unknown): the ledger to keep and the reply. A `try` that cannot be answered is
`undecided`. -/
def Op.apply (op : Op) (l : Ledger) (s : Option Sample) (now : Int) (procs : Option (List (Nat × String))) : Ledger × Reply :=
  let holderOf (p : Nat) : Except (Bool × String) Holder := match procs with
    | none => .error (true, "the process table could not be read")
    | some ps => match ps.lookup p with
      | some st => .ok ⟨p, st⟩
      | none => .error (false, s!"no process {p}")
  match op with
  | .ls => match s with
    | some s => (l, { out := .ls (l.toLs s) })
    | none => (l, { code := 1, err := "no reading" })
  | .try_ r => match s with
    | none => (l, { out := .undecided "no reading" })
    | some s =>
      let h : Except (Bool × String) (Option Holder) := match r.holder with
        | none => .ok none
        | some p => some <$> holderOf p
      match h with
      | .error (true, e) => (l, { out := .undecided e })
      | .error (false, e) => (l, { code := 2, err := e })
      | .ok h => let (l', d) := l.admit s now h r; (l', { out := .answer d })
  | .drop id =>
    if l.claims.any (·.id == id) || l.tickets.any (·.id == id) then
      ({ l with claims := l.claims.filter (·.id != id), tickets := l.tickets.filter (·.id != id) }, {})
    else (l, { code := 3, err := s!"no claim {id}" })
  | .unhold id p keep =>
    match l.claims.find? (·.id == id) with
    | none => (l, { code := 3, err := s!"no claim {id}" })
    | some c =>
      let hs := c.holders.filter (·.pid != p)
      let live := hs.filter fun x => (procs.getD []).contains (x.pid, x.start)
      let expires := match keep with
        | some secs => if live.isEmpty && !c.stopped then some (now + secs) else c.expires
        | none => c.expires
      ({ l with claims := l.claims.map fun x => if x.id == id then { c with holders := hs, expires } else x },
       { out := .unhold live.length c.stopped })
  | .renew id secs =>
    if l.claims.any (fun c => c.id == id && !c.stopped) then
      ({ l with claims := l.claims.map fun c => if c.id == id then { c with expires := some (now + secs) } else c },
       { out := .renew (now + secs) })
    else (l, { code := 3, err := s!"no claim {id}" })
  | .hold id p =>
    match l.claims.find? (fun c => c.id == id && !c.stopped) with
    | none => (l, { code := 3, err := s!"no claim {id}" })
    | some c =>
      let c' : Except (Bool × String) Claim := match p with
        | none => .ok (if c.holders.isEmpty then { c with expires := some (now + TIMED) } else c)
        | some p => (holderOf p).map fun h => { c with holders := c.holders.filter (· != h) ++ [h] }
      match c' with
      | .error (unknown, e) => (l, { code := if unknown then 1 else 2, err := e })
      | .ok c' =>
        let others := c.holders.filter fun x => p != some x.pid && (procs.getD []).contains (x.pid, x.start)
        ({ l with claims := l.claims.map fun x => if x.id == id then c' else x },
         { out := .hold c'.cores c'.mem_kb others.length })
  | .held ps =>
    match procs with
    | none => (l, { code := 1, err := "the process table could not be read" })
    | some live =>
      let hit := ps.findSome? fun p => (live.lookup p).bind fun st => l.claims.find? (·.holders.contains ⟨p, st⟩)
      (l, { out := .held (hit.map fun c => (c.id, c.cores, c.mem_kb)) })
  | .cap c m => ({ l with cap := (c.getD l.cap.1, m.getD l.cap.2) }, {})
  | .reserve c m => ({ l with res := (c, m) }, {})
  | .off => ({ l with off := true }, {})
  | .on => ({ l with off := false, drain := none }, {})
  | .drain d => ({ l with off := true, drain := some d }, { out := .drain l.claims.length })
  | .draining => (l, { out := .draining l.claims.length l.drain })
  | .stop =>
    let marked := l.claims.map fun c => { c with stopped := true, expires := none }
    let kept := marked.filter (!·.holders.isEmpty)
    let pids := (kept.flatMap fun c => c.holders.map (·.pid)).eraseDups
    ({ l with claims := kept }, { out := .stop pids (marked.map (·.id)) })

/-- The text `claim op` prints of an answer. -/
def Out.text : Out → String
  | .done => ""
  | .answer a => a.line ++ "\n"
  | .undecided why => s!"error {why}\n"
  | .hold c m o => s!"{c} {m} {o}\n"
  | .unhold live stopped => s!"{live} {if stopped then 1 else 0}\n"
  | .held none => ""
  | .held (some (id, c, m)) => s!"{id} {c} {m}\n"
  | .renew e => s!"{e}\n"
  | .drain n => s!"{n}\n"
  | .draining n d => s!"{n} {optText d}\n"
  | .stop pids ids => s!"{" ".intercalate (pids.map toString)}\n{" ".intercalate ids}\n"
  | .ls l => l.text

/-- The answer to `op` in the text `Out.text` prints; none when it does not read. -/
def Out.ofText (op : Op) (s : String) : Option Out :=
  let n (x : String) : Option Nat := x.toNat?
  match op, words s with
  | .ls, _ => (parseLs s).map .ls
  | .try_ _, ["ok", c, g] => do return .answer (.ok (← parseInt c) (← parseInt g))
  | .try_ _, ["wait", a, b, k] => do return .answer (.wait (← parseInt a) (← parseInt b) (← parseInt k))
  | .try_ _, ["never", a, b] => do return .answer (.never (← parseInt a) (← parseInt b))
  | .try_ _, ["off"] => some (.answer .off)
  | .try_ _, "error" :: why => some (.undecided (" ".intercalate why))
  | .hold .., [c, m, o] => do return .hold (← parseInt c) (← parseInt m) (← n o)
  | .unhold .., [live, st] => do return .unhold (← n live) (st == "1")
  | .held _, [] => some (.held none)
  | .held _, [id, c, m] => do return .held (some (id, ← parseInt c, ← parseInt m))
  | .renew .., [e] => (parseInt e).map .renew
  | .drain _, [k] => (n k).map .drain
  | .draining, [k, d] => do return .draining (← n k) (← if d == "-" then pure none else some <$> parseInt d)
  | .stop, _ => match s.splitOn "\n" with
    | pids :: ids :: _ => do return .stop (← (words pids).mapM n) (words ids)
    | _ => none
  | .drop _, [] | .cap .., [] | .reserve .., [] | .off, [] | .on, [] => some .done
  | _, _ => none

end Ledger
end Claims
