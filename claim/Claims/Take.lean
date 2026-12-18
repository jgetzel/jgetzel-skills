import Claims.Request

/-! `claim take`, `renew` and `drop`: claims that no process holds, timed instead. -/

namespace Claims

/-- What `take` prints of a grant: `<machine> <id>`, or its JSON. -/
def granted (json : Bool) (state : Option String) (mach : Option String) (id : String) (c m expires : Int) : String :=
  if json then
    (Json.doc ((state.toList.map fun s => ("state", .str s)) ++
      [("machine", .str (nameOf mach)), ("id", .str id), ("cores", .int c), ("mem_kb", .int m), ("expires", .int expires)])).compress
  else s!"{nameOf mach} {id}"

/-- `claim take [--on M|any] [--cores N|all] [--mem SIZE] [--est D] [--ttl D] [--who W] [--id ID] [--no-wait] [--json]`: a
claim held by no process, alive for `--ttl` (15m) from its grant. `--no-wait`: one try on each machine, leaving a ticket
where it waits. -/
def takeCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let fl := i.flags
  if let p :: _ := i.pos then bad h s!"unexpected {p}"
  let r ← request h i
  let cands ← orDie h (r.f.candidates (fl.get "--on"))
  let pid := (← IO.Process.getPID).toNat
  let who := fl.get "--who" |>.getD "take"
  let id ← match fl.get "--id" with
    | some i => if Ledger.okId i then pure i else bad h s!"--id: not a claim id: {i}"
    | none => pure (newId who pid (← h.now))
  let ask := r.ask cands id who "take" pid (some r.ttl)
  let json := fl.has "--json"
  let say (state : String) : IO Unit :=
    h.out (if json then (Json.doc [("state", .str state), ("id", .str id)]).compress
           else s!"{state} {id}")
  if fl.has "--no-wait" then
    match ← (once h ask : IO _) with
    | .granted c n g => h.out (granted json (some "granted") c id n g ((← h.now) + r.ttl)); return 0
    | .waiting _ => say "waiting"; return 0
    | .never => say "never"; return NOT_RUN
    | .off => say "off"; return NOT_RUN
    | .unreachable => die h "no machine answered"
  let some (c, n, g) ← (acquire h ask : IO _) | return NOT_RUN
  h.out (granted json none c id n g ((← h.now) + r.ttl))
  return 0

/-- `claim renew ID[@M] [--ttl D]` and `claim drop ID[@M]`. -/
def claimOp (h : Host IO) (verb : String) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let [x] := i.pos | bad h i.usage
  let ttl := (← orBad h (i.flags.opt "--ttl" Args.duration)).getD Ledger.TIMED
  let f ← readFile h i.config
  let (id, mach) ← orBad h (f.ref x)
  let r ← (callReply h (f.via {}) mach (if verb == "drop" then ["drop", id] else ["renew", id, toString ttl]) : IO _)
  if r.code == 3 then die h s!"no claim {id} on {nameOf mach}"
  if r.code != 0 then die h r.err
  return 0

end Claims
