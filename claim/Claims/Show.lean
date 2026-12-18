import Claims.Cmd
import Claims.View

/-! `claim show` and the commands on a machine's ledger itself: `cap`, `reserve`, `off`, `on` and `op`. -/

namespace Claims

/-- What a machine answered to `ls`, or why it did not. -/
def lsOf (h : Host IO) (via : Via) (mach : Option String) : IO (Except String Ls) := do
  match ← ask h via mach ["ls"] with
  | .error e => return .error e
  | .ok r =>
    if r.code != 0 then return .error (if r.err.isEmpty then s!"ls failed (exit {r.code})" else r.err)
    match parseLs r.out with
    | some l => return .ok l
    | none => return .error "unreachable (its ls does not read)"

/-- Whether claimed memory is enforced on a machine with these settings and capabilities. -/
def enforcement (limit : Bool) (caps : Wrap.Caps) : Enforcement :=
  if !limit then .unlimited else if caps.systemdRun then .scope else .noScope

/-- The line that says whether claimed memory is enforced, on `where_` (here, there). -/
def Enforcement.line (e : Enforcement) (where_ : String) : String :=
  match e with
  | .unlimited => "  claimed memory is not enforced (limit = false)"
  | .scope => s!"  claimed memory is enforced {where_} (a systemd scope per job)"
  | .noScope => s!"  claimed memory is not enforced {where_} (no systemd user scope): a reservation only"

/-- The show of `names` (empty: here and every configured machine), every machine asked at once; each says whether
claimed memory is enforced on it. -/
def showNames (h : Host IO) (f : File) (names : List String) (json : Bool) : ExceptT UInt32 IO Unit := do
  let s := Config.resolve f.parsed {} none
  let names := if names.isEmpty then "here" :: s.machines else names.eraseDups
  let targets ← names.mapM fun n => do pure (n, ← orDie h (f.target n))
  let via := f.via {}
  let caps ← if s.limit && targets.any (·.2.isNone) then some <$> IO.asTask h.caps .dedicated else pure none
  let tasks ← targets.mapM fun (n, c) => do
    let t ← IO.asTask (lsOf h via c) .dedicated
    pure (n, c, t)
  let here : Enforcement ← match caps with
    | some t => do
      match ← IO.wait t with
      | .ok c => pure (enforcement true c)
      | .error _ => pure (enforcement true { systemdRun := false, ionice := false })
    | none => pure (enforcement s.limit { systemdRun := false, ionice := false })
  let now ← h.now
  let mut out := []
  let mut js := []
  for (n, c, t) in tasks do
    match ← IO.wait t with
    | .ok (.ok l) =>
      let l := if c.isNone then { l with enforced := some here } else l
      out := out ++ render n l now ++ (l.enforced.map (·.line (if c.isNone then "here" else "there"))).toList
      let j := l.json now
      js := js ++ [(n, j)]
    | .ok (.error e) =>
      out := out ++ [s!"{n}: {e}"]
      js := js ++ [(n, Json.mkObj [("state", .str (if e.startsWith "unreachable" then "unreachable" else "refused")), ("why", .str e)])]
    | .error e => out := out ++ [s!"{n}: unreachable ({e})"]; js := js ++ [(n, Json.mkObj [("state", .str "unreachable")])]
  if json then h.out (Json.doc js).compress else for l in out do h.out l

/-- An op on a machine that must succeed: none, or the error naming the machine. -/
def must (h : Host IO) (via : Via) (n : String) (c : Option String) (args : List String) : ExceptT UInt32 IO Unit := do
  if (← (call h via c args : IO _)).isNone then die h s!"{n}: no answer"

/-- `claim [show] [--json] [here|<machine>…]`. -/
def showCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  showNames h (← readFile h i.config) i.pos (i.flags.has "--json")
  return 0

/-- `claim cap <machine|here> [--cores N|all] [--mem SIZE|all]`: a flag not given keeps that part of the cap, `all` lifts it. -/
def capCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let [n] := i.pos | bad h i.usage
  let f ← readFile h i.config
  let c ← orDie h (f.target n)
  let word (k : String) (read : String → String → Except String Int) : ExceptT UInt32 IO String :=
    match i.flags.get k with
    | none => pure "="
    | some "all" => pure "-"
    | some x => do pure (toString (← orBad h (read k x)))
  must h (f.via {}) n c ["cap", ← word "--cores" Args.count, ← word "--mem" Args.size]
  return 0

/-- `claim reserve <machine|here> <cores> [--mem SIZE]`: the whole reservation, so no `--mem` reserves no memory. -/
def reserveCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let [n, c] := i.pos | bad h i.usage
  let f ← readFile h i.config
  let t ← orDie h (f.target n)
  let cs ← orBad h (Args.count0 "reserve" c)
  let mm := (← orBad h (i.flags.opt "--mem" Args.size0)).getD 0
  must h (f.via {}) n t ["reserve", toString cs, toString mm]
  return 0

/-- `claim off <machine|here>` and `claim on …` (`w`). -/
def switchCmd (w : String) (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let [n] := i.pos | bad h i.usage
  let f ← readFile h i.config
  must h (f.via {}) n (← orDie h (f.target n)) [w]
  return 0

/-- `claim op <machine|here> <op> args…`: the ledger op, its output as is after this claim's `claim-op` line. -/
def opCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let (mach, op) ← match i.pos, i.tail with
    | [m], op@(_ :: _) => pure (m, op)
    | _, _ => bad h i.usage
  let (c, via) ← if mach == "here" then pure (none, Via.hereOnly) else do
    let f ← readFile h i.config
    pure (← orDie h (f.target mach), f.via {})
  let r ← (callReply h via c op : IO _)
  let r ← if mach == "here" && op == ["ls"] && r.code == 0 then do
      let limit ← match ← loadFile h i.config with
        | .ok f => pure (Config.resolve f.parsed {} none).limit
        | .error _ => pure true
      pure { r with out := r.out ++ s!"enforced {(enforcement limit (← h.caps)).word}\n" }
    else pure r
  h.out opHeader
  unless r.out.isEmpty do h.out (if r.out.endsWith "\n" then String.ofList r.out.toList.dropLast else r.out)
  unless r.err.isEmpty do h.err s!"claim: {r.err}"
  return r.code

end Claims
