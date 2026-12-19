import Claims.Cmd
import Claims.View

/-! `claim show` and the commands on a machine's ledger itself: `cap`, `reserve`, `off`, `on` and `op`. -/

namespace Claims

/-- What a machine answered to `ls`, or why it did not. -/
def lsOf (h : Host IO) (via : Via) (mach : Option String) : IO (Except String Ls) := do
  match ← ask h via mach ["ls"] with
  | .error e => return .error e
  | .ok { out := .ls l, .. } => return .ok l
  | .ok r => return .error (if r.err.isEmpty then s!"ls failed (exit {r.code})" else r.err)

/-- The line that says whether claimed memory is enforced on `where_` (here, there), and whether claimed cores are (`cores`
none: an older claim, which does not enforce them). -/
def Enforcement.line (e : Enforcement) (cores : Option Bool) (where_ : String) : String :=
  match e, cores with
  | .unlimited, _ => "  claimed cores and memory are not enforced (limit = false)"
  | .noScope, _ => s!"  claimed cores and memory are not enforced {where_} (no systemd user scope): a reservation only"
  | .scope, some true => s!"  claimed cores and memory are enforced {where_} (a systemd scope per job)"
  | .scope, some false =>
    s!"  claimed memory is enforced {where_} (a systemd scope per job), claimed cores are not (no cpu controller)"
  | .scope, none => s!"  claimed memory is enforced {where_} (a systemd scope per job), claimed cores are not (an older claim)"

/-- The show of `names` (empty: here and every configured machine, in the settings' order), every machine asked at once;
each says whether claimed cores and memory are enforced on it. As JSON, `{v, machines}`: each machine `Ls.json` when it
answered, else its name, its state (unreachable, or refused when it answered with an error) and why. -/
def showNames (h : Host IO) (f : File) (names : List String) (json : Bool) : ExceptT UInt32 IO Unit := do
  let s := Config.resolve f.parsed {} none
  let names := if names.isEmpty then "here" :: s.machines else names.eraseDups
  let targets ← names.mapM fun n => do pure (n, ← orDie h (f.target n))
  let via := f.via {}
  let tasks ← targets.mapM fun (n, c) => do
    let t ← IO.asTask (lsOf h via c) .dedicated
    pure (n, c, t)
  let now ← h.now
  let mut out := []
  let mut js : Array Json := #[]
  let failed (n state why : String) : Json := Json.mkObj [("name", .str n), ("state", .str state), ("why", .str why)]
  for (n, c, t) in tasks do
    match ← IO.wait t with
    | .ok (.ok l) =>
      out := out ++ render n l now ++ (l.enforced.map (·.line l.cores (if c.isNone then "here" else "there"))).toList
      js := js.push (l.json n now)
    | .ok (.error e) =>
      out := out ++ [s!"{n}: {e}"]
      js := js.push (failed n (if e.startsWith "unreachable" then "unreachable" else "refused") e)
    | .error e => out := out ++ [s!"{n}: unreachable ({e})"]; js := js.push (failed n "unreachable" s!"unreachable ({e})")
  if json then h.out (Json.doc [("machines", .arr js)]).compress else for l in out do h.out l

/-- An op on a machine that must succeed: nothing, or its error, once. -/
def must (h : Host IO) (via : Via) (n : String) (c : Option String) (args : List String) : ExceptT UInt32 IO Unit := do
  let r ← (callReply h via c args : IO _)
  if r.code != 0 then die h (if r.err.isEmpty then s!"{n}: no answer" else r.err)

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

/-- `claim op <machine|here> <op> args…`: the ledger op's reply as JSON (`Ledger.Reply.toJson`) after this claim's `claim-op`
line, its exit code the reply's. Here, the settings file need not read: an `ls` then says memory is limited where a scope
works. -/
def opCmd (h : Host IO) (i : Invocation) : ExceptT UInt32 IO UInt32 := do
  let (mach, op) ← match i.pos, i.tail with
    | [m], op@(_ :: _) => pure (m, op)
    | _, _ => bad h i.usage
  let (c, via) ← if mach == "here" then do
      match ← loadFile h i.config with
      | .ok f => pure (none, f.via {})
      | .error _ => pure (none, Via.hereOnly)
    else do
      let f ← readFile h i.config
      pure (← orDie h (f.target mach), f.via {})
  let r ← (callReply h via c op : IO _)
  h.out opHeader
  h.out r.toJson.compress
  return r.code

end Claims
