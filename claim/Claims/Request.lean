import Claims.Cmd
import Claims.Acquire

/-! The sized request `claim run` and `claim take` read from their flags, and the claim loop's ask for it. -/

namespace Claims

/-- The flags of a sized request, as `run` and `take` take them. -/
def sizeFlags : List String := ["--cores", "--mem", "--est", "--who", "--poll", "--steady", "--on", "--ttl"]

/-- A sized request as its flags give it: the settings file, the flags' settings and what they come to here, the size. -/
structure Request where
  f : File
  o : Config.Options
  s : Config.Settings
  size : Admit.Size
  est : Option Int
  coresFixed : Bool
  memFixed : Bool
  /-- `--ttl`, in seconds -/
  ttl : Int

def request (h : Host IO) (i : Invocation) : ExceptT UInt32 IO Request := do
  let fl := i.flags
  let cores? ← orBad h (fl.opt "--cores" Args.cores)
  let whole := cores? == some none
  if whole && fl.has "--mem" then bad h "--mem: not with --cores all (the available memory is claimed)"
  let est ← orBad h (fl.opt "--est" Args.duration)
  let ttl ← orBad h (fl.opt "--ttl" Args.duration)
  let o : Config.Options := {
    cores := cores?.bind id, memKib := ← orBad h (fl.opt "--mem" Args.size), pollMs := ← orBad h (fl.opt "--poll" Args.durationMs),
    steadyS := ← orBad h (fl.opt "--steady" Args.duration0), noNice := fl.has "--no-nice", noLimit := fl.has "--no-limit" }
  let f ← readFile h i.config
  let s := Config.resolve f.parsed o none
  return { f, o, s, size := if whole then .whole else ⟨some s.cores, s.memKib⟩, est,
           coresFixed := fl.has "--cores", memFixed := fl.has "--mem" || whole, ttl := ttl.getD Ledger.TIMED }

/-- The machines `--on` names: here when absent; `any`: here and every configured machine. -/
def File.candidates (f : File) (on : Option String) : Except String (List (Option String)) :=
  match on with
  | none => .ok [none]
  | some "any" => .ok (none :: (Config.resolve f.parsed {} none).machines.map some)
  | some n => (f.target n).map ([·])

/-- The claim loop's request for `r` on `cands`; `ttl`: every claim timed, here too. -/
def Request.ask (r : Request) (cands : List (Option String)) (id who cmd : String) (pid : Nat) (ttl : Option Int) : Ask :=
  { cands, id, size := r.size, est := r.est, who, cmd,
    pid, pollMs := r.s.pollMs.toNat, coresFixed := r.coresFixed, memFixed := r.memFixed, steadyS := r.s.steadyS,
    via := r.f.via r.o, ttl }

/-- A fresh claim id: the name, this process and the time. -/
def newId (who : String) (pid : Nat) (now : Int) : String :=
  s!"{String.map (fun c => if c.isAlphanum || c == '.' || c == '_' || c == '-' then c else '_') who}-{pid}-{now}"

end Claims
