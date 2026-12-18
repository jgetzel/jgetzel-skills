import Claims.Text

/-! Reading a command line: a command's words as it declares them (its flags, its positionals and the words it passes on as
they are), and the values commands take (a count of cores or `all`, a size, a duration). Each reader names the flag in its
error. -/

namespace Claims.Args

/-- The flags of a command, the last one given first; a flag without a value maps to none. -/
abbrev Flags := List (String × Option String)

def Flags.get (f : Flags) (k : String) : Option String := (f.lookup k).bind id

def Flags.has (f : Flags) (k : String) : Bool := (f.lookup k).isSome

/-- Flag `k`'s value as `read` reads it (`read` names `k` in its error); none when `k` is absent. -/
def Flags.opt (f : Flags) (k : String) (read : String → String → Except String α) : Except String (Option α) :=
  match f.get k with
  | some x => (read k x).map some
  | none => .ok none

/-- Where the words a command passes on as they are begin. -/
inductive Tail where
  /-- nowhere: every word is the command's own -/
  | none
  /-- after `--` -/
  | dashes
  /-- at the positional after the first `n` (`op`'s op, after its machine) -/
  | after (n : Nat)
  deriving BEq, Repr

/-- The words a command takes: the flags in `valued` take one value, those in `bare` none; positionals; and a tail. -/
structure Spec where
  valued : List String := []
  bare : List String := []
  tail : Tail := .none
  deriving BEq, Repr

/-- A command's words as its `Spec` reads them. -/
structure Line where
  pos : List String
  flags : Flags
  /-- the words passed on as they are -/
  tail : List String
  deriving BEq, Repr

/-- Reads a command's words by `s`; a `--…` word before the tail that `s` does not declare is an error. -/
def parse (s : Spec) (args : List String) : Except String Line :=
  go args [] []
where
  go : List String → List String → Flags → Except String Line
    | [], p, f => .ok ⟨p.reverse, f, []⟩
    | x :: rest, p, f =>
      if x == "--" && s.tail == .dashes then .ok ⟨p.reverse, f, rest⟩
      else if s.valued.contains x then
        match rest with
        | v :: rest => go rest p ((x, some v) :: f)
        | [] => .error s!"{x} needs a value"
      else if s.bare.contains x then go rest p ((x, none) :: f)
      else if x.startsWith "--" then .error s!"unknown option {x}"
      else match s.tail with
        | .after n => if p.length == n then .ok ⟨p.reverse, f, x :: rest⟩ else go rest (x :: p) f
        | _ => go rest (x :: p) f

/-- An integer of at least `lo`, `noun` naming what else it may not be. -/
def int (lo : Int) (what noun x : String) : Except String Int :=
  match parseInt x with
  | some n => if n ≥ lo then .ok n else .error s!"{what}: not {noun}: {x}"
  | none => .error s!"{what}: not {noun}: {x}"

/-- A count of cores or the like: at least 1. -/
def count (what : String) : String → Except String Int := int 1 what "a count"

/-- A count that may be 0. -/
def count0 (what : String) : String → Except String Int := int 0 what "a count"

/-- `all` (none) or a count of cores. -/
def cores (what x : String) : Except String (Option Int) :=
  if x == "all" then .ok none else (count what x).map some

/-- A size as KiB: a decimal with `K`, `M` or `G` (powers of 1024), a bare one being G; at least 1 KiB unless `zero`. -/
private def sizeOf (zero : Bool) (what x : String) : Except String Int :=
  let cs := (strip x).toList.reverse
  let (mult, body) : Nat × List Char :=
    match cs with
    | 'K' :: r => (1, r)
    | 'M' :: r => (1024, r)
    | 'G' :: r => (1048576, r)
    | _ => (1048576, cs)
  match parseFloat (String.ofList body.reverse) with
  | some g =>
    let k := Int.ofNat (g * Float.ofNat mult).floor.toUInt64.toNat
    if zero || k ≥ 1 then .ok k else .error s!"{what}: under 1K: {x}"
  | none => .error s!"{what}: not a size (a number with K, M or G; a bare number is G): {x}"

/-- A size as KiB, at least 1 KiB. -/
def size : String → String → Except String Int := sizeOf false

/-- A size as KiB that may be 0. -/
def size0 : String → String → Except String Int := sizeOf true

/-- A duration in milliseconds: a count with `ms`, `s`, `m` or `h`, a bare count being seconds; more than 0 unless
`zero`. -/
private def millisOf (zero : Bool) (what x : String) : Except String Int :=
  let cs := (strip x).toList.reverse
  let (mult, body) : Int × List Char :=
    match cs with
    | 's' :: 'm' :: r => (1, r)
    | 's' :: r => (1000, r)
    | 'm' :: r => (60000, r)
    | 'h' :: r => (3600000, r)
    | _ => (1000, cs)
  let s := String.ofList body.reverse
  match if s.isEmpty || !s.all Char.isDigit then none else parseInt s with
  | some n => if zero || n ≥ 1 then .ok (n * mult) else .error s!"{what}: not more than 0: {x}"
  | none => .error s!"{what}: not a duration (a count with ms, s, m or h; a bare count is seconds): {x}"

/-- A duration in milliseconds, more than 0. -/
def durationMs : String → String → Except String Int := millisOf false

/-- A duration in whole seconds, rounded up: more than 0. -/
def duration (what x : String) : Except String Int := (millisOf false what x).map fun ms => (ms + 999) / 1000

/-- A duration in whole seconds, rounded up, that may be 0. -/
def duration0 (what x : String) : Except String Int := (millisOf true what x).map fun ms => (ms + 999) / 1000

end Claims.Args
