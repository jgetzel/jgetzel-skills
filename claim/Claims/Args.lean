import Claims.Text

/-! Reading a command line: the `--flag [value]` words of a command, and the values every command takes (a count of
cores or `all`, a size in G, a number of seconds). Each reader names the flag in its error. -/

namespace Claims.Args

/-- The flags of a command, the last one given first; a flag without a value maps to none. -/
abbrev Flags := List (String × Option String)

def Flags.get (f : Flags) (k : String) : Option String := (f.lookup k).bind id

def Flags.has (f : Flags) (k : String) : Bool := (f.lookup k).isSome

/-- Splits the words after the subcommand into positionals and flags: those in `valued` take one value, those in `bare`
none. -/
def parse (valued bare : List String) : List String → List String × Flags → Except String (List String × Flags)
  | [], (p, f) => .ok (p.reverse, f)
  | x :: rest, (p, f) =>
    if valued.contains x then
      match rest with
      | v :: rest => parse valued bare rest (p, (x, some v) :: f)
      | [] => .error s!"{x} needs a value"
    else if bare.contains x then parse valued bare rest (p, (x, none) :: f)
    else if x.startsWith "--" then .error s!"unknown option {x}"
    else parse valued bare rest (x :: p, f)

/-- An integer of at least `lo`, `noun` naming what else it may not be. -/
def int (lo : Int) (what noun x : String) : Except String Int :=
  match parseInt x with
  | some n => if n ≥ lo then .ok n else .error s!"{what}: not {noun}: {x}"
  | none => .error s!"{what}: not {noun}: {x}"

/-- A count of cores or the like: at least 1. -/
def count (what : String) : String → Except String Int := int 1 what "a count"

/-- A count that may be 0. -/
def count0 (what : String) : String → Except String Int := int 0 what "a count"

/-- A number of seconds: at least 1. -/
def seconds (what : String) : String → Except String Int := int 1 what "a number of seconds"

/-- A positive number of anything. -/
def positive (what : String) : String → Except String Int := int 1 what "a positive number"

/-- `all` (none) or a count of cores. -/
def cores (what x : String) : Except String (Option Int) :=
  if x == "all" then .ok none else (count what x).map some

/-- A size in G as KiB. -/
def kib (what x : String) : Except String Int :=
  match parseFloat x with
  | some g => .ok (Int.ofNat (g * 1048576).floor.toUInt64.toNat)
  | none => .error s!"{what}: not a size in G: {x}"

/-- A size in G above 0, as KiB. -/
def kibPositive (what x : String) : Except String Int :=
  match parseFloat x with
  | some g => if g > 0 then kib what x else .error s!"{what}: not a size in G: {x}"
  | none => .error s!"{what}: not a size in G: {x}"

/-- A size as KiB: a decimal with an optional `K`, `M` or `G` (powers of 1024; none means G), at least 1 KiB. -/
def sizeKib (what x : String) : Except String Int :=
  let bad : Except String Int := .error s!"{what}: not a size (a number with K, M or G): {x}"
  let cs := (strip x).toList.reverse
  let (mult, body) : Nat × List Char :=
    match cs with
    | 'K' :: r => (1, r)
    | 'M' :: r => (1024, r)
    | 'G' :: r => (1048576, r)
    | _ => (1048576, cs)
  match parseFloat (String.ofList body.reverse) with
  | some g =>
    let k := (g * Float.ofNat mult).floor.toUInt64.toNat
    if k ≥ 1 then .ok (Int.ofNat k) else bad
  | none => bad

/-- A duration in milliseconds: a count with `ms`, `s`, `m` or `h`, at least 1 ms (`zero`: at least 0). -/
def durationMs (what x : String) (zero : Bool := false) : Except String Int :=
  let bad : Except String Int := .error s!"{what}: not a duration (a count with ms, s, m or h): {x}"
  let cs := (strip x).toList.reverse
  let (mult, body) : Int × List Char :=
    match cs with
    | 's' :: 'm' :: r => (1, r)
    | 's' :: r => (1000, r)
    | 'm' :: r => (60000, r)
    | 'h' :: r => (3600000, r)
    | _ => (0, cs)
  let s := String.ofList body.reverse
  if mult == 0 || s.isEmpty || !s.all Char.isDigit then bad
  else match parseInt s with
    | some n => if n ≥ (if zero then 0 else 1) then .ok (n * mult) else bad
    | none => bad

end Claims.Args
