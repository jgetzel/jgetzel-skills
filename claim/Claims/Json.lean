import Std.Data.HashSet
import Claims.Version

/-! JSON for claim: values, an RFC 8259 parser and a compact emitter, with no dependency on Lean's own JSON. -/

namespace Claims

/-- A JSON number, exactly: `mant / 10^exp`, with no trailing zero digit in `mant` while `exp > 0`. -/
structure Num where
  mant : Int
  exp : Nat
deriving BEq, Repr, Inhabited

namespace Num

private def strip : Nat → Int → Nat → Num
  | 0, m, e => ⟨m, e⟩
  | k + 1, m, e => if e > 0 && m % 10 == 0 then strip k (m / 10) (e - 1) else ⟨m, e⟩

/-- `m / 10^e` in normal form. -/
def make (m : Int) (e : Nat) : Num := strip e m e

/-- An integer. -/
def ofInt (i : Int) : Num := ⟨i, 0⟩

/-- The integer this number is, if it is one. -/
def toInt? (n : Num) : Option Int := if n.exp == 0 then some n.mant else none

/-- The natural number this number is, if it is one. -/
def toNat? (n : Num) : Option Nat := match n.toInt? with | some i => if i < 0 then none else some i.toNat | none => none

/-- The nearest float. -/
def toFloat (n : Num) : Float :=
  let a := Float.ofScientific n.mant.natAbs true n.exp
  if n.mant < 0 then -a else a

private def digits (n : Nat) : Nat := (toString n).length

private def roundDiv (a b : Nat) : Nat := (2 * a + b) / (2 * b)

private def withDigits (nu de p : Nat) (k : Int) : Num :=
  let s : Int := (p : Int) - 1 - k
  let q := roundDiv (nu * 10 ^ s.toNat) (de * 10 ^ (-s).toNat)
  if s ≥ 0 then make q s.toNat else make (q * 10 ^ (-s).toNat) 0

private def shortest (nu de target : Nat) (f : Float) : Nat → Option Num
  | 0 => none
  | fuel + 1 =>
    let p := target - fuel
    let k : Int := (digits nu : Int) - digits de
    let c := withDigits nu de p k
    if c.toFloat == f then some c else shortest nu de target f fuel

/-- The shortest decimal that reads back as `f`; none for NaN and infinities. -/
def ofFloat? (f : Float) : Option Num :=
  if f.isNaN || f.isInf then none
  else if f == 0 then some ⟨0, 0⟩
  else
    let a := f.abs
    let (x, e) := a.frExp
    let m := (x * 9007199254740992.0).toUInt64.toNat
    let e2 : Int := e - 53
    let (nu, de) : Nat × Nat := if e2 ≥ 0 then (m * 2 ^ e2.toNat, 1) else (m, 2 ^ (-e2).toNat)
    let exact := if e2 ≥ 0 then make (m * 2 ^ e2.toNat) 0 else make (m * 5 ^ (-e2).toNat) (-e2).toNat
    let r := (shortest nu de 17 a 17).getD exact
    some (if f < 0 then ⟨-r.mant, r.exp⟩ else r)

/-- The decimal text of a number: plain digits, or scientific notation when more than 20 decimals would be needed. -/
def render (n : Num) : String :=
  let ds := (toString n.mant.natAbs).toList
  let sign := if n.mant < 0 then "-" else ""
  let body :=
    if n.exp == 0 then String.ofList ds
    else if n.exp > 20 then
      let lead := match ds with | c :: [] => String.singleton c | c :: rest => String.ofList (c :: '.' :: rest) | [] => "0"
      lead ++ "e" ++ toString ((ds.length : Int) - 1 - n.exp)
    else if ds.length > n.exp then
      String.ofList (ds.take (ds.length - n.exp) ++ '.' :: ds.drop (ds.length - n.exp))
    else "0." ++ String.ofList (List.replicate (n.exp - ds.length) '0' ++ ds)
  sign ++ body

end Num

/-- A JSON value; an object keeps its keys in insertion order. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : String)
  | arr (a : Array Json)
  | obj (kvs : Array (String × Json))
deriving Inhabited, BEq, Repr

namespace Json

/-- An integer. -/
def int (i : Int) : Json := .num (.ofInt i)

/-- A natural number. -/
def nat (n : Nat) : Json := .int n

/-- A float; null for NaN and infinities. Integral floats are integers. -/
def float (f : Float) : Json := match Num.ofFloat? f with | some n => .num n | none => .null

/-- An object from its members, in order. -/
def mkObj (kvs : List (String × Json)) : Json := .obj kvs.toArray

/-- A document of claim's JSON output: its version `v`, then `kvs`. -/
def doc (kvs : List (String × Json)) : Json := mkObj (("v", .int JSON_VERSION) :: kvs)

/-- An integer or null. -/
def intOrNull (i : Option Int) : Json := match i with | some i => .int i | none => .null

/-- The first member named `k` of an object. -/
def get? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj kvs => (kvs.find? fun kv => kv.1 == k).map (·.2)
  | _ => none

/-- The string of a string value. -/
def str? : Json → Option String | .str s => some s | _ => none

/-- The elements of an array value. -/
def arr? : Json → Option (Array Json) | .arr a => some a | _ => none

/-- The members of an object value, in order. -/
def obj? : Json → Option (Array (String × Json)) | .obj kvs => some kvs | _ => none

/-- The boolean of a boolean value. -/
def bool? : Json → Option Bool | .bool b => some b | _ => none

/-- The number of a number value. -/
def num? : Json → Option Num | .num n => some n | _ => none

/-- The integer of an integral number value. -/
def int? : Json → Option Int | .num n => n.toInt? | _ => none

/-- The natural number of a non-negative integral number value. -/
def nat? : Json → Option Nat | .num n => n.toNat? | _ => none

/-- The nearest float of a number value. -/
def float? : Json → Option Float | .num n => some n.toFloat | _ => none

/-- Whether the value is null. -/
def isNull : Json → Bool | .null => true | _ => false

/-- The member `k` of an object, read by `f`. -/
def field (j : Json) (k : String) (f : Json → Option α) : Option α := (j.get? k).bind f

/-- An integer, or null as none. -/
def intOrNull? (j : Json) : Option (Option Int) := if j.isNull then some none else j.int?.map some

/-- The elements of an array value, each read by `f`. -/
def list? (f : Json → Option α) (j : Json) : Option (List α) := do (← j.arr?).toList.mapM f

/-- `s` as a JSON string literal: `"` and `\`, control characters escaped, the rest as UTF-8. -/
def quote (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '"' => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | '\x08' => out := out ++ "\\b"
    | '\x0c' => out := out ++ "\\f"
    | c =>
      if c.val < 0x20 then
        let h := (Nat.toDigits 16 c.val.toNat)
        out := out ++ "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
      else out := out.push c
  return out.push '"'

/-- Compact text of a value: no spaces, object members in order. -/
def compress (j : Json) : String := go j ""
where
  go : Json → String → String
    | .null, s => s ++ "null"
    | .bool b, s => s ++ (if b then "true" else "false")
    | .num n, s => s ++ n.render
    | .str t, s => s ++ quote t
    | .arr a, s => (a.attach.foldl (init := (s.push '[', true)) fun (s, first) ⟨x, _⟩ => (go x (if first then s else s.push ','), false)).1.push ']'
    | .obj kvs, s =>
      (kvs.attach.foldl (init := (s.push '{', true)) fun (s, first) ⟨kv, _⟩ =>
        (go kv.2 ((if first then s else s.push ',') ++ quote kv.1 ++ ":"), false)).1.push '}'
  termination_by j => sizeOf j
  decreasing_by
    all_goals simp_wf
    · have := Array.sizeOf_lt_of_mem ‹_›; omega
    · have := Array.sizeOf_lt_of_mem ‹_›; have : sizeOf kv.2 < sizeOf kv := by cases kv; simp; omega
      omega

instance : ToString Json := ⟨compress⟩

private abbrev P := ReaderT (Array Char) (StateT Nat (Except (Nat × String)))

private def fail {α} (msg : String) : P α := do throw ((← get), msg)

private def peek : P (Option Char) := do return (← read)[(← get)]?

private def adv : P Unit := modify (· + 1)

private def fuel : P Nat := do return (← read).size + 1

private def skipWs : P Unit := do
  for _ in [0:← fuel] do
    match ← peek with
    | some c => if c == ' ' || c == '\t' || c == '\n' || c == '\r' then adv else break
    | none => break

private def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def lit (word : String) (v : Json) : P Json := do
  let i ← get
  for c in word.toList do
    if (← peek) == some c then adv else set i; fail s!"expected '{word}'"
  return v

private def hexVal (c : Char) : Option Nat :=
  if isDigit c then some (c.val.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.val.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.val.toNat - 55)
  else none

private def hex4 : P Nat := do
  let mut v := 0
  for _ in [0:4] do
    match (← peek).bind hexVal with
    | some d => v := v * 16 + d; adv
    | none => fail "expected 4 hex digits after \\u"
  return v

private def unicodeEscape : P Char := do
  let start := (← get) - 2
  let hi ← hex4
  if 0xD800 ≤ hi && hi < 0xDC00 then
    if (← peek) == some '\\' then adv else set start; fail "unpaired surrogate"
    if (← peek) == some 'u' then adv else set start; fail "unpaired surrogate"
    let lo ← hex4
    if 0xDC00 ≤ lo && lo < 0xE000 then return Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))
    set start; fail "unpaired surrogate"
  else if 0xDC00 ≤ hi && hi < 0xE000 then set start; fail "unpaired surrogate"
  else return Char.ofNat hi

private def string : P String := do
  let mut out := ""
  for _ in [0:← fuel] do
    match ← peek with
    | none => fail "unterminated string"
    | some '"' => adv; return out
    | some '\\' =>
      adv
      match ← peek with
      | some '"' => adv; out := out.push '"'
      | some '\\' => adv; out := out.push '\\'
      | some '/' => adv; out := out.push '/'
      | some 'b' => adv; out := out.push '\x08'
      | some 'f' => adv; out := out.push '\x0c'
      | some 'n' => adv; out := out.push '\n'
      | some 'r' => adv; out := out.push '\r'
      | some 't' => adv; out := out.push '\t'
      | some 'u' => adv; out := out.push (← unicodeEscape)
      | _ => fail "invalid escape"
    | some c => if c.val < 0x20 then fail "unescaped control character" else adv; out := out.push c
  fail "unterminated string"

private def digitRun : P (Nat × Nat) := do
  let mut v := 0
  let mut n := 0
  for _ in [0:← fuel] do
    match ← peek with
    | some c => if isDigit c then v := v * 10 + (c.val.toNat - 48); n := n + 1; adv else break
    | none => break
  return (v, n)

private def maxExponent : Nat := 4096

private def number : P Json := do
  let start ← get
  let neg := (← peek) == some '-'
  if neg then adv
  let lead ← peek
  if lead == some '0' then
    adv
    if (← peek).any isDigit then fail "leading zero in number"
  else if !lead.any isDigit then fail "expected a digit"
  let (iv, ic) ← if lead == some '0' then pure (0, 1) else digitRun
  let _ := ic
  let mut mant := iv
  let mut fracLen := 0
  if (← peek) == some '.' then
    adv
    unless (← peek).any isDigit do fail "expected a digit after '.'"
    let (fv, fc) ← digitRun
    mant := mant * 10 ^ fc + fv
    fracLen := fc
  let mut ex : Int := 0
  if (← peek) == some 'e' || (← peek) == some 'E' then
    adv
    let eneg := (← peek) == some '-'
    if eneg || (← peek) == some '+' then adv
    unless (← peek).any isDigit do fail "expected a digit in exponent"
    let (ev, _) ← digitRun
    if ev > maxExponent then set start; fail "exponent too large"
    ex := if eneg then -(ev : Int) else ev
  let net := ex - fracLen
  let n := if net ≥ 0 then Num.make (mant * 10 ^ net.toNat) 0 else Num.make mant (-net).toNat
  return .num (if neg then ⟨-n.mant, n.exp⟩ else n)

private def array (item : P Json) : P Json := do
  skipWs
  if (← peek) == some ']' then adv; return .arr #[]
  let mut acc : Array Json := #[]
  for _ in [0:← fuel] do
    acc := acc.push (← item)
    skipWs
    match ← peek with
    | some ',' => adv
    | some ']' => adv; return .arr acc
    | _ => fail "expected ',' or ']'"
  fail "unterminated array"

private def object (item : P Json) : P Json := do
  skipWs
  if (← peek) == some '}' then adv; return .obj #[]
  let mut acc : Array (String × Json) := #[]
  let mut seen : Std.HashSet String := {}
  for _ in [0:← fuel] do
    skipWs
    let at_ ← get
    unless (← peek) == some '"' do fail "expected a string key"
    adv
    let k ← string
    if seen.contains k then set at_; fail s!"duplicate key {quote k}"
    seen := seen.insert k
    skipWs
    unless (← peek) == some ':' do fail "expected ':'"
    adv
    let v ← item
    acc := acc.push (k, v)
    skipWs
    match ← peek with
    | some ',' => adv
    | some '}' => adv; return .obj acc
    | _ => fail "expected ',' or '}'"
  fail "unterminated object"

private def value : Nat → P Json
  | 0 => fail "nesting too deep"
  | d + 1 => do
    skipWs
    match ← peek with
    | none => fail "unexpected end of input"
    | some '{' => if d == 0 then fail "nesting too deep" else adv; object (value d)
    | some '[' => if d == 0 then fail "nesting too deep" else adv; array (value d)
    | some '"' => adv; return .str (← string)
    | some 't' => lit "true" (.bool true)
    | some 'f' => lit "false" (.bool false)
    | some 'n' => lit "null" .null
    | some c => if c == '-' || isDigit c then number else fail "expected a value"

/-- Containers may nest this deep. -/
def maxDepth : Nat := 512

private def position (cs : Array Char) (i : Nat) : Nat × Nat :=
  (List.range i).foldl (init := (1, 1)) fun (l, c) j => if cs[j]? == some '\n' then (l + 1, 1) else (l, c + 1)

/-- Parses one RFC 8259 value with nothing after it; errors read `message at line:column`. -/
def parse (s : String) : Except String Json :=
  let cs := s.toList.toArray
  let run : P Json := do
    let v ← value (maxDepth + 1)
    skipWs
    if (← peek).isSome then fail "unexpected trailing characters"
    return v
  match (run.run cs).run 0 with
  | .ok (v, _) => .ok v
  | .error (i, msg) => let (l, c) := position cs i; .error s!"{msg} at {l}:{c}"

end Json

end Claims
