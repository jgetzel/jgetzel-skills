import ClaimTests.Harness
import Claims.Json
import Lean.Data.Json

/-! The `json_spec` group: `Claims.Json` against `Lean.Json` on generated values, and its parser's rejections with their positions. -/

namespace Claims.Tests.Json
open Claims.Tests

abbrev Gen := StateM UInt64

def nat (n : Nat) : Gen Nat := do
  let s := (← get) * 6364136223846793005 + 1442695040888963407
  set s
  return (s >>> 33).toNat % n

def pick {α} [Inhabited α] (xs : Array α) : Gen α := return xs[(← nat xs.size)]?.getD default

def chars : Array Char :=
  #['a', 'Z', '0', ' ', '"', '\\', '/', '\n', '\r', '\t', '\x08', '\x0c', '\x01', '\x1f', '\x7f', 'é', 'ß', '日', '本', '😀'] ++ #[0x2028, 0xfeff, 0x10ffff, 0xffff, 0xe000].map Char.ofNat

def genString : Gen String := do
  let n ← nat 8
  let mut s := ""
  for _ in [0:n] do s := s.push (← pick chars)
  return s

def bigs : Array Int := #[0, 1, -1, 7, 255, 65536, 2147483647, -2147483648, 9007199254740993, 18446744073709551616, 123456789012345678901234567890]

def genNum : Gen Claims.Num := do
  match ← nat 4 with
  | 0 => return .ofInt (← pick bigs)
  | 1 => return .ofInt (((← nat 2000000 : Nat) : Int) - 1000000)
  | 2 => return Claims.Num.make (((← nat 100000 : Nat) : Int) - 50000) (← nat 8)
  | _ => return Claims.Num.make ((← pick bigs) * 1000003 + ((← nat 1000 : Nat) : Int)) (← nat 30)

def genJson : Nat → Gen Claims.Json
  | 0 => do
    match ← nat 5 with
    | 0 => return .null
    | 1 => return .bool ((← nat 2) == 0)
    | 2 | 3 => return .num (← genNum)
    | _ => return .str (← genString)
  | d + 1 => do
    match ← nat 7 with
    | 0 | 1 => genJson 0
    | 2 | 3 | 4 =>
      let n ← nat 5
      let mut a := #[]
      for _ in [0:n] do a := a.push (← genJson d)
      return .arr a
    | _ =>
      let n ← nat 5
      let mut kvs : Array (String × Claims.Json) := #[]
      for i in [0:n] do
        let k := (← genString) ++ toString i
        kvs := kvs.push (k, ← genJson d)
      return .obj kvs

partial def fromLean : Lean.Json → Claims.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (Claims.Num.make n.mantissa n.exponent)
  | .str s => .str s
  | .arr a => .arr (a.map fromLean)
  | .obj kvs => .obj (kvs.toArray.map fun (k, v) => (k, fromLean v))

partial def canon : Claims.Json → Claims.Json
  | .arr a => .arr (a.map canon)
  | .obj kvs => .obj ((kvs.map fun (k, v) => (k, canon v)).qsort fun a b => a.1 < b.1)
  | j => j

def cases (n : Nat) : List Claims.Json :=
  let (vs, _) := (do
    let mut out := []
    for _ in [0:n] do out := (← genJson 4) :: out
    return out : Gen (List Claims.Json)).run 20261217
  vs.reverse

def leanOf (s : String) : IO Lean.Json :=
  match Lean.Json.parse s with | .ok j => pure j | .error e => fail s!"Lean rejects {s.quote}: {e}"

def oursOf (s : String) : IO Claims.Json :=
  match Claims.Json.parse s with | .ok j => pure j | .error e => fail s!"we reject {s.quote}: {e}"

def test_emit_to_lean (_ : T) : IO Unit := do
  for v in cases 3000 do
    let s := v.compress
    eq (canon (fromLean (← leanOf s))) (canon v) s!"Lean reads {s.quote} differently"
    eq (← oursOf s) v s!"we read back {s.quote} differently"

def test_lean_to_parse (_ : T) : IO Unit := do
  for v in cases 3000 do
    let lv ← leanOf v.compress
    let s := lv.compress
    eq (canon (← oursOf s)) (canon (fromLean lv)) s!"we read Lean's {s.quote} differently"
    let p := lv.pretty
    eq (canon (← oursOf p)) (canon (fromLean lv)) s!"we read Lean's pretty {p.quote} differently"

def test_floats (_ : T) : IO Unit := do
  let (bits, _) := (do
    let mut out : List UInt64 := []
    for _ in [0:4000] do
      let hi ← nat 4294967296
      let lo ← nat 4294967296
      out := (hi.toUInt64 <<< 32 ||| lo.toUInt64) :: out
    return out : Gen (List UInt64)).run 7
  let fixed : List Float := [0.1, 0.2, 0.3, 3.25, 1e21, 1e-7, 5e-324, 1.7976931348623157e308, 2.2250738585072014e-308, 123456.789, 100, -0.5, 1e22, 4.35, 0.07]
  for f in fixed ++ bits.map Float.ofBits do
    if !f.isNaN && !f.isInf then
      let s := (Claims.Json.float f).compress
      match ← oursOf s with
      | .num n => unless n.toFloat == f do fail s!"{s} reads back as a different float than {f}"
      | _ => fail s!"{s} is not a number"
      eq (fromLean (← leanOf s)) (← oursOf s) s!"Lean reads {s} differently"

def test_numbers (_ : T) : IO Unit := do
  let show_ (f : Float) := (Claims.Json.float f).compress
  eq (show_ 3.25) "3.25"
  eq (show_ 0.1) "0.1"
  eq (show_ 3.0) "3"
  eq (show_ (-0.5)) "-0.5"
  eq (show_ 0.0) "0"
  eq (show_ 1e-7) "0.0000001"
  eq (show_ 1e-30) "1e-30"
  eq (show_ (0.0 / 0.0)) "null"
  eq (show_ (1.0 / 0.0)) "null"
  eq (Claims.Json.int 123456789012345678901234567890).compress "123456789012345678901234567890"
  eq (← oursOf "123456789012345678901234567890").int? (some 123456789012345678901234567890)
  eq (← oursOf "-12").int? (some (-12))
  eq (← oursOf "-12").nat? none
  eq (← oursOf "12").nat? (some 12)
  eq (← oursOf "2.0").int? (some 2)
  eq (← oursOf "1e3").int? (some 1000)
  eq (← oursOf "25e-1").int? none
  eq (← oursOf "3.25").float? (some 3.25)
  eq (← oursOf "-0").int? (some 0)
  eq (← oursOf "1.50") (← oursOf "1.5")
  eq (← oursOf "1E+2").int? (some 100)
  eq (← oursOf "0.5e1").int? (some 5)

def reject (input want : String) : IO Unit :=
  match Claims.Json.parse input with
  | .ok j => fail s!"accepted {input.quote} as {j.compress}"
  | .error e => eq e want s!"error for {input.quote}"

def test_rejects (_ : T) : IO Unit := do
  reject "" "unexpected end of input at 1:1"
  reject "  " "unexpected end of input at 1:3"
  reject "{\"a\":1,}" "expected a string key at 1:8"
  reject "[1,]" "expected a value at 1:4"
  reject "[1 2]" "expected ',' or ']' at 1:4"
  reject "[1,2" "expected ',' or ']' at 1:5"
  reject "{\"a\":1 \"b\":2}" "expected ',' or '}' at 1:8"
  reject "{\"a\":1,\"a\":2}" "duplicate key \"a\" at 1:8"
  reject "{\"a\" 1}" "expected ':' at 1:6"
  reject "{\n  \"a\": 1,\n  \"b\" 2\n}" "expected ':' at 3:7"
  reject "{1:2}" "expected a string key at 1:2"
  reject "01" "leading zero in number at 1:2"
  reject "-01" "leading zero in number at 1:3"
  reject "-" "expected a digit at 1:2"
  reject "+1" "expected a value at 1:1"
  reject ".5" "expected a value at 1:1"
  reject "1." "expected a digit after '.' at 1:3"
  reject "1e" "expected a digit in exponent at 1:3"
  reject "1e+" "expected a digit in exponent at 1:4"
  reject "[1e5000]" "exponent too large at 1:2"
  reject "NaN" "expected a value at 1:1"
  reject "Infinity" "expected a value at 1:1"
  reject "tru" "expected 'true' at 1:1"
  reject "[nul]" "expected 'null' at 1:2"
  reject "{}x" "unexpected trailing characters at 1:3"
  reject "1 2" "unexpected trailing characters at 1:3"
  reject "\"abc" "unterminated string at 1:5"
  reject "\"a\nb\"" "unescaped control character at 1:3"
  reject "\"a\x01\"" "unescaped control character at 1:3"
  reject "\"\\x\"" "invalid escape at 1:3"
  reject "\"\\u12g4\"" "expected 4 hex digits after \\u at 1:6"
  reject "\"\\ud800\"" "unpaired surrogate at 1:2"
  reject "\"\\udc00\"" "unpaired surrogate at 1:2"
  reject "\"\\ud800\\u0041\"" "unpaired surrogate at 1:2"
  reject "\"\\ud800\\ud800\"" "unpaired surrogate at 1:2"
  reject "\"x\\udfff\"" "unpaired surrogate at 1:3"
  reject "\x0b1" "expected a value at 1:1"
  reject (String.singleton (Char.ofNat 0xa0) ++ "1") "expected a value at 1:1"
  reject (String.singleton (Char.ofNat 0xfeff) ++ "1") "expected a value at 1:1"
  reject "[1,\n2,\n,3]" "expected a value at 3:1"
  reject (String.ofList (List.replicate 513 '[')) "nesting too deep at 1:513"
  reject (String.join (List.replicate 513 "{\"a\":")) "nesting too deep at 1:2561"

def nested (n : Nat) : Claims.Json := (List.replicate n ()).foldl (fun j _ => .arr #[j]) (.arr #[])

def test_accepts (_ : T) : IO Unit := do
  let ok (s : String) (want : Claims.Json) : IO Unit := do eq (← oursOf s) want s!"reading {s.quote}"
  ok " \t\r\n[ 1 ,\n2 ] \n" (.arr #[.int 1, .int 2])
  ok "{\"b\":1,\"a\":2}" (.obj #[("b", .int 1), ("a", .int 2)])
  ok "\"\\ud83d\\ude00\"" (.str "😀")
  ok "\"\\uD83D\\uDE00\"" (.str "😀")
  ok "\"\\u00e9\\u65e5\"" (.str "é日")
  ok "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\"" (.str "\"\\/\x08\x0c\n\r\t")
  ok "\"日本😀é\"" (.str "日本😀é")
  ok "\"\\u0000\"" (.str "\x00")
  ok "{}" (.obj #[])
  ok "[]" (.arr #[])
  ok "[[],{}]" (.arr #[.arr #[], .obj #[]])
  ok "true" (.bool true)
  ok "false" (.bool false)
  ok "null" .null
  ok (String.ofList (List.replicate 512 '[') ++ String.ofList (List.replicate 512 ']')) (nested 511)

def test_emit (_ : T) : IO Unit := do
  eq (Claims.Json.str "a\"b\\c\n\x01é😀\x7f/").compress "\"a\\\"b\\\\c\\n\\u0001é😀\x7f/\""
  eq (Claims.Json.mkObj [("a", .arr #[.int 1, .null]), ("b", .bool true), ("c", .str "")]).compress "{\"a\":[1,null],\"b\":true,\"c\":\"\"}"
  eq (Claims.Json.obj #[]).compress "{}"
  eq (Claims.Json.arr #[]).compress "[]"

def test_accessors (_ : T) : IO Unit := do
  let j ← oursOf "{\"name\":\"m\",\"n\":[1,2],\"o\":{\"x\":true},\"k\":7,\"busy\":3.25,\"z\":null}"
  eq (j.get? "name" >>= (·.str?)) (some "m")
  eq (j.get? "n" >>= (·.arr?)).isSome true
  eq (j.get? "o" >>= (·.obj?)).isSome true
  eq (j.get? "o" >>= (·.get? "x") >>= (·.bool?)) (some true)
  eq (j.get? "k" >>= (·.int?)) (some 7)
  eq (j.get? "busy" >>= (·.float?)) (some 3.25)
  eq (j.get? "busy" >>= (·.int?)) none
  eq (j.get? "name" >>= (·.int?)) none
  eq (j.get? "missing") none
  eq ((j.get? "z").map (·.isNull)) (some true)
  eq ((Claims.Json.arr #[]).get? "a").isNone true

def tests : List Case := [("emit_to_lean", test_emit_to_lean), ("lean_to_parse", test_lean_to_parse), ("floats", test_floats),
  ("numbers", test_numbers), ("rejects", test_rejects), ("accepts", test_accepts), ("emit", test_emit), ("accessors", test_accessors)]

end Claims.Tests.Json
