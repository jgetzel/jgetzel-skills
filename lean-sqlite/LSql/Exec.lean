import LSql.Compile
import LSql.Eval
import LSql.Parse
/-! Statements: the database's state as a value threaded through each statement (sqlite's build.c, insert.c, update.c,
delete.c, pragma.c roles). Statements run in `EStateM`, so a failed one hands back the state it reached and the pager's
statement journal undoes it; the state is never shared, so its page arrays update in place. -/
namespace LSql

/-- Where an error is reported: preparing a statement ("Parse error") or running it ("Error"). -/
inductive ErrKind where
  | parse | runtime
  deriving DecidableEq, Inhabited

structure Err where
  kind : ErrKind
  msg : String
  /-- the byte offset in the statement's text that the error points at (a compile error that has one) -/
  pos : Option Nat := none
  deriving Inhabited

def fuel0 : Nat := 100000

/-! ## Statements compiled once -/

/-- A table's scope for compiling expressions over one of its rows (columns, then the rowid, from slot 0). -/
def tableScope (t : Table) (name : String := t.name) : Scope :=
  { srcs := #[{ name, cols := t.names, affs := t.affs, colls := t.colls, base := 0, rowid := some t.cols.size }] }

/-- An expression compiled once, to run on many rows. -/
def cfn (e : CExpr) : CFn := e.compile (fun q env => runSel env q (fuel0 - 1)) (fuel0 - 1)

/-- An index with its expressions compiled once per statement: `terms` are the key terms of an expression index
(none: the column itself; an expression that does not compile is NULL), `holds` is a partial index's WHERE (an
expression that does not compile never holds). -/
structure PIdx extends Index where
  terms : Array (Option CFn)
  holds : Option CFn

/-- An index of table `t` prepared (`s`: the schema its WHERE is compiled in). -/
def PIdx.of (s : Schema) (t : Table) (ix : Index) : PIdx :=
  let compiled (s : Schema) (e : Expr) : Option CFn :=
    match (compileExpr { schema := s, scopes := [tableScope t] } e fuel0).run {} with
    | .ok ((ce, _, _), _) => some (cfn ce)
    | .error _ => none
  { toIndex := ix
    terms := if !ix.hasExprs then #[] else ix.cols.mapIdx fun i _ => (ix.exprs.getD i none).map fun e =>
      (compiled {} e).getD fun _ => .ok .null
    holds := ix.pred.map fun w => (compiled s w).getD fun _ => .ok (.int 0) }

/-- The indexes of table `t`, prepared. -/
def prepIdxs (s : Schema) (t : Table) : Array PIdx := (s.indexesOfTable t).map (PIdx.of s t)

/-- Where an INSERT's rows come from: DEFAULT VALUES, literal rows, or a query run when the statement runs. -/
inductive PSrc where
  | defaults
  | rows (rs : Array (Array Value))
  | query (cq : CSel)

/-- An INSERT compiled once: what it reads from the schema and the scopes, before it reads any row. -/
structure PInsert where
  conflict : Conflict
  t : Table
  /-- the table is a view's result columns (INSTEAD OF triggers) -/
  isView : Bool
  idxs : Array PIdx
  cks : Array (Except String CFn)
  /-- the named columns (none: the rowid), or empty when it names none -/
  targets : Array (Option Nat)
  named : Bool
  src : PSrc
  /-- each UPSERT clause with its DO UPDATE's WHERE and SET expressions (a compile error surfaces at its first use) -/
  upserts : List (Upsert × Option (Option (Except String CFn) × List (String × Except String CFn)))
  /-- each column's DEFAULT, when the statement reads them (named columns, or OR REPLACE) -/
  dflts : Array (Option (Except CErr CFn))
  hasTriggers : Bool

/-- How an UPDATE or DELETE finds its rows: the rowids a one-table core finds (update.c and delete.c's one pass), or
the rows a query reads, each its columns then its rowid (`pad`: the query has no rowid, a NULL is added). -/
inductive PRows where
  | rowids (core : CCore)
  | query (cq : CSel) (pad : Bool)

/-- An UPDATE compiled once. -/
structure PUpdate where
  conflict : Conflict
  t : Table
  isView : Bool
  idxs : Array PIdx
  cks : Array (Except String CFn)
  /-- each column's DEFAULT, under OR REPLACE -/
  dflts : Array (Option (Except CErr CFn))
  /-- each SET's column (none: the rowid) and expression -/
  targets : Array (Option Nat × CExpr)
  cfs : Array CFn
  hasTriggers : Bool
  setCols : List String
  rows : PRows

/-- A DELETE compiled once (`rows` none: every row, the trees cleared). -/
structure PDelete where
  t : Table
  isView : Bool
  idxs : Array PIdx
  hasTriggers : Bool
  rows : Option PRows

/-- A trigger body's statement compiled once. -/
inductive PStmt where
  | select (cq : CSel) (names : Array String)
  | insert (p : PInsert)
  | update (p : PUpdate)
  | delete (p : PDelete)

/-- A trigger program compiled once per statement (sqlite's TriggerPrg): its WHEN, and each body statement with its
compiled form (none: run as written, so one that does not compile raises its error when it runs). -/
structure TrigProg where
  «when» : Option (Except CErr CFn)
  body : List (Stmt × Option PStmt)

structure DB where
  pager : Pager := {}
  schema : Schema := {}
  /-- the database file; none for :memory: -/
  path : Option String := none
  /-- inside BEGIN ... COMMIT -/
  inTxn : Bool := false
  lastRowid : Int64 := 0
  changes : Int64 := 0
  totalChanges : Int64 := 0
  journalMode : String := "delete"
  /-- open savepoints, innermost first: name, the pager and schema to go back to, and whether it began the transaction -/
  savepoints : List (String × Pager × Schema × Bool) := []
  /-- inside a trigger program: the NEW/OLD scope and their row -/
  trig : Option (Scope × Row) := none
  /-- the triggers running (a trigger does not fire itself again: recursive_triggers is off) -/
  firing : List String := []
  /-- the statement is a CREATE TEMP ... -/
  inTemp : Bool := false
  /-- the statement's time ('now'), Unix milliseconds, read by the shell before it runs -/
  nowMs : Option Int64 := none
  /-- RETURNING: the rows the statement writes (new rows; deleted ones for DELETE), when collecting -/
  returned : Option (Array Row) := none
  /-- the trigger programs compiled in this statement, by trigger name -/
  progs : List (String × TrigProg) := []
  deriving Inhabited

/-- A database value with nothing in it, left in a field while the real one is out being changed (a closed constant). -/
def DB.placeholder : DB := {}

structure Result where
  names : Array String := #[]
  rows : Array Row := #[]
  deriving Inhabited

abbrev XS := EStateM Err DB

def parseErr {α : Type} (msg : String) : XS α := throw ⟨.parse, msg, none⟩
def runErr {α : Type} (msg : String) : XS α := throw ⟨.runtime, msg, none⟩
def liftP {α : Type} : Except String α → XS α
  | .ok a => pure a
  | .error e => parseErr e
/-- A compile error: a parse error with the offset it points at. -/
def liftC {α : Type} : Except CErr α → XS α
  | .ok a => pure a
  | .error e => throw ⟨.parse, e.msg, e.pos⟩
def liftR {α : Type} : Except String α → XS α
  | .ok a => pure a
  | .error e => runErr e

namespace DB

def env (db : DB) : Env := { pager := db.pager, lastRowid := db.lastRowid, changes := db.changes, totalChanges := db.totalChanges,
                              nowMs := db.nowMs, schema := db.schema }

end DB

/-! ## Reading and changing the state -/

@[inline] def schemaX : XS Schema := do return (← get).schema
/-- The scopes and frames every statement sees: a trigger program's NEW and OLD. -/
def DB.ctxScopes (db : DB) : List Scope := match db.trig with | some (sc, _) => [sc] | none => []
def DB.ctxFrames (db : DB) : Array Row := match db.trig with | some (_, r) => #[r] | none => #[]
@[inline] def envX : XS Env := do let db ← get; return { db.env with frames := db.ctxFrames }
@[inline] def scopesX : XS (List Scope) := do return (← get).ctxScopes
@[inline] def modPager (f : Pager → Pager) : XS Unit := modify fun db => { db with pager := f db.pager }
@[inline] def modSchema (f : Schema → Schema) : XS Unit := modify fun db => { db with schema := f db.schema }

def compileQ (q : Select) : XS (CSel × Array String × Array Aff) := do
  let s ← schemaX
  let ((cq, names, affs, _), _) ← liftC ((compileSelect { schema := s, scopes := ← scopesX } q fuel0).run {})
  return (cq, names, affs)

/-- Each SELECT core's loops, as EXPLAIN QUERY PLAN names them, the outermost core's last ("CORE" before each). -/
def planLines (db : DB) (q : Select) : Array String :=
  match (compileSelect { schema := db.schema, scopes := db.ctxScopes } q fuel0).run { plan := some #[] } with
  | .ok (_, st) => st.plan.getD #[]
  | .error e => #["ERROR " ++ e.msg]

/-- Runs a query: its column names and rows. -/
def query (q : Select) : XS Result := do
  let (cq, names, _) ← compileQ q
  let rows ← liftR (runSel (← envX) cq fuel0)
  return { names, rows }

/-- An expression compiled once in the statement's scopes, to run each time it is reached (a DEFAULT, a WHEN). -/
def compileConst (e : Expr) : XS (Except CErr CFn) := do
  let s ← schemaX
  return ((compileExpr { schema := s, scopes := ← scopesX } e fuel0).run {}).map fun ((c, _, _), _) => cfn c

/-- Runs an expression `compileConst` compiled (raising its compile error, if it had one). -/
def runConst (c : Except CErr CFn) : XS Value := do
  liftR ((← liftC c) (← envX))

/-- Each column's DEFAULT compiled (none: it has none). -/
def prepDefaults (t : Table) : XS (Array (Option (Except CErr CFn))) :=
  t.cols.mapM fun c => c.default.mapM compileConst

/-! ## sqlite_schema -/

def bumpCookie : XS Unit := modPager fun p => { p with schemaCookie := p.schemaCookie + 1 }

/-- The schema table's root: sqlite_schema (page 1), or sqlite_temp_schema. -/
def schemaRoot (temp : Bool) : Pgno := if temp then tempRoot else 1

/-- The stored page number of a root (temp roots as sqlite_temp_schema shows them: page numbers of their own space). -/
def storedRoot (r : Pgno) : Int64 := (if isTempPg r then r - tempBit else r).toNat.toInt64

/-- Appends a row to sqlite_schema (rowid: one past the largest). -/
def addSchemaRow (type name tbl : String) (root : Pgno) (sql : Option String) (temp : Bool := false) : XS Unit := do
  let rec_ := encodeRecord #[.text type, .text name, .text tbl, .int (storedRoot root), match sql with | some s => .text s | none => .null]
  let sr := schemaRoot temp
  modPager fun p => BTree.tableInsert p sr ((BTree.tableMaxKey p sr).getD 0 + 1) rec_
  bumpCookie

/-- The sqlite_schema rows (or sqlite_temp_schema's): rowid and columns. -/
def schemaRowsOf (p : Pager) (temp : Bool := false) : Array (Int64 × Array Value) :=
  if temp && p.tpages.isEmpty then #[] else
  BTree.foldTable p (schemaRoot temp) #[] fun acc k r => acc.push (k, decodeRecord r)

/-- Deletes the schema rows with name (or, when `byTable`, tbl_name) `n`. -/
def dropSchemaRows (n : String) (byTable : Bool) (temp : Bool := false) : XS Unit := do
  let rows := schemaRowsOf (← get).pager temp
  let ks := rows.filterMap fun (k, vs) => if nameEq (vs.getD (if byTable then 2 else 1) .null).toText n then some k else none
  modPager fun p => ks.foldl (fun p k => BTree.tableDelete p (schemaRoot temp) k) p
  bumpCookie

/-- Rewrites the schema row named `n`. -/
def updateSchemaRow (n : String) (f : Array Value → Array Value) (temp : Bool := false) : XS Unit := do
  let rows := schemaRowsOf (← get).pager temp
  let upd := rows.filterMap fun (k, vs) => if nameEq (vs.getD 1 .null).toText n then some (k, encodeRecord (f vs)) else none
  modPager fun p => upd.foldl (fun p (k, r) => BTree.tableInsert p (schemaRoot temp) k r) p
  bumpCookie

/-! ## Rows: affinity, constraints, index entries -/

/-- An index's key values for a row: its columns, or its expressions evaluated on the row. -/
def keyVals (ix : PIdx) (row : Row) : Array Value :=
  if !ix.hasExprs then ix.cols.map (row.getD · .null) else
  ix.cols.mapIdx fun i c => match ix.terms.getD i none with
    | none => row.getD c .null
    | some f => match f (({ pager := Pager.placeholder } : Env).push row) with
      | .ok v => v
      | .error _ => .null

/-- The entry of index `ix` for a row: its key values, then the rowid. -/
def indexVals (ix : PIdx) (row : Row) (rowid : Int64) : Array Value :=
  (keyVals ix row).push (.int rowid)

/-- The record stored for a table row (the INTEGER PRIMARY KEY's column is NULL: it is the rowid). -/
def recordOf (t : Table) (row : Row) : ByteArray :=
  encodeRecord (row.mapIdx fun i v => if t.ipk == some i then .null else v)

/-- The row an UPDATE replaces: its slots that the statement reads (`row`), its record and that record's fields, and
which columns the SET clauses change. -/
structure OldRow where
  row : Row
  record : ByteArray
  fields : Array (UInt64 × Nat)
  changed : Array Bool

/-- The record of an UPDATE's new row: the columns it leaves alone copied from the old record, the others encoded (a
column past the old record's end has its default). -/
def recordOver (t : Table) (row : Row) (o : OldRow) : ByteArray :=
  spliceRecord o.record o.fields t.cols.size (fun i => !o.changed.getD i true && t.ipk != some i) fun i =>
    if t.ipk == some i then .null
    else if o.changed.getD i true || i < o.fields.size then row.getD i .null
    else t.defaults.getD i .null

def tableRow (t : Table) (rowid : Int64) (rec_ : ByteArray) : Row :=
  decodeRow t.cols.size t.ipk t.reals t.defaults rowid rec_

/-- The rowid of another row with the same key in a UNIQUE index (NULLs never conflict). -/
def uniqueConflict (p : Pager) (ix : PIdx) (row : Row) (rowid : Int64) : Option Int64 :=
  let vals := keyVals ix row
  if !ix.unique || vals.any (·.isNull) then none else
  let rids := scanIndex p ix.root ix.keyInfo vals vals none
  rids.find? (· != rowid)

def uniqueMsg (t : Table) (ix : Index) : String :=
  "UNIQUE constraint failed: " ++ ", ".intercalate (ix.cols.toList.map fun c => s!"{t.name}.{(t.cols.getD c default).name}")

/-- The slots of a row (its columns, then its rowid) that its index entries read: an index's columns, or all of them for
an index on expressions or a partial one. -/
def indexNeed (t : Table) (idxs : Array PIdx) : Array Bool :=
  if idxs.any fun ix => ix.hasExprs || ix.pred.isSome then Array.replicate (t.cols.size + 1) true else
  idxs.foldl (fun m ix => ix.cols.foldl (fun m c => m.setIfInBounds c true) m) (Array.replicate (t.cols.size + 1) false)

/-- A table row's slots that `need` marks, decoded from its record (the others NULL). -/
def tableRowNeed (t : Table) (need : Array Bool) (rowid : Int64) (rec_ : ByteArray) : Row :=
  fillRow (Array.replicate (t.cols.size + 1) .null) 0 t.cols.size t.ipk t.reals t.defaults need rowid rec_

/-- Removes a row (`row`: as stored, at least the slots `indexNeed` marks) and its index entries. -/
def deleteRowOf (idxs : Array PIdx) (t : Table) (row : Row) (rowid : Int64) (p : Pager) : Pager :=
  let p := idxs.foldl (fun p ix => BTree.indexDelete p ix.keyInfo ix.root (indexVals ix row rowid)) p
  BTree.tableDelete p t.root rowid

/-- Whether an UPDATE that keeps the rowid and sets the columns `changed` leaves this index's entry as it is: the index
reads none of those columns (update.c). -/
def PIdx.keptBy (ix : PIdx) (changed : Array Bool) : Bool :=
  !ix.hasExprs && ix.pred.isNone && ix.cols.all (!changed.getD · true)

/-- Removes a row and its index entries (`need`: `indexNeed`). -/
def deleteRowN (need : Array Bool) (idxs : Array PIdx) (t : Table) (rowid : Int64) (p : Pager) : Pager :=
  match BTree.tableFind p t.root rowid with
  | none => p
  | some c => deleteRowOf idxs t (tableRowNeed t need rowid c.payload) rowid p

/-- Removes a row and its index entries. -/
def deleteRowP (idxs : Array PIdx) (t : Table) (rowid : Int64) (p : Pager) : Pager :=
  deleteRowN (indexNeed t idxs) idxs t rowid p

/-- Whether a row (its slots, then its rowid) belongs in an index: always, unless a partial index's WHERE is not true. -/
def inIndex (ix : PIdx) (env : Env) (frame : Row) : Bool :=
  match ix.holds with
  | none => true
  | some f =>
    match f (env.push frame) with
    | .ok v => v.truth? == some true
    | .error _ => false

/-- Each CHECK's name (CONSTRAINT name) or expression text, in source order, from the CREATE TABLE text. -/
def checkTexts (sql : String) : Array String :=
  go 0 default default #[] (sql.utf8ByteSize + 1)
where
  go (i : Nat) (prev2 prev : Lex.Token) (acc : Array String) : Nat → Array String
    | 0 => acc
    | f+1 =>
      let t := Lex.lexTok sql i
      if t.kind == .eof then acc else
      if t.kind == .kCHECK then
        let lp := Lex.lexTok sql t.e
        let close := matchParen lp.e 1 (sql.utf8ByteSize + 1)
        let txt := if prev2.kind == .kCONSTRAINT then (Lex.sub sql prev.s prev.e).replace "\"" "" else Lex.sub sql lp.e (close - 1)
        go close prev t (acc.push txt) f
      else go t.e prev t acc f
  matchParen (i depth : Nat) : Nat → Nat
    | 0 => i
    | f+1 =>
      let t := Lex.lexTok sql i
      if t.kind == .eof then t.e
      else if t.kind == .lp then matchParen t.e (depth + 1) f
      else if t.kind == .rp then (if depth == 1 then t.e else matchParen t.e (depth - 1) f)
      else matchParen t.e depth f

/-- A table's CHECK constraints compiled once per statement (one that does not compile fails when a row reaches it). -/
def prepChecks (s : Schema) (t : Table) : Array (Except String CFn) :=
  t.checks.toArray.map fun c =>
    ((compileExpr { schema := s, scopes := [tableScope t] } c fuel0).run {}).mapError (·.msg) |>.map fun ((ce, _, _), _) => cfn ce

/-- The first failing CHECK constraint's message for a row (with its rowid in the last slot). -/
def checkRow (t : Table) (cks : Array (Except String CFn)) (frame : Row) : XS (Option String) := do
  let mut i := 0
  for ck in cks do
    let f ← liftP ck
    let v ← liftR (f ((← envX).push frame))
    if v.truth? == some false then return some s!"CHECK constraint failed: {(checkTexts t.sql).getD i t.name}"
    i := i + 1
  return none

/-- Writes one row (constraints checked, conflicts resolved); false when OR IGNORE skipped it. -/
def writeRow (t : Table) (idxs : Array PIdx) (cks : Array (Except String CFn)) (dflts : Array (Option (Except CErr CFn))) (row : Row) (rowid : Int64) (conflict : Conflict)
    (oldRowid : Option Int64) (old : Option OldRow := none) : XS Bool := do
  -- NOT NULL
  let mut row := row
  for i in [0:t.cols.size] do
    let c := t.cols.getD i default
    if c.notNull && (row.getD i .null).isNull && t.ipk != some i then
      match conflict with
      | .ignore => return false
      | .replace =>
        match dflts.getD i none with
        | some d => row := row.setIfInBounds i (Value.applyAff c.aff (← runConst d))
        | none => runErr s!"NOT NULL constraint failed: {t.name}.{c.name}"
      | _ => runErr s!"NOT NULL constraint failed: {t.name}.{c.name}"
  if let some msg := t.strictError row then runErr msg
  if let some msg ← checkRow t cks (row.push (.int rowid)) then
    if conflict == .ignore then return false else runErr msg
  -- the rowid
  if oldRowid != some rowid then
    if (BTree.tableFind (← get).pager t.root rowid).isSome then
      match conflict with
      | .ignore => return false
      | .replace => modPager (deleteRowP idxs t rowid)
      | _ => runErr s!"UNIQUE constraint failed: {t.name}.{match t.ipk with | some i => (t.cols.getD i default).name | none => "rowid"}"
  -- an UPDATE that keeps the rowid leaves the entries of an index on columns it does not set as they are (update.c)
  let kept (ix : PIdx) : Bool := match old with
    | some o => oldRowid == some rowid && ix.keptBy o.changed
    | none => false
  -- UNIQUE indexes (a partial one only among the rows it holds)
  let frame := row.push (.int rowid)
  let holds := idxs.map fun ix => inIndex ix ({ pager := Pager.placeholder } : Env) frame
  for ix in idxs, h in holds do
    if !ix.unique || !h || kept ix then continue
    match uniqueConflict (← get).pager ix row (oldRowid.getD rowid) with
    | some other =>
      if other == rowid && oldRowid.isNone then continue
      match conflict with
      | .ignore => return false
      | .replace => modPager (deleteRowP idxs t other)
      | _ => runErr (uniqueMsg t ix.toIndex)
    | none => pure ()
  -- the old row and its index entries go (but for the entries a kept index has already; a row that keeps its rowid is
  -- not deleted, the insert replaces its cell in place), then the new row and its index entries
  match oldRowid, old with
  | some o, some o' =>
    modPager fun p =>
      let p := idxs.foldl (fun p ix =>
        if kept ix then p else BTree.indexDelete p ix.keyInfo ix.root (indexVals ix o'.row o)) p
      if o == rowid then p else BTree.tableDelete p t.root o
  | some o, none => modPager (deleteRowP idxs t o)
  | none, _ => pure ()
  let rec_ := match old with
    | some o => recordOver t row o
    | none => recordOf t row
  modPager fun p =>
    let p := BTree.tableInsert p t.root rowid rec_
    (idxs.zip holds).foldl (fun p (ix, h) =>
      if h && !kept ix then BTree.indexInsert p ix.keyInfo ix.root (indexVals ix row rowid) else p) p
  return true

/-- sqlite_sequence's value for an AUTOINCREMENT table. -/
def seqOf (s : Schema) (p : Pager) (t : Table) : Int64 :=
  match s.table? "sqlite_sequence" with
  | none => 0
  | some st => BTree.foldTable p st.root 0 fun acc _ r =>
    if nameEq (recordColumn r 0).toText t.name then (match recordColumn r 1 with | .int i => i | _ => acc) else acc

def setSeq (t : Table) (v : Int64) : XS Unit := do
  match (← schemaX).table? "sqlite_sequence" with
  | none => pure ()
  | some st =>
    modPager fun p =>
      let hit := BTree.foldTable p st.root none fun acc k r => if nameEq (recordColumn r 0).toText t.name then some k else acc
      let k := hit.getD ((BTree.tableMaxKey p st.root).getD 0 + 1)
      BTree.tableInsert p st.root k (encodeRecord #[.text t.name, .int v])

/-- A new row's rowid: one past the largest (and past sqlite_sequence's for AUTOINCREMENT). -/
def newRowid (t : Table) : XS Int64 := do
  let db ← get
  let mx := (BTree.tableMaxKey db.pager t.root).getD 0
  let mx := if t.autoinc then max mx (seqOf db.schema db.pager t) else mx
  if mx == 9223372036854775807 then runErr "database or disk is full"
  return mx + 1

/-- RETURNING: notes a row the statement wrote. -/
def noteRow (r : Row) : XS Unit := modify fun db => { db with returned := db.returned.map (·.push r) }

def setChanges (n : Int64) : XS Unit :=
  modify fun db => { db with changes := n, totalChanges := db.totalChanges + n }

/-! ## Statements -/

/-- The query of the rows a WHERE clause selects from a table: each row's columns then its rowid (none in a WITHOUT ROWID
table). -/
def matchingQ (t : Table) (name : String) (w : Option Expr) : XS CSel := do
  let cols := t.cols.toList.map fun c => ResultCol.expr (.col (some name) c.name false) none c.name
  let cols := if t.withoutRowid then cols else cols ++ [ResultCol.expr (.col (some name) "rowid" false) none "rowid"]
  let qn := "\x00" ++ (if t.temp then "temp" else "main") ++ "\x00" ++ t.name
  let q : Select := .mk false [] (.select false cols (some (.table qn (some name))) [] w [] none) [] [] none none
  let (cq, _, _) ← compileQ q
  return cq

/-- The core that finds the rowids of the rows a WHERE clause selects from a rowid table, as sqlite's update.c and
delete.c find them: the WHERE's conjuncts compiled over the table's row and an access path chosen from them; no SELECT is
built and compiled. -/
def rowidsCore (t : Table) (name : String) (w : Option Expr) : XS CCore := do
  let s ← schemaX
  let n := t.cols.size
  let cenv : CEnv := { schema := s, scopes := tableScope t name :: (← scopesX) }
  let (conds, _) ← liftC ((compileList cenv (match w with | some w => conjuncts w 64 | none => []) fuel0).run {})
  let conds := conds.map (·.1)
  -- the conditions that read no column are checked once, the others on each row
  let (pre, onRow) := conds.partition fun c => let (ss, corr) := slotsOf c 64; ss.isEmpty && !corr
  let src := CSource.table t.root n t.ipk t.reals t.defaults 0
    (chooseAccess t (s.indexesOfTable t) 0 conds) false false #[] #[]
  return CCore.select #[src] pre #[onRow] #[] #[] none #[.col 0 n] #[.binary] #[] #[] false false (n + 1) #[]

/-- The rowids `rowidsCore`'s core finds. -/
def runRowids (core : CCore) : XS (Array Int64) := do
  let env ← envX
  let core ← liftR (hoistCore env core fuel0)
  liftR (runCore env none none core fuel0 #[] (fun _ => false) fun ks r => do
    let (r, _) ← r ()
    pure (match r.getD 0 .null with | .int k => ks.push k | _ => ks))

/-- The rows a `PRows.query` reads. -/
def runRowsQ (cq : CSel) (pad : Bool) : XS (Array Row) := do
  let rows ← liftR (runSel (← envX) cq fuel0)
  return if pad then rows.map (·.push .null) else rows

/-! ### WITHOUT ROWID tables: an index-format tree whose records are the key columns, then the rest -/

def worVals (t : Table) (row : Row) : Array Value := t.layout.map (row.getD · .null)
def worKey (t : Table) (row : Row) : ByteArray := encodeRecord (t.pkCols.map (row.getD · .null))
def worRowOf (t : Table) (r : ByteArray) : Row := worRow t.cols.size t.layout t.reals t.defaults r

/-- An index's entry for a row: its columns, then the rowid (or, on a WITHOUT ROWID table, the key columns it lacks). -/
def entryVals (ix : PIdx) (row : Row) (rowid : Int64) : Array Value :=
  if ix.tail.isEmpty then (keyVals ix row).push (.int rowid)
  else keyVals ix row ++ ix.tail.map (row.getD · .null)

/-- The row of a WITHOUT ROWID table with the key of `row`. -/
def worFind (p : Pager) (t : Table) (row : Row) : Option Row :=
  let key := t.pkCols.map (row.getD · .null)
  match (BTree.Cursor.seekKey p t.pkKeyInfo t.root key).key p with
  | some r => if cmpRecordProbe t.pkKeyInfo r key == .eq then some (worRowOf t r) else none
  | none => none

def worDeleteP (idxs : Array PIdx) (t : Table) (row : Row) (p : Pager) : Pager :=
  let p := idxs.foldl (fun p ix => BTree.indexDelete p ix.keyInfo ix.root (entryVals ix row 0)) p
  BTree.indexDelete p t.pkKeyInfo t.root (worVals t row)

def pkMsg (t : Table) : String :=
  "UNIQUE constraint failed: " ++ ", ".intercalate (t.pkCols.toList.map fun c => s!"{t.name}.{(t.cols.getD c default).name}")

/-- Writes a row of a WITHOUT ROWID table, as writeRow does a rowid table's; `old`: the row it replaces. -/
def writeRowWor (t : Table) (idxs : Array PIdx) (cks : Array (Except String CFn)) (dflts : Array (Option (Except CErr CFn))) (row : Row) (conflict : Conflict) (old : Option Row) : XS Bool := do
  let mut row := row
  for i in [0:t.cols.size] do
    let c := t.cols.getD i default
    if c.notNull && (row.getD i .null).isNull then
      match conflict with
      | .ignore => return false
      | .replace =>
        match dflts.getD i none with
        | some d => row := row.setIfInBounds i (Value.applyAff c.aff (← runConst d))
        | none => runErr s!"NOT NULL constraint failed: {t.name}.{c.name}"
      | _ => runErr s!"NOT NULL constraint failed: {t.name}.{c.name}"
  if let some msg := t.strictError row then runErr msg
  if let some msg ← checkRow t cks row then
    if conflict == .ignore then return false else runErr msg
  let isOld (r : Row) : Bool := match old with
    | some o => cmpRecords t.pkKeyInfo (worKey t o) (worKey t r) == .eq
    | none => false
  -- the key
  if !isOld row then
    if let some other := worFind (← get).pager t row then
      match conflict with
      | .ignore => return false
      | .replace => modPager (worDeleteP idxs t other)
      | _ => runErr (pkMsg t)
  -- UNIQUE indexes: an entry with the same values names its row by the key columns
  for ix in idxs do
    if !ix.unique || !inIndex ix ({ pager := Pager.placeholder } : Env) row then continue
    let vals := keyVals ix row
    if vals.any (·.isNull) then continue
    let p := (← get).pager
    match (BTree.Cursor.seekKey p ix.keyInfo ix.root vals).key p with
    | some e =>
      if cmpRecordProbe { ix.keyInfo with limit := ix.cols.size } e vals == .eq then
        let fs := decodeRecord e
        let orow := ix.cols.size.fold (fun k _ (r : Row) => r.setIfInBounds (ix.cols.getD k 0) (fs.getD k .null))
          (Array.replicate (t.cols.size + 1) .null)
        let orow := ix.tail.size.fold (fun k _ (r : Row) => r.setIfInBounds (ix.tail.getD k 0) (fs.getD (ix.cols.size + k) .null)) orow
        if !isOld orow && !(cmpRecords t.pkKeyInfo (worKey t orow) (worKey t row) == .eq && old.isNone && false) then
          match conflict with
          | .ignore => return false
          | .replace => match worFind (← get).pager t orow with
            | some full => modPager (worDeleteP idxs t full)
            | none => pure ()
          | _ => runErr (uniqueMsg t ix.toIndex)
    | none => pure ()
  if let some o := old then modPager (worDeleteP idxs t o)
  let ins := idxs.filter fun ix => inIndex ix ({ pager := Pager.placeholder } : Env) row
  modPager fun p =>
    let p := BTree.indexInsert p t.pkKeyInfo t.root (worVals t row)
    ins.foldl (fun p ix => BTree.indexInsert p ix.keyInfo ix.root (entryVals ix row 0)) p
  return true

/-! ### Triggers -/

/-- The scope of a trigger program on table `t`: NEW, then OLD (each the table's columns and rowid). -/
def trigScope (t : Table) : Scope :=
  let n := t.cols.size
  let src (name : String) (base : Nat) : SrcInfo :=
    { name, cols := t.names, affs := t.affs, colls := t.colls, base, rowid := some (base + n) }
  { srcs := #[src "new" 0, src "old" (n + 1)] }

def evMatch (te ev : TriggerEvent) (setCols : List String) : Bool :=
  match te, ev with
  | .insert, .insert | .delete, .delete => true
  | .update ocols, .update _ => ocols.isEmpty || ocols.any fun c => setCols.any (nameEq · c)
  | _, _ => false

def isIgnore (e : Err) : Bool := e.msg.startsWith "\x01RAISE:IGNORE"

/-- A view as a table of its result columns (for INSTEAD OF triggers). -/
def viewTable (v : View) : XS Table := do
  let (_, names, affs) ← compileQ v.q
  let names := if v.cols.isEmpty then names else v.cols.toArray
  return { name := v.name, root := 0, sql := v.sql,
           cols := names.mapIdx fun i n => { name := n, aff := (affs.getD i .none) : Column } }

/-- The UPSERT clause a row conflicts under, and the existing row it conflicts with (rowid tables). -/
def upsertConflict {α : Type} (t : Table) (idxs : Array PIdx) (us : List (Upsert × α)) (row : Row) (rowid : Int64)
    (hasRowid : Bool) : XS (Option ((Upsert × α) × Row)) := do
  let p := (← get).pager
  let byRowid : Option Row := if !hasRowid then none else
    (BTree.tableFind p t.root rowid).map fun c => tableRow t rowid c.payload
  let byIndex (ix : PIdx) : Option Row := (uniqueConflict p ix row rowid).bind fun o =>
    (BTree.tableFind p t.root o).map fun c => tableRow t o c.payload
  for ua in us do
    let u := ua.1
    if u.target.isEmpty then
      if let some r := byRowid then return some (ua, r)
      for ix in idxs do
        if let some r := byIndex ix then return some (ua, r)
    else
      let tcols ← u.target.toArray.mapM fun ic => match t.colIndex? ic.name with
        | some i => pure i
        | none => parseErr s!"no such column: {ic.name}"
      if tcols.size == 1 && t.ipk == tcols[0]? then
        if let some r := byRowid then return some (ua, r)
      else
        match idxs.find? (fun ix => ix.unique && ix.cols.size == tcols.size && tcols.all ix.cols.contains) with
        | some ix => if let some r := byIndex ix then return some (ua, r)
        | none => parseErr "ON CONFLICT clause does not match any PRIMARY KEY or UNIQUE constraint"
  return none

/-- A name as sqlite writes it in generated SQL: quoted unless a plain identifier. -/
def quoteName (s : String) : String :=
  let plain := !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_') && !(s.toList.headD '0').isDigit
  if plain then s else "\"" ++ s.replace "\"" "\"\"" ++ "\""

/-- The columns of a CREATE INDEX or PRIMARY KEY / UNIQUE list must exist (the error points at the one that does not). -/
def checkIndexedCols (exists_ : String → Bool) (cols : List IndexedCol) : XS Unit := do
  for ic in cols do
    if ic.expr.isNone && !exists_ ic.name then throw ⟨.parse, s!"no such column: {ic.name}", ic.pos⟩

def createIndexOn (t : Table) (name : String) (cols : List IndexedCol) (unique : Bool) (sql : Option String)
    (pred : Option Expr) : XS Unit := do
  checkIndexedCols (t.colIndex? · |>.isSome) cols
  -- an expression term and the WHERE are compiled over the table's row now
  let s ← schemaX
  for e in (cols.filterMap (·.expr)) ++ pred.toList do
    let _ ← liftC ((compileExpr { schema := s, scopes := [tableScope t] } e fuel0).run {})
  let (ns, cs, ds) ← liftP (indexCols t cols)
  let p0 := (← get).pager
  let s0 ← schemaX
  -- on a WITHOUT ROWID table an entry ends with the key columns it lacks, not a rowid
  let tail := if t.withoutRowid then t.pkCols.filter (!ns.contains ·) else #[]
  let exprs := cols.toArray.map (·.expr)
  let ix0 : Index := { name, table := t.name, root := 0, cols := ns, colls := cs, desc := ds, unique, sql, pred, tail, exprs }
  -- the columns a plain index reads; a partial or expression index reads them all
  let need := Array.replicate (t.cols.size + 1) (pred.isSome || ix0.hasExprs)
  let need := ns.foldl (fun m c => m.setIfInBounds c true) (need.setIfInBounds t.cols.size true)
  let rows := if t.withoutRowid then BTree.foldIndex p0 t.root #[] fun acc r => acc.push (worRow t.cols.size t.layout t.reals t.defaults r)
    else
      let blank : Row := Array.replicate (t.cols.size + 1) .null
      BTree.foldTable p0 t.root #[] fun acc k r => acc.push (fillRow blank 0 t.cols.size t.ipk t.reals t.defaults need k r)
  -- a partial index holds the rows its WHERE accepts
  let px0 := PIdx.of s0 t ix0
  let rows := if pred.isNone then rows else rows.filter fun r => inIndex px0 ({ pager := Pager.placeholder } : Env) r
  -- a UNIQUE index on rows that repeat a key fails before anything is written
  if unique then
    let keys := rows.filterMap fun r =>
      let vs := keyVals px0 r
      if vs.any (·.isNull) then none else some vs
    let sorted := sortBy keys (cmpRowsColl cs)
    let dup := (List.range (sorted.size - 1)).any fun i =>
      cmpRowsColl cs (sorted.getD i #[]) (sorted.getD (i+1) #[]) == .eq
    if dup then runErr ("UNIQUE constraint failed: " ++ ", ".intercalate (ns.toList.map fun c => s!"{t.name}.{(t.cols.getD c default).name}"))
  let root ← modifyGet fun db => let (r, p) := BTree.create db.pager .index t.temp; (r, { db with pager := p })
  let ix : Index := { name, table := t.name, root, cols := ns, colls := cs, desc := ds, unique, sql, pred, tail, exprs, temp := t.temp }
  let ki := ix.keyInfo
  -- entries in key order, so each lands at the end of the last leaf
  let vals := sortBy (rows.map fun r => entryVals { px0 with toIndex := ix } r (match r.getD t.cols.size .null with | .int k => k | _ => 0)) (cmpEntries ki)
  let vals := vals.foldl (fun acc v => match acc.back? with
    | some prev => if cmpEntries ki prev v == .eq then acc else acc.push v
    | none => acc.push v) #[]
  modPager fun p => BTree.indexBuild p root (vals.map encodeRecord)
  addSchemaRow "index" name t.name root sql t.temp
  modSchema fun s => { s with indexes := s.indexes.push ix }

def createTable (name : String) (ifNotExists : Bool) (cols : List ColumnDef) (cons : List TableConstraint)
    (withoutRowid : Bool) (sql : String) : XS Unit := do
  let s ← schemaX
  let temp := (← get).inTemp
  -- a temp table may share a main object's name (it hides it)
  let taken := if temp then s.tables.any (fun t => t.temp && nameEq t.name name) || s.views.any (fun v => v.temp && nameEq v.name name)
    else s.exists? name
  if taken || nameEq name "sqlite_schema" || nameEq name "sqlite_master" then
    if ifNotExists then return
    if (s.index? name).isSome then parseErr s!"there is already an index named {name}"
    parseErr s!"table {name} already exists"
  if temp then modPager Pager.ensureTemp
  let colNames := cols.map (·.name)
  for c in colNames do
    if (colNames.filter (nameEq · c)).length > 1 then parseErr s!"duplicate column name: {c}"
  for c in cons do
    match c with
    | .primaryKey ics _ | .unique ics => checkIndexedCols (fun n => colNames.any (nameEq · n)) ics
    | _ => pure ()
  let (t0, autos) ← liftP (tableOfDef name 0 cols cons sql withoutRowid)
  -- CHECKs compile over the new table's row, DEFAULTs over no row
  for c in cols do
    for e in c.check do
      let _ ← liftC ((compileExpr { schema := s, scopes := [tableScope t0] } e fuel0).run {})
    if let some d := c.default then
      match (compileExpr { schema := s, scopes := [] } d fuel0).run {} with
      | .ok _ => pure ()
      | .error _ => parseErr s!"default value of column [{c.name}] is not constant"
  for c in cons do
    if let .check e := c then
      let _ ← liftC ((compileExpr { schema := s, scopes := [tableScope t0] } e fuel0).run {})
  -- sqlite_sequence first, for the first AUTOINCREMENT table
  if t0.autoinc && (s.table? "sqlite_sequence").isNone then
    let r ← modifyGet fun db => let (r, p) := BTree.create db.pager .table; (r, { db with pager := p })
    addSchemaRow "table" "sqlite_sequence" "sqlite_sequence" r (some "CREATE TABLE sqlite_sequence(name,seq)")
    let seqT : Table := { name := "sqlite_sequence", root := r, cols := #[{ name := "name" }, { name := "seq" }],
                          sql := "CREATE TABLE sqlite_sequence(name,seq)" }
    modSchema fun s => { s with tables := s.tables.push seqT }
  let root ← modifyGet fun db => let (r, p) := BTree.create db.pager (if withoutRowid then .index else .table) temp; (r, { db with pager := p })
  let t := { t0 with root, temp }
  addSchemaRow "table" name name root (some sql) temp
  modSchema fun s => { s with tables := s.tables.push t }
  let mut k := 0
  for (ics, _) in autos do
    k := k + 1
    createIndexOn t s!"sqlite_autoindex_{name}_{k}" ics true none none

def dropTable (name : String) (ifExists : Bool) : XS Unit := do
  let s ← schemaX
  let some t := s.table? name
    | if ifExists then return else parseErr s!"no such table: {name}"
  if nameEq name "sqlite_sequence" || nameEq name "sqlite_schema" then parseErr s!"table {name} may not be dropped"
  let idxs := s.indexesOfTable t
  modPager fun p => BTree.drop (idxs.foldl (fun p ix => BTree.drop p ix.root) p) t.root
  dropSchemaRows t.name true t.temp
  -- its sqlite_sequence row goes too
  if let some st := s.table? "sqlite_sequence" then
    modPager fun p =>
      let ks := BTree.foldTable p st.root #[] fun acc k r => if nameEq (recordColumn r 0).toText t.name then acc.push k else acc
      ks.foldl (fun p k => BTree.tableDelete p st.root k) p
  modSchema fun s => { s with tables := s.tables.filter (fun x => !(nameEq x.name t.name && x.temp == t.temp)),
                              indexes := s.indexes.filter (fun x => !(nameEq x.table t.name && x.temp == t.temp)),
                              triggers := s.triggers.filter (fun x => !(nameEq x.table t.name && x.temp == t.temp)) }

/-- The span of the `k`th token of `s`. -/
def nthTokenSpan (s : String) (k : Nat) : Nat × Nat :=
  go 0 (s.utf8ByteSize + 1) k
where
  go (i : Nat) : Nat → Nat → Nat × Nat
    | 0, _ => (i, i)
    | _, 0 => let t := Lex.lexTok s i; (t.s, t.e)
    | f+1, k+1 => go (Lex.lexTok s i).e f k

/-- Replaces bytes [a, b) of `s`. -/
def splice (s : String) (a b : Nat) (r : String) : String :=
  Lex.sub s 0 a ++ r ++ Lex.sub s b s.utf8ByteSize

/-- The span of the token after `ON` in a CREATE INDEX. -/
def onTableSpan (s : String) : Nat × Nat :=
  go 0 false (s.utf8ByteSize + 1)
where
  go (i : Nat) (afterOn : Bool) : Nat → Nat × Nat
    | 0 => (i, i)
    | f+1 =>
      let t := Lex.lexTok s i
      if t.kind == .eof then (i, i) else
      if afterOn then (t.s, t.e) else go t.e (t.kind == .kON) f

def dq (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""

def alterRename (tn new : String) : XS Unit := do
  let s ← schemaX
  let some t := s.table? tn | parseErr s!"no such table: {tn}"
  if s.exists? new then parseErr s!"there is already another table or index with this name: {new}"
  -- CREATE TABLE "new"(...): the name is the third token
  let (a, b) := nthTokenSpan t.sql 2
  let sql := splice t.sql a b (dq new)
  updateSchemaRow t.name (fun vs => #[vs.getD 0 .null, .text new, .text new, vs.getD 3 .null, .text sql]) t.temp
  let renameOn (s : String) : String := let (a, b) := onTableSpan s; splice s a b (dq new)
  for ix in s.indexesOf t.name do
    updateSchemaRow ix.name fun vs =>
      #[vs.getD 0 .null, vs.getD 1 .null, .text new, vs.getD 3 .null, match ix.sql with | some q => .text (renameOn q) | none => .null]
  modSchema fun s =>
    { s with tables := s.tables.map (fun x => if nameEq x.name tn then { x with name := new, sql := sql } else x),
             indexes := s.indexes.map fun ix => if nameEq ix.table tn then { ix with table := new, sql := ix.sql.map renameOn } else ix }

def alterAdd (tn : String) (cd : ColumnDef) (colText : String) : XS Unit := do
  let s ← schemaX
  let some t := s.table? tn | parseErr s!"no such table: {tn}"
  if (t.colIndex? cd.name).isSome then parseErr s!"duplicate column name: {cd.name}"
  if cd.primaryKey then parseErr "Cannot add a PRIMARY KEY column"
  if cd.unique then parseErr "Cannot add a UNIQUE column"
  let notNullMsg := "Cannot add a NOT NULL column with default value NULL"
  let refusal : Option String := match cd.default with
    | none | some (.lit .null) => if cd.notNull then some notNullMsg else none
    | some e => if (constDefault? e).isNone then some "Cannot add a column with non-constant default" else none
  if let some m := refusal then
    if !(BTree.Cursor.first (← get).pager t.root).atEnd then runErr m
  -- the column's text goes before the last ")"
  let close := (List.range t.sql.utf8ByteSize).foldl (fun acc i => if Lex.byteAt t.sql i == 41 then i else acc) t.sql.utf8ByteSize
  let sql := splice t.sql close close (", " ++ colText)
  let col : Column := { name := cd.name, type := cd.type, aff := Aff.ofType cd.type, notNull := cd.notNull,
                        default := cd.default, coll := (cd.collate.bind Collation.ofName?).getD .binary }
  updateSchemaRow t.name (fun vs => vs.setIfInBounds 4 (.text sql)) t.temp
  modSchema fun s => { s with tables := s.tables.map fun x => if nameEq x.name tn then { x.withCols (x.cols.push col) with sql := sql } else x }

def pragma (name : String) (value : Option String) : XS Result := do
  let n := lowerAscii name
  let db ← get
  let s := db.schema
  let one (col : String) (v : Value) : Result := { names := #[col], rows := #[#[v]] }
  if let some arg := value then
    if let some (names, rows) := schemaPragma s n arg then return { names, rows }
  match n, value with
  | "table_info", some tn =>
    match s.table? tn with
    | none => return {}
    | some t =>
      let pkCols := t.cols.toList.zipIdx.filter (·.1.pk) |>.map (·.2)
      let rows := t.cols.mapIdx fun i c =>
        -- sqlite keeps its standard type names (sqlite3StdType) in upper case
        let ty := if ["ANY", "BLOB", "INT", "INTEGER", "REAL", "TEXT"].contains (upperAscii c.type) then upperAscii c.type else c.type
        #[.int i.toInt64, .text c.name, .text ty, .int (if c.notNull then 1 else 0), defaultText c.default,
          .int (match pkCols.idxOf? i with | some k => (k + 1).toInt64 | none => 0)]
      return { names := #["cid", "name", "type", "notnull", "dflt_value", "pk"], rows }
  | "index_list", some tn =>
    let idxs := (s.indexesOf tn).reverse
    let rows := idxs.mapIdx fun i ix =>
      #[.int i.toInt64, .text ix.name, .int (if ix.unique then 1 else 0),
        .text (if ix.sql.isSome then "c" else if isPkIndex s ix then "pk" else "u"), .int (if ix.pred.isSome then 1 else 0)]
    return { names := #["seq", "name", "unique", "origin", "partial"], rows }
  | "index_info", some iname =>
    match s.index? iname with
    | none => return {}
    | some ix =>
      let t := s.table? ix.table
      let rows := ix.cols.mapIdx fun i c => #[.int i.toInt64, .int c.toInt64,
        .text ((t.map fun t => (t.cols.getD c default).name).getD "")]
      return { names := #["seqno", "cid", "name"], rows }
  | "user_version", none => return one "user_version" (.int db.pager.userVersion.toNat.toInt64)
  | "user_version", some v =>
    modPager fun p => { p with userVersion := (Num.atoi64 v).value.toNatClampNeg.toUInt32 }
    return {}
  | "schema_version", none => return one "schema_version" (.int db.pager.schemaCookie.toNat.toInt64)
  | "page_size", _ => return one "page_size" (.int db.pager.geo.pageSize.toInt64)
  | "page_count", _ => return one "page_count" (.int db.pager.pages.size.toInt64)
  | "freelist_count", _ => return one "freelist_count" (.int db.pager.free.size.toInt64)
  | "encoding", _ => return one "encoding" (.text "UTF-8")
  | "journal_mode", v =>
    let mode := if db.path.isNone then "memory" else (v.map lowerAscii).getD db.journalMode
    modify fun db => { db with journalMode := mode }
    return one "journal_mode" (.text mode)
  | "foreign_keys", none => return one "foreign_keys" (.int 0)
  | _, _ => return {}

/-- The schema from sqlite_schema's rows (each object's CREATE statement parsed again). -/
def schemaOf (p : Pager) : Except Err Schema := do
  let rows := (schemaRowsOf p).map (fun r => (r, false)) ++ (schemaRowsOf p true).map (fun r => (r, true))
  let mut sch : Schema := {}
  let mut autos : Array (Table × List (List IndexedCol × Bool)) := #[]
  let err (m : String) : Except Err Unit := .error ⟨.parse, m, none⟩
  for ((_, vs), temp) in rows do
    let type := (vs.getD 0 .null).toText
    let name := (vs.getD 1 .null).toText
    let tbl := (vs.getD 2 .null).toText
    let root := match vs.getD 3 .null with | .int r => (if temp then tempBit else 0) + r.toNatClampNeg.toUInt32 | _ => 0
    match vs.getD 4 .null with
    | .text s =>
      match Parse.parseNext s 0 with
      | .ok (some (.createTable n _ cols cons wr txt, _)) =>
        match tableOfDef n root cols cons txt wr with
        | .ok (t, au) =>
          let t := { t with sql := s, temp }
          sch := { sch with tables := sch.tables.push t }
          autos := autos.push (t, au)
        | .error e => err e
      | .ok (some (.createIndex n tn cols unique _ pred _, _)) =>
        match sch.table? tn with
        | some t =>
          match indexCols t cols with
          | .ok (ns, cs, ds) =>
            let tail := if t.withoutRowid then t.pkCols.filter (!ns.contains ·) else #[]
            sch := { sch with indexes := sch.indexes.push { name := n, table := t.name, root, cols := ns, colls := cs,
                                                            desc := ds, unique, sql := some s, pred, tail,
                                                            exprs := cols.toArray.map (·.expr), temp } }
          | .error e => err e
        | none => err s!"malformed database schema ({name}) - no such table: {tn}"
      | .ok (some (.createView n _ cols q _, _)) =>
        sch := { sch with views := sch.views.push { name := n, cols, q, sql := s, temp } }
      | .ok (some (.createTrigger n _ tm ev _ w body _, _)) =>
        sch := { sch with triggers := sch.triggers.push { name := n, table := tbl, timing := tm, event := ev, «when» := w, body, sql := s, temp } }
      | .ok _ => err s!"malformed database schema ({name})"
      | .error e => err s!"malformed database schema ({name}) - {e.msg}"
    | _ =>
      -- an automatic index: sqlite_autoindex_T_N is its table's Nth
      if type == "index" then
        if let some (t, au) := autos.find? (nameEq ·.1.name tbl) then
          let k := ((name.splitOn "_").getLast?.bind String.toNat?).getD 1
          if let some (ics, _) := au[k - 1]? then
            match indexCols t ics with
            | .ok (ns, cs, ds) =>
              let tail := if t.withoutRowid then t.pkCols.filter (!ns.contains ·) else #[]
              sch := { sch with indexes := sch.indexes.push { name, table := t.name, root, cols := ns, colls := cs,
                                                              desc := ds, unique := true, sql := none, tail, temp } }
            | .error e => err e
  return sch


/-- `sql` with every identifier naming `old` replaced by `new` (ALTER TABLE RENAME COLUMN). -/
def renameIdent (sql old new : String) : String :=
  go 0 "" (sql.utf8ByteSize + 1)
where
  go (i : Nat) (acc : String) : Nat → String
    | 0 => acc ++ Lex.sub sql i sql.utf8ByteSize
    | f+1 =>
      let t := Lex.lexTok sql i
      if t.kind == .eof then acc ++ Lex.sub sql i sql.utf8ByteSize else
      let gap := Lex.sub sql i t.s
      let txt := Lex.sub sql t.s t.e
      let isName := Parse.isIdKind t.kind && nameEq (Parse.nameOf sql t) old
      go t.e (acc ++ gap ++ (if isName then new else txt)) f

/-- A CREATE TABLE's text without column `c`'s definition (and the comma before it, or after it when first). -/
def dropColumnSql (sql c : String) : String :=
  -- the column definitions: spans between commas at depth 1
  let (segs, _, _, _) := (List.range (sql.utf8ByteSize + 1)).foldl (fun (acc : Array (Nat × Nat) × Nat × Nat × Nat) _ =>
    let (segs, i, depth, start) := acc
    let t := Lex.lexTok sql i
    if t.kind == .eof then acc else
    match t.kind with
    | .lp => (segs, t.e, depth + 1, if depth == 0 then t.e else start)
    | .rp => if depth == 1 then (segs.push (start, t.s), t.e, 0, start) else (segs, t.e, depth - 1, start)
    | .comma => if depth == 1 then (segs.push (start, t.s), t.e, depth, t.e) else (segs, t.e, depth, start)
    | _ => (segs, t.e, depth, start)) (#[], 0, 0, 0)
  let isCol (a : Nat) : Bool :=
    let t := Lex.lexTok sql a
    Parse.isIdKind t.kind && nameEq (Parse.nameOf sql t) c
  match segs.findIdx? (fun (a, _) => isCol a) with
  | none => sql
  | some k =>
    let (a, b) := segs.getD k (0, 0)
    if k > 0 then
      -- from the comma that ends the previous definition
      let (_, pb) := segs.getD (k - 1) (0, 0)
      splice sql pb b ""
    else
      match segs[k+1]? with
      | some (na, _) => splice sql a (Lex.lexTok sql na).s ""
      | none => sql

def reloadSchema : XS Unit := do
  match schemaOf (← get).pager with
  | .ok sch => modify fun db => { db with schema := sch }
  | .error e => throw e

def renameColumn (tn old new : String) : XS Unit := do
  let s ← schemaX
  let some t := s.table? tn | parseErr s!"no such table: {tn}"
  if (t.colIndex? old).isNone then parseErr s!"no such column: \"{old}\""
  if (t.colIndex? new).isSome then parseErr s!"duplicate column name: {new}"
  -- every stored statement of the table's objects names the column anew
  let rows := schemaRowsOf (← get).pager t.temp
  let upd := rows.filterMap fun (k, vs) =>
    if nameEq (vs.getD 2 .null).toText t.name then
      match vs.getD 4 .null with
      | .text q => some (k, vs.setIfInBounds 4 (.text (renameIdent q old (quoteName new))))
      | _ => none
    else none
  modPager fun p => upd.foldl (fun p (k, vs) => BTree.tableInsert p (schemaRoot t.temp) k (encodeRecord vs)) p
  bumpCookie
  reloadSchema

def dropColumn (tn c : String) : XS Unit := do
  let s ← schemaX
  let some t := s.table? tn | parseErr s!"no such table: {tn}"
  let some i := t.colIndex? c | parseErr s!"no such column: \"{c}\""
  let cname := (t.cols.getD i default).name
  if (t.cols.getD i default).pk then parseErr s!"cannot drop PRIMARY KEY column: \"{cname}\""
  if (s.indexesOf t.name).any (fun ix => ix.sql.isNone && ix.cols.contains i) then parseErr s!"cannot drop UNIQUE column: \"{cname}\""
  if t.cols.size == 1 then parseErr s!"cannot drop column \"{cname}\": no other columns exist"
  if let some ix := (s.indexesOf t.name).find? (fun ix => !ix.hasExprs && ix.cols.contains i) then
    runErr s!"error in index {ix.name} after drop column: no such column: {cname}"
  let sql := dropColumnSql t.sql c
  -- every row loses the field
  let p := (← get).pager
  if t.withoutRowid then
    let j := (t.layout.findIdx? (· == i)).getD 0
    let recs := BTree.foldIndex p t.root #[] fun acc r => acc.push ((decodeRecord r).eraseIdxIfInBounds j)
    modPager fun p => recs.foldl (fun p r => BTree.indexInsert p t.pkKeyInfo t.root r) (BTree.clear p t.root)
  else
    let recs := BTree.foldTable p t.root #[] fun acc k r => acc.push (k, encodeRecord ((decodeRecord r).eraseIdxIfInBounds i))
    modPager fun p => recs.foldl (fun p (k, r) => BTree.tableInsert p t.root k r) p
  updateSchemaRow t.name (fun vs => vs.setIfInBounds 4 (.text sql)) t.temp
  reloadSchema

/-- The rows of a VALUES list whose terms are all literals and whose rows are as wide as the first: what running it gives. -/
def literalRows (vs : List (List Expr)) : Option (Array (Array Value)) :=
  match vs with
  | [] => none
  | r0 :: _ =>
    vs.toArray.mapM fun r => do
      let row ← r.toArray.mapM fun | .lit v => some v | _ => none
      if row.size == r0.length then some row else none

/-- Compiles an INSERT (`insert` runs it). -/
def prepInsert (conflict : Conflict) (qtn : String) (cols : List String) (src : InsertSource) (upserts : List Upsert) :
    XS PInsert := do
  let tn := (Schema.splitQual qtn).2
  let s ← schemaX
  if nameEq tn "sqlite_schema" || nameEq tn "sqlite_master" then parseErr s!"table {tn} may not be modified"
  let (t, isView) ← match s.table? qtn with
    | some t => pure (t, false)
    | none => match s.view? qtn with
      | some v =>
        if !s.triggers.any (fun tr => nameEq tr.table tn && tr.timing == .insteadOf && tr.event == .insert) then
          parseErr s!"cannot modify {tn} because it is a view"
        pure (← viewTable v, true)
      | none => parseErr s!"no such table: {tn}"
  let idxs := prepIdxs s t
  let cks := prepChecks s t
  if !upserts.isEmpty && t.withoutRowid then parseErr "lean-sqlite: upsert on a WITHOUT ROWID table is not supported"
  -- target columns (a "rowid" column names the rowid itself)
  -- (none given: the values are in column order, and the targets are not built)
  let targets : Array (Option Nat) ← if cols.isEmpty then pure #[] else
    cols.toArray.mapM fun c => match t.colIndex? c with
      | some i => pure (some i)
      | none => if !t.withoutRowid && !isView && (nameEq c "rowid" || nameEq c "oid" || nameEq c "_rowid_") then pure none
        else parseErr s!"table {t.name} has no column named {c}"
  let src : PSrc ← match src with
    | .defaults => pure .defaults
    | .values vs => do
      match literalRows vs with
      | some rs => pure (.rows rs)
      | none =>
        let (cq, _, _) ← compileQ (.mk false [] (.values vs) [] [] none none)
        pure (.query cq)
    | .select q => do
      let (cq, _, _) ← compileQ q
      pure (.query cq)
  -- each DO UPDATE's WHERE and SET expressions
  let upsP : List (Upsert × Option (Option (Except String CFn) × List (String × Except String CFn))) ← do
    let sc ← scopesX
    let upScope : Scope := { srcs := #[
      { name := t.name, cols := t.names, affs := t.affs, colls := t.colls, base := 0, rowid := some t.cols.size },
      -- excluded.* only by its name: an unqualified column is the table's
      { name := "excluded", cols := t.names, affs := t.affs, colls := t.colls,
        base := t.cols.size + 1, rowid := some (2 * t.cols.size + 1), hidden := t.cols.map fun _ => true }] }
    let comp (e : Expr) : Except String CFn :=
      ((compileExpr { schema := s, scopes := upScope :: sc } e fuel0).run {}).mapError (·.msg) |>.map fun ((ce, _, _), _) => cfn ce
    pure (upserts.map fun u => (u, u.update.map fun (sets, w) => (w.map comp, sets.map fun (c, e) => (c, comp e))))
  let direct := cols.isEmpty && !(src matches .defaults)
  return { conflict, t, isView, idxs, cks, targets := if src matches .defaults then #[] else targets, named := !cols.isEmpty,
           src, upserts := upsP, dflts := ← if !direct || conflict == .replace then prepDefaults t else pure #[],
           hasTriggers := s.triggers.any (nameEq ·.table t.name) }

/-- Compiles an UPDATE (`update` runs it). -/
def prepUpdate (conflict : Conflict) (qtn : String) (alias : Option String) (sets : List (String × Expr)) (w : Option Expr) :
    XS PUpdate := do
  let tn := (Schema.splitQual qtn).2
  let nm := alias.getD (Schema.splitQual qtn).2
  let s ← schemaX
  let (t, isView) ← match s.table? qtn with
    | some t => pure (t, false)
    | none => match s.view? qtn with
      | some v =>
        if !s.triggers.any (fun tr => nameEq tr.table tn && tr.timing == .insteadOf && tr.event matches .update _) then
          parseErr s!"cannot modify {tn} because it is a view"
        pure (← viewTable v, true)
      | none => parseErr s!"no such table: {tn}"
  let idxs := prepIdxs s t
  let cks := prepChecks s t
  let sc ← scopesX
  let targets ← sets.toArray.mapM fun (c, e) => do
    let tgt ← match t.colIndex? c with
      | some i => pure (some i)
      | none => if !t.withoutRowid && (nameEq c "rowid" || nameEq c "oid" || nameEq c "_rowid_") then pure none else parseErr s!"no such column: {c}"
    let ((ce, _, _), _) ← liftC ((compileExpr { schema := s, scopes := tableScope t nm :: sc } e fuel0).run {})
    pure (tgt, ce)
  let hasTriggers := s.triggers.any (nameEq ·.table t.name)
  let rows ← if !isView && !t.withoutRowid && !hasTriggers && conflict != .replace then
      pure (PRows.rowids (← rowidsCore t nm w))
    else if isView then do
      let q : Select := .mk false [] (.select false [.star] (some (.table tn (some nm))) [] w [] none) [] [] none none
      let (cq, _, _) ← compileQ q
      pure (.query cq true)
    else pure (.query (← matchingQ t nm w) t.withoutRowid)
  return { conflict, t, isView, idxs, cks, targets, cfs := targets.map (cfn ·.2), hasTriggers, setCols := sets.map (·.1), rows,
           dflts := ← if conflict == .replace then prepDefaults t else pure #[] }

/-- Compiles a DELETE (`delete` runs it). -/
def prepDelete (qtn : String) (alias : Option String) (w : Option Expr) : XS PDelete := do
  let tn := (Schema.splitQual qtn).2
  let nm := alias.getD (Schema.splitQual qtn).2
  let s ← schemaX
  let (t, isView) ← match s.table? qtn with
    | some t => pure (t, false)
    | none => match s.view? qtn with
      | some v =>
        if !s.triggers.any (fun tr => nameEq tr.table tn && tr.timing == .insteadOf && tr.event == .delete) then
          parseErr s!"cannot modify {tn} because it is a view"
        pure (← viewTable v, true)
      | none => parseErr s!"no such table: {tn}"
  let idxs := prepIdxs s t
  let hasTriggers := s.triggers.any (nameEq ·.table t.name)
  -- the whole table: its trees are cleared; else only the rowids, and of each row only its index keys
  let rows ← if w.isNone && !hasTriggers && !isView then pure none
    else if !hasTriggers && !isView && !t.withoutRowid && (← get).returned.isNone then
      pure (some (PRows.rowids (← rowidsCore t nm w)))
    else if isView then do
      let q : Select := .mk false [] (.select false [.star] (some (.table tn (some nm))) [] w [] none) [] [] none none
      let (cq, _, _) ← compileQ q
      pure (some (.query cq true))
    else pure (some (.query (← matchingQ t nm w) t.withoutRowid))
  return { t, isView, idxs, hasTriggers, rows }

/-- Compiles a trigger body's statement (none: one kept as written). -/
def prepStmt : Stmt → XS (Option PStmt)
  | .select q => do
    let (cq, names, _) ← compileQ q
    return some (.select cq names)
  | .insert c t cols src ups => return some (.insert (← prepInsert c t cols src ups))
  | .update c t a sets w => return some (.update (← prepUpdate c t a sets w))
  | .delete t a w => return some (.delete (← prepDelete t a w))
  | _ => return none

/-- Trigger `tr`'s program, compiled the first time it fires in a statement (in its NEW and OLD scope); a body statement
that does not compile is kept as written. -/
def trigProg (tr : Trigger) : XS TrigProg := do
  if let some p := (← get).progs.lookup tr.name then return p
  let «when» ← tr.when.mapM compileConst
  let body ← tr.body.mapM fun st => do return (st, ← tryCatch (prepStmt st) fun _ => pure none)
  let p : TrigProg := { «when», body }
  modify fun db => { db with progs := (tr.name, p) :: db.progs }
  return p

/-- An UPDATE that finds its rows by rowid (no triggers, not OR REPLACE): each row decodes the columns the statement
reads; its new record copies the others. -/
def updateRowids (p : PUpdate) (core : CCore) : XS Unit := do
  let t := p.t
  let targets := p.targets
  let ks ← runRowids core
  if ks.size ≤ 1 then modPager Pager.noStmtJournal
  let n := t.cols.size
  let all := !t.checks.isEmpty || t.strict || (← get).returned.isSome
  let need := if all then Array.replicate (n + 1) true else
    let need := Array.zipWith (· || ·) (neededSlots (n + 1) (targets.map (·.2))) (indexNeed t p.idxs)
    let need := t.cols.size.fold (fun i _ m => if (t.cols.getD i default).notNull then m.setIfInBounds i true else m) need
    need.setIfInBounds n true
  let changed := targets.foldl (fun m (tgt, _) => match tgt with
    | some i => m.setIfInBounds i true
    | none => m) (Array.replicate n false)
  let mut cnt : Int64 := 0
  for oldRowid in ks do
    let some c := BTree.tableFind (← get).pager t.root oldRowid | continue
    let old := tableRowNeed t need oldRowid c.payload
    let mut row := old.extract 0 n
    let mut nr := oldRowid
    for ((tgt, _), cf) in targets.zip p.cfs do
      let v ← liftR (cf ((← envX).push old))
      match tgt with
      | some i =>
        let v := Value.applyAff (t.cols.getD i default).aff v
        if t.ipk == some i then
          match toRowid? v with
          | some k => nr := k
          | none => if v.isNull then nr := ← newRowid t else runErr "datatype mismatch"
        else row := row.setIfInBounds i v
      | none =>
        match toRowid? v with
        | some k => nr := k
        | none => runErr "datatype mismatch"
    let row2 := match t.ipk with | some i => row.setIfInBounds i (.int nr) | none => row
    try
      let o : OldRow := { row := old, record := c.payload, fields := recordFields c.payload, changed }
      if ← writeRow t p.idxs p.cks p.dflts row2 nr p.conflict (some oldRowid) (some o) then
        cnt := cnt + 1
        if all then noteRow (row2.push (.int nr))
    catch e => if isIgnore e then pure () else throw e
  setChanges cnt

mutual
/-- Runs the triggers of table `t` for one row: each whose timing and event match, and whose WHEN holds, runs its
statements with NEW and OLD bound (a trigger already running does not fire again). -/
def fire (tm : TriggerTiming) (ev : TriggerEvent) (t : Table) (newRow oldRow : Option Row) (setCols : List String) :
    Nat → XS Unit
  | 0 => runErr "too many levels of trigger recursion"
  | fuel+1 => do
    let db ← get
    let trs := db.schema.triggers.filter fun tr =>
      nameEq tr.table t.name && tr.timing == tm && evMatch tr.event ev setCols && !db.firing.contains tr.name
    if trs.isEmpty then return
    let nulls : Row := Array.replicate (t.cols.size + 1) .null
    let ctx := (trigScope t, (newRow.getD nulls) ++ (oldRow.getD nulls))
    for tr in trs do
      let (sTrig, sFiring, sRet) ← modifyGet fun db => ((db.trig, db.firing, db.returned),
        { db with trig := some ctx, firing := tr.name :: db.firing, returned := none })
      try
        let prog ← trigProg tr
        let go ← match prog.when with
          | none => pure true
          | some w => do let v ← runConst w; pure (v.truth? == some true)
        if go then
          for (st, p) in prog.body do
            let _ ← match p with
              | some p => execP p fuel
              | none => exec1 st fuel
        modify fun db => { db with trig := sTrig, firing := sFiring, returned := sRet }
      catch e =>
        modify fun db => { db with trig := sTrig, firing := sFiring, returned := sRet }
        -- the trigger's own text, not the statement's: its errors point nowhere in it
        throw { e with pos := none }

def insert (p : PInsert) : Nat → XS Unit
  | 0 => runErr "too many levels of trigger recursion"
  | fuel+1 => do
  let { conflict, t, isView, idxs, cks, targets, upserts := upsP, dflts, hasTriggers, .. } := p
  let direct := !p.named && !(p.src matches .defaults)
  let rows ← match p.src with
    | .defaults => pure #[#[]]
    | .rows rs => pure rs
    | .query cq => liftR (runSel (← envX) cq fuel0)
  let width := if direct then t.cols.size else targets.size
  -- one row can only fail before it writes: the statement journal is not needed
  if rows.size ≤ 1 && !hasTriggers && upsP.isEmpty then modPager Pager.noStmtJournal
  let defaults ← if direct then pure #[] else dflts.mapM fun d => match d with
    | some d => runConst d
    | none => pure .null
  let mut n : Int64 := 0
  for r in rows do
    if r.size != width then
      if !p.named then parseErr s!"table {t.name} has {t.cols.size} columns but {r.size} values were supplied"
      else parseErr s!"{r.size} values for {targets.size} columns"
    let mut row := if direct then r else defaults
    let mut explicitRowid : Option Value := none
    if !direct then
      for (tgt, v) in targets.zip r do
        match tgt with
        | some i => row := row.setIfInBounds i v
        | none => explicitRowid := some v
    row := row.mapIdx fun i v => Value.applyAff (t.cols.getD i default).aff v
    if isView then
      try fire .insteadOf .insert t (some (row.push .null)) none [] fuel; n := n + 1
      catch e => if isIgnore e then pure () else throw e
      continue
    if t.withoutRowid then
      try
        fire .before .insert t (some (row.push .null)) none [] fuel
        if ← writeRowWor t idxs cks dflts (row.push .null) conflict none then
          n := n + 1
          noteRow (row.push .null)
          fire .after .insert t (some (row.push .null)) none [] fuel
      catch e => if isIgnore e then pure () else throw e
      continue
    -- the rowid: the INTEGER PRIMARY KEY's value, or a "rowid" column's, else a new one
    let given := match t.ipk with
      | some i => let v := row.getD i .null; if v.isNull then explicitRowid else some v
      | none => explicitRowid
    let hasRowid := match given with | some v => !v.isNull | none => false
    let rowid ← match given with
      | some v => if v.isNull then newRowid t else match toRowid? v with
        | some k => pure k
        | none => runErr "datatype mismatch"
      | none => newRowid t
    let row2 := (match t.ipk with | some i => row.setIfInBounds i (.int rowid) | none => row).push (.int rowid)
    try
      fire .before .insert t (some row2) none [] fuel
      -- UPSERT: a conflict a clause names turns the insert into nothing, or into an update of the row it meets
      let up ← if upsP.isEmpty then pure none else upsertConflict t idxs upsP (row2.extract 0 t.cols.size) rowid hasRowid
      match up with
      | some ((_, pu), old) =>
        match pu with
        | none => pure ()
        | some (w, sets) =>
          let frame := old ++ row2
          let env := (← envX).push frame
          let ok ← match w with
            | none => pure true
            | some w => do
              let cw ← liftP w
              pure ((← liftR (cw env)).truth? == some true)
          if ok then
            let oldRowid := match old.getD t.cols.size .null with | .int k => k | _ => 0
            let mut nrow := old.extract 0 t.cols.size
            let mut nr := oldRowid
            for (c, e) in sets do
              let v ← liftR ((← liftP e) env)
              match t.colIndex? c with
              | some i =>
                let v := Value.applyAff (t.cols.getD i default).aff v
                if t.ipk == some i then
                  match toRowid? v with
                  | some k => nr := k
                  | none => runErr "datatype mismatch"
                else nrow := nrow.setIfInBounds i v
              | none => parseErr s!"no such column: {c}"
            let full := (match t.ipk with | some i => nrow.setIfInBounds i (.int nr) | none => nrow).push (.int nr)
            let setCols := sets.map (·.1)
            fire .before (.update setCols) t (some full) (some old) setCols fuel
            if ← writeRow t idxs cks dflts (full.extract 0 t.cols.size) nr .abort (some oldRowid) then
              n := n + 1
              noteRow full
              fire .after (.update setCols) t (some full) (some old) setCols fuel
      | none =>
        if ← writeRow t idxs cks dflts (row2.extract 0 t.cols.size) rowid conflict none then
          modify fun db => { db with lastRowid := rowid }
          if t.autoinc then
            let db ← get
            let cur := seqOf db.schema db.pager t
            if rowid > cur then setSeq t rowid
          n := n + 1
          noteRow row2
          fire .after .insert t (some row2) none [] fuel
    catch e => if isIgnore e then pure () else throw e
  setChanges n

def update (p : PUpdate) : Nat → XS Unit
  | 0 => runErr "too many levels of trigger recursion"
  | fuel+1 => do
  let { conflict, t, isView, idxs, cks, dflts, targets, cfs, hasTriggers, setCols, .. } := p
  let rows ← match p.rows with
    | .rowids core => return ← updateRowids p core
    | .query cq pad => runRowsQ cq pad
  if rows.size ≤ 1 && !hasTriggers then modPager Pager.noStmtJournal
  let mut n : Int64 := 0
  for old in rows do
    let oldRowid := match old.getD t.cols.size .null with | .int k => k | _ => 0
    let mut row := old.extract 0 t.cols.size
    let mut nr := oldRowid
    for ((tgt, _), cf) in targets.zip cfs do
      let v ← liftR (cf ((← envX).push old))
      match tgt with
      | some i =>
        let v := Value.applyAff (t.cols.getD i default).aff v
        if t.ipk == some i then
          match toRowid? v with
          | some k => nr := k
          | none => if v.isNull then nr := ← newRowid t else runErr "datatype mismatch"
        else row := row.setIfInBounds i v
      | none =>
        match toRowid? v with
        | some k => nr := k
        | none => runErr "datatype mismatch"
    let row2 := match t.ipk with | some i => row.setIfInBounds i (.int nr) | none => row
    let newFull := row2.push (if t.withoutRowid || isView then .null else .int nr)
    try
      if isView then
        fire .insteadOf (.update setCols) t (some newFull) (some old) setCols fuel
        n := n + 1
      else
        fire .before (.update setCols) t (some newFull) (some old) setCols fuel
        -- the row is read again: the columns the statement does not set are as the triggers left them, and a row they deleted is skipped
        let p := (← get).pager
        let cur? : Option Row := if t.withoutRowid then worFind p t old
          else (BTree.tableFind p t.root oldRowid).map fun c => tableRow t oldRowid c.payload
        if let some cur := cur? then
          let setCol (i : Nat) : Bool := targets.any fun (tgt, _) => tgt == some i
          let fresh := row.zipIdx.map fun (v, i) => if setCol i then v else cur.getD i .null
          let fresh2 := match t.ipk with | some i => fresh.setIfInBounds i (.int nr) | none => fresh
          let newFull := fresh2.push (if t.withoutRowid then .null else .int nr)
          let wrote ← if t.withoutRowid then writeRowWor t idxs cks dflts newFull conflict (some old)
            else writeRow t idxs cks dflts fresh2 nr conflict (some oldRowid)
          if wrote then
            n := n + 1
            noteRow newFull
            fire .after (.update setCols) t (some newFull) (some old) setCols fuel
    catch e => if isIgnore e then pure () else throw e
  setChanges n

def delete (p : PDelete) : Nat → XS Unit
  | 0 => runErr "too many levels of trigger recursion"
  | fuel+1 => do
  let { t, isView, idxs, hasTriggers, .. } := p
  let rows ← match p.rows with
    | none =>
      -- the whole table: clear its trees
      let p := (← get).pager
      let n : Int64 := if t.withoutRowid then BTree.foldIndex p t.root 0 fun n _ => n + 1
        else BTree.foldTable p t.root 0 fun n _ _ => n + 1
      modPager fun p => idxs.foldl (fun p ix => BTree.clear p ix.root) (BTree.clear p t.root)
      setChanges n
      return
    | some (.rowids core) =>
      -- only the rowids, and of each row only its index keys
      let ks ← runRowids core
      modPager Pager.noStmtJournal
      let need := indexNeed t idxs
      modPager fun p => ks.foldl (fun p k => deleteRowN need idxs t k p) p
      setChanges ks.size.toInt64
      return
    | some (.query cq pad) => runRowsQ cq pad
  modify fun db => { db with returned := db.returned.map (· ++ rows) }
  if !hasTriggers then
    -- deleting cannot fail
    modPager Pager.noStmtJournal
    if t.withoutRowid then modPager fun p => rows.foldl (fun p r => worDeleteP idxs t r p) p
    else
      let ks := rows.filterMap fun r => match r.getD t.cols.size .null with | .int k => some k | _ => none
      modPager fun p => ks.foldl (fun p k => deleteRowP idxs t k p) p
    setChanges rows.size.toInt64
    return
  let mut n : Int64 := 0
  for old in rows do
    try
      if isView then
        fire .insteadOf .delete t none (some old) [] fuel
      else
        fire .before .delete t none (some old) [] fuel
        -- a row the triggers deleted is skipped
        let p := (← get).pager
        let there := if t.withoutRowid then (worFind p t old).isSome
          else match old.getD t.cols.size .null with
            | .int k => (BTree.tableFind p t.root k).isSome
            | _ => false
        if !there then continue
        if t.withoutRowid then modPager (worDeleteP idxs t old)
        else match old.getD t.cols.size .null with
          | .int k => modPager (deleteRowP idxs t k)
          | _ => pure ()
        fire .after .delete t none (some old) [] fuel
      n := n + 1
    catch e => if isIgnore e then pure () else throw e
  setChanges n

def createTableAs (n : String) (ine : Bool) (q : Select) : Nat → XS Unit
  | 0 => runErr "too many levels of trigger recursion"
  | fuel+1 => do
  if (← schemaX).exists? n then
    if ine then return else parseErr s!"table {n} already exists"
  let (cq, names, affs) ← compileQ q
  let rows ← liftR (runSel (← envX) cq fuel0)
  let typeOf : Aff → String
    | .integer => "INT" | .real => "REAL" | .numeric => "NUM" | .text => "TEXT" | _ => ""
  let defs := (names.zip affs).toList.map fun (nm, a) =>
    (({ name := nm, type := typeOf a } : ColumnDef), quoteName nm ++ (if typeOf a == "" then "" else " " ++ typeOf a))
  let sql := s!"CREATE TABLE {quoteName n}(" ++ ",".intercalate (defs.map (·.2)) ++ ")"
  createTable n false (defs.map (·.1)) [] false sql
  unless rows.isEmpty do insert (← prepInsert .abort n [] (.values (rows.toList.map fun r => r.toList.map Expr.lit)) []) fuel
  setChanges 0

/-- Runs a compiled statement, as `exec1` runs it as written. -/
def execP (p : PStmt) : Nat → XS Result
  | 0 => runErr "too many levels of trigger recursion"
  | fuel+1 => do
  match p with
  | .select cq names => return { names, rows := ← liftR (runSel (← envX) cq fuel0) }
  | .insert p => insert p fuel; return {}
  | .update p => update p fuel; return {}
  | .delete p => delete p fuel; return {}

/-- Runs one statement (`fuel`: how deep triggers may nest). -/
def exec1 (st : Stmt) : Nat → XS Result
  | 0 => runErr "too many levels of trigger recursion"
  | fuel+1 => do
  match st with
  | .select q => query q
  | .insert c t cols src ups => insert (← prepInsert c t cols src ups) fuel; return {}
  | .update c t a sets w => update (← prepUpdate c t a sets w) fuel; return {}
  | .delete t a w => delete (← prepDelete t a w) fuel; return {}
  | .createTable n ine cols cons wr sql => createTable n ine cols cons wr sql; return {}
  | .createTableAs n ine q => createTableAs n ine q fuel; return {}
  | .createIndex n tn cols unique ine pred sql =>
    let s ← schemaX
    if s.exists? n then
      if ine then return {}
      if (s.index? n).isSome then parseErr s!"index {n} already exists"
      parseErr s!"there is already a table named {n}"
    let some t := s.table? tn | parseErr s!"no such table: main.{tn}"
    createIndexOn t n cols unique (some sql) pred
    return {}
  | .createView n ine cols q sql =>
    if (← schemaX).exists? n then
      if ine then return {} else parseErr s!"view {n} already exists"
    let temp := (← get).inTemp
    if temp then modPager Pager.ensureTemp
    addSchemaRow "view" n n 0 (some sql) temp
    modSchema fun s => { s with views := s.views.push { name := n, cols, q, sql, temp } }
    return {}
  | .createTrigger n ine tm ev tn w body sql =>
    let s ← schemaX
    if (s.trigger? n).isSome then
      if ine then return {} else parseErr s!"trigger {n} already exists"
    match s.table? tn, s.view? tn with
    | some _, _ => if tm == .insteadOf then parseErr s!"cannot create INSTEAD OF trigger on table: {tn}"
    | none, some _ => if tm != .insteadOf then
        parseErr s!"cannot create {if tm == .before then "BEFORE" else "AFTER"} trigger on view: {tn}"
    | none, none => parseErr s!"no such table: main.{tn}"
    let tname := match s.table? tn with | some t => t.name | none => (s.view? tn).map (·.name) |>.getD tn
    let temp := (← get).inTemp
    if temp then modPager Pager.ensureTemp
    addSchemaRow "trigger" n tname 0 (some sql) temp
    modSchema fun s => { s with triggers := s.triggers.push { name := n, table := tname, timing := tm, event := ev, «when» := w, body, sql, temp } }
    return {}
  | .dropTrigger n ie =>
    match (← schemaX).trigger? n with
    | none => if ie then return {} else parseErr s!"no such trigger: {n}"
    | some tr =>
      dropSchemaRows n false tr.temp
      modSchema fun s => { s with triggers := s.triggers.filter fun x => !(nameEq x.name n && x.temp == tr.temp) }
      return {}
  | .dropTable n ie =>
    if ((← schemaX).view? n).isSome then parseErr s!"use DROP VIEW to delete view {n}"
    dropTable n ie; return {}
  | .dropIndex n ie =>
    match (← schemaX).index? n with
    | none => if ie then return {} else parseErr s!"no such index: {n}"
    | some ix =>
      if ix.sql.isNone then parseErr "index associated with UNIQUE or PRIMARY KEY constraint cannot be dropped"
      modPager fun p => BTree.drop p ix.root
      dropSchemaRows ix.name false ix.temp
      modSchema fun s => { s with indexes := s.indexes.filter fun x => !(nameEq x.name n && x.temp == ix.temp) }
      return {}
  | .dropView n ie =>
    match (← schemaX).view? n with
    | none => if ie then return {} else parseErr s!"no such view: {n}"
    | some v =>
      dropSchemaRows n false v.temp
      modSchema fun s => { s with views := s.views.filter (fun x => !(nameEq x.name n && x.temp == v.temp)),
                                  triggers := s.triggers.filter (!nameEq ·.table n) }
      return {}
  | .alterRename t n => alterRename t n; return {}
  | .alterAddColumn t cd txt => alterAdd t cd txt; return {}
  | .alterRenameColumn t o n => renameColumn t o n; return {}
  | .alterDropColumn t c => dropColumn t c; return {}
  | .temp s =>
    modify fun db => { db with inTemp := true }
    let r ← exec1 s fuel
    modify fun db => { db with inTemp := false }
    return r
  | .returning st cols =>
    let tn := match st with
      | .insert _ t _ _ _ => some t | .update _ t _ _ _ => some t | .delete t _ _ => some t | _ => none
    let some tn := tn | parseErr "RETURNING is only allowed on INSERT, UPDATE and DELETE"
    let s ← schemaX
    let some t := s.table? tn | parseErr s!"cannot use RETURNING on {tn}"
    let sc ← scopesX
    -- the RETURNING columns, compiled over the table's row before anything is written
    let mut ces : Array CExpr := #[]
    let mut names : Array String := #[]
    for rc in cols do
      match rc with
      | .tableStar _ => parseErr "RETURNING may not use \"TABLE.*\" wildcards"
      | .star =>
        for k in [0:t.cols.size] do
          ces := ces.push (.col 0 k); names := names.push (t.cols.getD k default).name
      | .expr e alias span =>
        let ((ce, _, _), _) ← liftC ((compileExpr { schema := s, scopes := tableScope t :: sc } e fuel0).run {})
        ces := ces.push ce
        names := names.push (alias.getD (match e with | .col _ n _ _ => ((t.colIndex? n).map fun k => (t.cols.getD k default).name).getD n | _ => span))
    modify fun db => { db with returned := some #[] }
    let _ ← exec1 st fuel
    let rows ← modifyGet fun db => (db.returned.getD #[], { db with returned := none })
    let env ← envX
    let cfs := ces.map cfn
    let out ← rows.mapM fun r => liftR (cfs.mapM fun cf => cf (env.push r))
    return { names, rows := out }
  | .pragma n v => pragma n v
  | .vacuum | .reindex | .begin | .commit | .rollback | .savepoint _ | .release _ | .rollbackTo _ => return {}
end

/-- Opens a database from its file's bytes (empty: a new database). -/
def openBytes (path : Option String) (bytes : ByteArray) : Except Err DB := do
  let p ← match Pager.ofFile bytes with
    | .ok p => pure p
    | .error e => .error ⟨.runtime, e, none⟩
  let sch ← schemaOf p
  let roots := sch.tables.map (·.root) ++ sch.indexes.map (·.root)
  return { pager := p.loadRoots roots, schema := sch, path }

/-- Runs a statement atomically: on an error its changes are undone through the statement journal (and, outside a
transaction, the statement is a transaction of its own). Returns whether the file needs writing. -/
def runStmt (db : DB) (s : Stmt) : DB × Except Err Result × Bool :=
  match s with
  | .begin =>
    if db.inTxn then (db, .error ⟨.runtime, "cannot start a transaction within a transaction", none⟩, false)
    else ({ db with inTxn := true, pager := db.pager.beginTxn }, .ok {}, false)
  | .commit =>
    if !db.inTxn then (db, .error ⟨.runtime, "cannot commit - no transaction is active", none⟩, false)
    else ({ db with inTxn := false, pager := db.pager.endTxn, savepoints := [] }, .ok {}, true)
  | .rollback =>
    if !db.inTxn then (db, .error ⟨.runtime, "cannot rollback - no transaction is active", none⟩, false)
    else
      let p := db.pager.rollbackTxn
      match schemaOf p with
      | .ok sch => ({ db with pager := p, schema := sch, inTxn := false, savepoints := [] }, .ok {}, false)
      | .error e => ({ db with pager := p, inTxn := false, savepoints := [] }, .error e, false)
  -- a savepoint keeps the state to go back to: the pager value itself (its arrays are copied on the next change)
  | .savepoint n =>
    let began := !db.inTxn
    let db := if began then { db with inTxn := true, pager := db.pager.beginTxn } else db
    ({ db with savepoints := (n, db.pager, db.schema, began) :: db.savepoints }, .ok {}, false)
  | .rollbackTo n =>
    match db.savepoints.dropWhile (!nameEq ·.1 n) with
    | [] => (db, .error ⟨.runtime, s!"no such savepoint: {n}", none⟩, false)
    | sp@(_, p, sch, _) :: rest => ({ db with pager := p, schema := sch, savepoints := sp :: rest }, .ok {}, false)
  | .release n =>
    match db.savepoints.dropWhile (!nameEq ·.1 n) with
    | [] => (db, .error ⟨.runtime, s!"no such savepoint: {n}", none⟩, false)
    | (_, _, _, began) :: rest =>
      if began && rest.isEmpty then ({ db with inTxn := false, pager := db.pager.endTxn, savepoints := [] }, .ok {}, true)
      else ({ db with savepoints := rest }, .ok {}, false)
  | s =>
    let inTxn := db.inTxn
    let sch0 := db.schema
    -- (outside a transaction, beginAutocommit also starts the statement journal); no trigger program is compiled yet
    let db := { db with pager := if inTxn then db.pager.beginStmt else db.pager.beginAutocommit, progs := [] }
    match (exec1 s 64).run db with
    | .ok r db =>
      let writes := match s with | .select _ => false | .pragma _ none => false | _ => true
      let db := if inTxn then db else { db with pager := db.pager.endTxn }
      (db, .ok r, writes && !inTxn)
    | .error e db =>
      -- undo the statement: its pages, and the schema as it was
      let p := db.pager.rollbackStmt
      let p := if inTxn then p else p.endTxn
      -- a RAISE's message is the error's
      let e := if e.msg.startsWith "\x01RAISE:" then { e with msg := ":".intercalate ((e.msg.splitOn ":").drop 2) } else e
      ({ db with pager := p, schema := sch0, trig := none, firing := [], inTemp := false, returned := none }, .error e, false)

end LSql
