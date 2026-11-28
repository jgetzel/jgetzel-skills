import LSql.Schema
/-! Compiled statements: expressions with their column references resolved to frame slots and their affinities and
collations decided, and SELECTs with an access path chosen for each table (sqlite's where.c in miniature). -/
namespace LSql

/-- How a table's rows are found: all of them, by rowid, by a rowid range, through an index (an equality prefix, then an
optional range on the next column; each probe value converted with the comparison's affinity), or through a transient
index. `E`: the probes' expressions (`CExpr` in a plan, compiled closures when it runs). -/
inductive Access (E : Type) where
  | full
  | rowidEq (e : E)
  | rowidIn (items : Array E)
  | rowidRange (lo hi : Option (E × Bool))
  | index (root : Pgno) (ki : KeyInfo) (eqs : Array (E × Aff)) (lo hi : Option (E × Bool × Aff))
  /-- sqlite's automatic index: built once per run of the SELECT on the columns at slots `keys`, then searched for the rows
  whose columns equal the probes (both sides with the comparison's affinity, under its collation) -/
  | auto (keys : Array (Nat × E × Aff × Collation))
  /-- a scan (`full`, `rowidRange`, `index`) read lazily in the order that gives the SELECT's ORDER BY, backwards when
  `desc`: the rows come off the tree as the join asks for them, so a LIMIT stops it. (An aggregate core's only item is
  read this way only for sqlite's min()/max() optimization: the loop stops after its first row.) -/
  | ordered (desc : Bool) (a : Access E)

/-- The same access path with each probe expression mapped. -/
def Access.map (f : α → β) : Access α → Access β
  | .ordered d a => .ordered d (a.map f)
  | .full => .full
  | .rowidEq e => .rowidEq (f e)
  | .rowidIn items => .rowidIn (items.map f)
  | .rowidRange lo hi => .rowidRange (lo.map fun (e, i) => (f e, i)) (hi.map fun (e, i) => (f e, i))
  | .index root ki eqs lo hi =>
    .index root ki (eqs.map fun (e, a) => (f e, a)) (lo.map fun (e, i, a) => (f e, i, a)) (hi.map fun (e, i, a) => (f e, i, a))
  | .auto keys => .auto (keys.map fun (s, e, a, c) => (s, f e, a, c))

/-- Whether the path reads the whole table or a rowid range of it. -/
def Access.isScan : Access E → Bool
  | .full | .rowidRange .. => true
  | .ordered _ a => a.isScan
  | _ => false

/-- The probe expressions of an access path. -/
def Access.exprs : Access E → Array E
  | .full => #[]
  | .rowidEq e => #[e]
  | .rowidIn items => items
  | .rowidRange lo hi => (lo.map (·.1)).toArray ++ (hi.map (·.1)).toArray
  | .index _ _ eqs lo hi => eqs.map (·.1) ++ (lo.map (·.1)).toArray ++ (hi.map (·.1)).toArray
  | .auto keys => keys.map (·.2.1)
  | .ordered _ a => a.exprs

mutual
/-- A compiled expression. A column is `(depth, slot)`: the row frame `depth` levels out from the current one. -/
inductive CExpr where
  | lit (v : Value)
  | col (depth slot : Nat)
  /-- + - * / % || & | << >> -/
  | arith (op : BinOp) (a b : CExpr)
  /-- = != < <= > >= IS IS NOT, after applying the comparison affinity to both sides, under a collation -/
  | cmp (op : BinOp) (a b : CExpr) (aff : Aff) (coll : Collation)
  | and (a b : CExpr)
  | or (a b : CExpr)
  | not (a : CExpr)
  | neg (a : CExpr)
  | bitNot (a : CExpr)
  | fn (name : String) (args : Array CExpr)
  /-- the current group's value of aggregate `i` -/
  | agg (i : Nat)
  | case (base : Option CExpr) (whens : Array (CExpr × CExpr)) (els : Option CExpr) (aff : Aff) (coll : Collation)
  | cast (e : CExpr) (aff : Aff)
  | inList (e : CExpr) (items : Array CExpr) (neg : Bool) (aff : Aff) (coll : Collation)
  /-- an IN over an uncorrelated subquery: its values sorted under `coll`, and whether one was NULL, computed when first
  read (sqlite's OP_Once) -/
  | inVals (e : CExpr) (vals : Thunk (Except String (Array Value × Bool))) (neg : Bool) (aff : Aff) (coll : Collation)
  /-- an uncorrelated scalar or EXISTS subquery's value, computed when first read (sqlite's OP_Once) -/
  | once (v : Thunk (Except String Value))
  /-- `corr`: the subquery refers to the enclosing query's rows, so it runs again for each -/
  | inSel (e : CExpr) (q : CSel) (neg : Bool) (aff : Aff) (coll : Collation) (corr : Bool)
  | «exists» (q : CSel) (neg : Bool) (corr : Bool)
  | scalar (q : CSel) (corr : Bool)
  | matchE (op : MatchOp) (e pat : CExpr) (esc : Option CExpr) (neg : Bool)
  | isNull (e : CExpr) (neg : Bool)
  /-- `(a, b) [NOT] IN (SELECT x, y ...)`: each item against its column, with its affinity and collation -/
  | inSelRow (es : Array CExpr) (q : CSel) (neg : Bool) (affs : Array Aff) (colls : Array Collation)
  /-- the current row's value of window function `i` -/
  | win (i : Nat)
  /-- RAISE(kind, message) in a trigger body -/
  | raise (kind : RaiseKind) (msg : String)

/-- A frame bound with its offset expression. -/
inductive CBound where
  | unboundedPreceding
  | preceding (e : CExpr)
  | currentRow
  | following (e : CExpr)
  | unboundedFollowing

/-- A window function call: its arguments and FILTER, PARTITION BY keys (with collations), ORDER BY keys (with
directions), and frame. -/
inductive CWin where
  | mk (name : String) (distinct : Bool) (star : Bool) (args : Array CExpr) (filter : Option CExpr)
      (partition : Array CExpr) (pcolls : Array Collation) (order : Array CExpr) (dirs : Array (Bool × Bool × Collation))
      (units : FrameUnits) (start finish : CBound) (exclude : FrameExclude)

/-- A FROM item: its first slot in the row frame; for an outer join the ON conditions that decide whether a row matched;
`left`: a row of the earlier items with no match gets NULLs here (LEFT, FULL); `right`: a row of this item no earlier
row matched gets NULLs for the earlier items (RIGHT, FULL). A table's slots are its columns, then its rowid; `layout`
(WITHOUT ROWID tables) is the table column of each record field, whose tree is then the index-format table. -/
inductive CSource where
  | table (root : Pgno) (ncols : Nat) (ipk : Option Nat) (realCols : Array Bool) (defaults : Array Value) (base : Nat)
      (access : Access CExpr) (left : Bool) (right : Bool) (layout : Array Nat) (on : Array CExpr)
  /-- `auto`: the keys of its transient index, as in `Access.auto` (none when empty) -/
  | sub (q : CSel) (ncols : Nat) (base : Nat) (left : Bool) (right : Bool) (on : Array CExpr)
      (auto : Array (Nat × CExpr × Aff × Collation))
  | cte (id : Nat) (ncols : Nat) (base : Nat) (left : Bool) (right : Bool) (on : Array CExpr)
      (auto : Array (Nat × CExpr × Aff × Collation))
  /-- a table-valued function (json_each, json_tree, pragma_*) over its arguments, evaluated for each row of the earlier
  items -/
  | tvf (fn : String) (args : Array CExpr) (ncols : Nat) (base : Nat) (left : Bool) (right : Bool) (on : Array CExpr)

/-- An aggregate call; `coll`: the collation min() and max() compare under (their argument's). -/
inductive CAgg where
  | mk (name : String) (distinct : Bool) (star : Bool) (args : Array CExpr) (coll : Collation) (filter : Option CExpr)

inductive CCore where
  /-- `filters[i]`: the conditions checked once sources `0..i` are bound; `pre`: those that need no source.
  `gcolls`, `rcolls`: the collations GROUP BY keys and (for DISTINCT) result columns compare under.
  `order`: the ORDER BY keys, computed beside each result row. -/
  | select (srcs : Array CSource) (pre : Array CExpr) (filters : Array (Array CExpr)) (groupBy : Array CExpr)
      (gcolls : Array Collation) (having : Option CExpr) (cols : Array CExpr) (rcolls : Array Collation)
      (order : Array CExpr) (aggs : Array CAgg) (isAgg : Bool) (distinct : Bool) (width : Nat)
      (wins : Array CWin)
  | values (rows : Array (Array CExpr)) (order : Array Nat)

/-- A WITH table. `recursive`: how many of its query's cores, the last ones, are recursive SELECTs reading the queue's
current row (0: it is not recursive); the cores before are its initial SELECT. `materialize`: its rows are computed
whole when first read (MATERIALIZED, or read by more than one FROM item), not run by the one FROM item that reads it. -/
inductive CCte where
  | mk (id : Nat) (q : CSel) (recursive : Nat) (materialize : Bool)

/-- A compiled SELECT: its WITH tables, cores and compound operators, ORDER BY directions (desc, nulls first,
collation), LIMIT and OFFSET, and its column count. -/
inductive CSel where
  | mk (ctes : Array CCte) (cores : Array CCore) (ops : Array CompoundOp) (dirs : Array (Bool × Bool × Collation))
      (limit offset : Option CExpr) (ncols : Nat)
end

instance : Inhabited CExpr := ⟨.lit .null⟩
def CSel.ncols : CSel → Nat
  | .mk _ _ _ _ _ _ n => n

instance : Inhabited CSource := ⟨.cte 0 0 0 false false #[] #[]⟩
instance : Inhabited CSel := ⟨.mk #[] #[] #[] #[] none none 0⟩


/-! ## The join planner: sqlite's where.c. Each FROM item's candidate loops with their costs (whereLoopAddAll), then the
cheapest order of loops (wherePathSolver), in sqlite's LogEst units (about 10·log2 of a count). -/
namespace Where

/-- sqlite3LogEst: about 10·log2 x. -/
def logEst (x : Nat) : Int :=
  let a : Array Int := #[0, 2, 3, 5, 6, 7, 8, 9]
  if x < 2 then 0
  else if x < 8 then
    let k : Nat := if x < 4 then 2 else 1
    a.getD ((x <<< k) % 8) 0 + 30 - 10 * (k : Int)
  else
    let i := Nat.log2 x - 3
    a.getD ((x >>> i) % 8) 0 + 30 + 10 * (i : Int)

/-- sqlite3LogEstAdd: the LogEst of the sum of two counts. -/
def logEstAdd (a b : Int) : Int :=
  let x : Array Int := #[10, 10, 9, 9, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]
  let (hi, lo) := if a ≥ b then (a, b) else (b, a)
  if hi > lo + 49 then hi else if hi > lo + 31 then hi + 1 else hi + x.getD (hi - lo).toNat 0

/-- estLog: the LogEst of log N, for a LogEst N. -/
def estLog (n : Int) : Int := if n ≤ 10 then 0 else logEst n.toNat - 33

/-- sqlite's WO_* operator bits. -/
def woIn : Nat := 0x1
def woEq : Nat := 0x2
def woLt : Nat := 0x4
def woLe : Nat := 0x8
def woGt : Nat := 0x10
def woGe : Nat := 0x20
def woIs : Nat := 0x80
def woIsNull : Nat := 0x100
def woEquiv : Nat := 0x800

/-- sqlite's WHERE_* loop flags. -/
def fColEq : Nat := 0x1
def fColRange : Nat := 0x2
def fColIn : Nat := 0x4
def fColNull : Nat := 0x8
def fConstraint : Nat := 0xf
def fTop : Nat := 0x10
def fBtm : Nat := 0x20
def fIdxOnly : Nat := 0x40
def fIpk : Nat := 0x100
def fIndexed : Nat := 0x200
def fVtab : Nat := 0x400
def fOneRow : Nat := 0x1000
def fAuto : Nat := 0x4000

def hasAny (m b : Nat) : Bool := m &&& b != 0
def subset (a b : Nat) : Bool := a &&& b == a
def bit (i : Nat) : Nat := 1 <<< i
def clear (m b : Nat) : Nat := m - (m &&& b)

/-- A WHERE term (whereexpr.c's WhereTerm): a conjunct of the WHERE and ON clauses, or a virtual term derived from one
(the other orientation of a comparison between columns, a BETWEEN's bounds). Item masks have bit i for FROM item i. -/
structure Term where
  /-- the FROM item and column (-1: the rowid) the term constrains; none: no index can use it -/
  left : Option (Nat × Int) := none
  /-- WO_* bits -/
  op : Nat := 0
  /-- the other side, when it is a column (for WO_EQUIV terms) -/
  rightCol : Option (Nat × Int) := none
  prereqRight : Nat := 0
  prereqAll : Nat := 0
  /-- the comparison's affinity and collation -/
  aff : Aff := .none
  coll : Collation := .binary
  /-- the two sides' own affinities -/
  affLeft : Aff := .none
  affRight : Aff := .none
  /-- the FROM item whose ON clause holds it, and whether that is an outer join's (EP_OuterON) -/
  join : Option Nat := none
  outer : Bool := false
  virtual : Bool := false
  parent : Option Nat := none
  /-- an equality whose right side is an integer from -1 to 1 -/
  smallInt : Bool := false
  /-- LIKE/GLOB: the pattern's length estimate -/
  likeLen : Nat := 0
  /-- IN: the list's size (none: a subquery) -/
  inSize : Option Nat := none
  /-- the columns the term reads (item, column), and whether it holds a subquery -/
  refs : Array (Nat × Int) := #[]
  hasSub : Bool := false
  deriving Inhabited

/-- An index of a FROM item as the planner reads it: all its columns (the key columns, then the rowid, -1, or a WITHOUT
ROWID table's primary key columns), their collations and directions, and sqlite's row estimates. -/
structure Idx where
  cols : Array Int
  nKeyCol : Nat
  colls : Array Collation
  desc : Array Bool
  unique : Bool := false
  uniqNotNull : Bool := false
  /-- aiRowLogEst -/
  rowEst : Array Int
  szIdxRow : Int
  /-- every column of the table the query reads is in the index -/
  covering : Bool := false
  /-- the rowid itself (sqlite's fake index for the INTEGER PRIMARY KEY) -/
  ipk : Bool := false
  /-- a WITHOUT ROWID table's primary key -/
  pk : Bool := false
  deriving Inhabited

/-- A FROM item. -/
structure Item where
  nRow : Int := 200
  szTabRow : Int := 1
  /-- sqlite's probe list: the rowid first (when there is one), then the indexes, newest first -/
  probes : Array Idx := #[]
  rowid : Bool := true
  left : Bool := false
  right : Bool := false
  /-- left of a RIGHT JOIN (JT_LTORJ) -/
  ltorj : Bool := false
  /-- a CROSS JOIN's right item -/
  cross : Bool := false
  /-- an automatic index may be built on it -/
  autoOk : Bool := true
  /-- a view or subquery's rows (an automatic index costs less to build) -/
  ephemeral : Bool := false
  affs : Array Aff := #[]
  notNull : Array Bool := #[]
  /-- columnIsGoodIndexCandidate: the column is not the first of an index -/
  goodAuto : Array Bool := #[]
  /-- a table-valued function: the items its arguments read -/
  vtab : Option Nat := none
  deriving Inhabited

/-- An ORDER BY, GROUP BY or DISTINCT term. -/
structure OB where
  col : Option (Nat × Int) := none
  desc : Bool := false
  coll : Collation := .binary
  /-- the items it reads; constant: it reads none and no subquery -/
  mask : Nat := 0
  const : Bool := false
  /-- NULLs placed opposite to sqlite's default for its direction -/
  bigNull : Bool := false
  deriving Inhabited

inductive ObKind where
  | order | groupBy | distinctBy
  deriving BEq, Inhabited

/-- A query to plan. -/
structure Query where
  items : Array Item
  terms : Array Term
  /-- the terms before the first virtual one -/
  nBase : Nat
  ob : Array OB := #[]
  obKind : ObKind := .order
  nResult : Nat := 1
  /-- LogEst of a constant LIMIT (WHERE_USE_LIMIT) -/
  limit : Option Int := none
  wantDistinct : Bool := false
  nQueryLoop : Int := 0
  /-- UPDATE or DELETE (WHERE_ONEPASS_DESIRED): no covering index scans -/
  onePass : Bool := false
  deriving Inhabited

/-- A WhereLoop: one way to read FROM item `item`. -/
structure Loop where
  item : Nat
  sortIdx : Nat := 0
  prereq : Nat := 0
  rSetup : Int := 0
  rRun : Int := 0
  nOut : Int := 0
  flags : Nat := 0
  /-- the probe (an index of `Item.probes`) it reads; none: an automatic index or a table-valued function -/
  probe : Option Nat := none
  /-- the terms it uses (aLTerm): the equalities in index order, then the range's bounds -/
  terms : Array Nat := #[]
  nEq : Nat := 0
  nBtm : Nat := 0
  nTop : Nat := 0
  deriving Inhabited

def allBits : Nat := (1 <<< 64) - 1

/-- sqlite3IndexAffinityOk: whether a comparison with affinity `cmp` can use an index on a column of affinity `col`. -/
def idxAffOk (cmp col : Aff) : Bool :=
  match cmp with
  | .none | .blob => true
  | .text => col == .text
  | _ => col.isNumeric

/-- whereScanInit/whereScanNext: the terms on column `col` of item `it` and on the columns equal to it (through WO_EQUIV
terms), in sqlite's order, with an operator in `opMask`; `chk`: an index column's affinity and collation they must
suit. -/
def scanTerms (ts : Array Term) (it : Nat) (col : Int) (opMask : Nat) (chk : Option (Aff × Collation)) : Array Nat :=
  go #[(it, col)] 0 #[] 12
where
  go (eqv : Array (Nat × Int)) (ie : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | f+1 =>
      match eqv[ie]? with
      | none => acc
      | some c =>
        let (eqv, acc) := ts.zipIdx.foldl (fun (st : Array (Nat × Int) × Array Nat) (t, ti) =>
          let (eqv, acc) := st
          if t.left != some c || (ie > 0 && t.outer) then st else
          let eqv := if hasAny t.op woEquiv && eqv.size < 11 then
              match t.rightCol with
              | some rc => if eqv.contains rc then eqv else eqv.push rc
              | none => eqv
            else eqv
          if !hasAny t.op opMask then (eqv, acc) else
          let ok := match chk with
            | some (aff, coll) => hasAny t.op woIsNull || (idxAffOk t.aff aff && t.coll == coll)
            | none => true
          let self := hasAny t.op (woEq ||| woIs) && t.rightCol == eqv[0]?
          if ok && !self then (eqv, acc.push ti) else (eqv, acc)) (eqv, acc)
        go eqv (ie + 1) acc f

/-- constraintCompatibleWithOuterJoin: a term an outer join's item (or one left of a RIGHT JOIN) may use. -/
def compatible (q : Query) (t : Term) (it : Nat) : Bool :=
  let item := q.items.getD it default
  t.join == some it && !((item.left || item.right) && !t.outer)

/-- whereLoopCheaperProperSubset -/
def cheaperProperSubset (x y : Loop) : Bool :=
  if x.rRun > y.rRun && x.nOut > y.nOut then false
  else if x.nEq < y.nEq && x.probe == y.probe then true
  else if x.terms.size ≥ y.terms.size then false
  else if !x.terms.all (y.terms.contains ·) then false
  else !(hasAny x.flags fIdxOnly && !hasAny y.flags fIdxOnly)

/-- whereLoopAdjustCost -/
def adjustCost (ls : Array Loop) (t : Loop) : Loop :=
  if !hasAny t.flags fIndexed then t else
  ls.foldl (fun t p =>
    if p.item != t.item || !hasAny p.flags fIndexed then t
    else if cheaperProperSubset p t then { t with rRun := min p.rRun t.rRun, nOut := min (p.nOut - 1) t.nOut }
    else if cheaperProperSubset t p then { t with rRun := max p.rRun t.rRun, nOut := max (p.nOut + 1) t.nOut }
    else t) t

/-- whereLoopFindLesser from position `i`: none when a loop there is at least as good as the template (which is then
dropped), else the position of the loop it replaces (or the end). -/
def findLesser (ls : Array Loop) (i : Nat) (t : Loop) : Nat → Option Nat
  | 0 => some ls.size
  | f+1 =>
    match ls[i]? with
    | none => some ls.size
    | some p =>
      if p.item != t.item || p.sortIdx != t.sortIdx then findLesser ls (i + 1) t f
      else if hasAny p.flags fAuto && hasAny t.flags fIndexed && hasAny t.flags fColEq && subset t.prereq p.prereq then some i
      else if subset p.prereq t.prereq && p.rSetup ≤ t.rSetup && p.rRun ≤ t.rRun && p.nOut ≤ t.nOut then none
      else if subset t.prereq p.prereq && p.rRun ≥ t.rRun && p.nOut ≥ t.nOut then some i
      else findLesser ls (i + 1) t f

/-- whereLoopInsert -/
def insert (ls : Array Loop) (t0 : Loop) : Array Loop :=
  let t := adjustCost ls t0
  match findLesser ls 0 t (ls.size + 1) with
  | none => ls
  | some i =>
    if i ≥ ls.size then ls.push t else
    drop (ls.setIfInBounds i t) (i + 1) t (ls.size + 1)
where
  drop (ls : Array Loop) (i : Nat) (t : Loop) : Nat → Array Loop
    | 0 => ls
    | f+1 => match findLesser ls i t (ls.size + 1) with
      | none => ls
      | some j => if j ≥ ls.size then ls else drop (ls.extract 0 j ++ ls.extract (j + 1) ls.size) j t f

/-- whereLoopOutputAdjust: each term the loop does not use but could check lowers its row estimate. -/
def outputAdjust (q : Query) (l : Loop) (nRow : Int) : Loop :=
  if q.items.size ≤ 1 && q.ob.isEmpty then l else
  let self := bit l.item
  let allowed := l.prereq ||| self
  let (nOut, red) := (List.range q.nBase).foldl (fun (st : Int × Int) i =>
    let (nOut, red) := st
    let t := q.terms.getD i default
    if !subset t.prereqAll allowed || t.prereqAll &&& self == 0 || t.virtual then st else
    if l.terms.any (fun x => x == i || (q.terms.getD x default).parent == some i) then st else
    let nOut := nOut - 1
    if hasAny t.op (woEq ||| woIs) then (nOut, max red (if t.smallInt then 10 else 20))
    else if t.likeLen > 0 then (nOut - 2 * (t.likeLen : Int), red)
    else (nOut, red)) (l.nOut, 0)
  { l with nOut := min nOut (nRow - red) }

/-- whereRangeScanEst (no sqlite_stat4): each bound keeps a quarter of the rows, both a sixty-fourth. -/
def rangeScanEst (btm top : Bool) (nOut : Int) : Int :=
  let nNew := nOut - (if btm then 20 else 0) - (if top then 20 else 0) - (if btm && top then 20 else 0)
  let nOut' := nOut - (if btm then 1 else 0) - (if top then 1 else 0)
  min (max nNew 10) nOut'

/-- whereLoopAddBtreeIndex: the loops reading probe `pi` of item `it` with `nw`'s terms on its first columns and one
more term on the next. -/
def addBtreeIndex (q : Query) (it pi : Nat) (nw : Loop) (nInMul : Int) (ls : Array Loop) : Nat → Array Loop
  | 0 => ls
  | fuel+1 =>
    let item := q.items.getD it default
    let pr := item.probes.getD pi default
    let self := bit it
    let opMask := if hasAny nw.flags fBtm then woLt ||| woLe
      else woEq ||| woIn ||| woGt ||| woGe ||| woLt ||| woLe ||| woIsNull ||| woIs
    let nEq0 := nw.nEq
    let col := pr.cols.getD nEq0 (-1)
    let chk : Option (Aff × Collation) :=
      if col ≥ 0 then some (item.affs.getD col.toNat .blob, pr.colls.getD nEq0 .binary) else none
    let notNullCol := if col ≥ 0 then item.notNull.getD col.toNat false else true
    let rSize := pr.rowEst.getD 0 0
    let rLogSize := estLog rSize
    (scanTerms q.terms it col opMask chk).foldl (fun ls ti =>
      let t := q.terms.getD ti default
      if hasAny t.op woIsNull && notNullCol then ls
      else if hasAny t.prereqRight self then ls
      else if (item.left || item.ltorj || item.right) && !compatible q t it then ls
      else
      let terms := nw.terms.push ti
      let prereq := clear (nw.prereq ||| t.prereqRight) self
      -- the operator: IN, an equality, IS NULL, or a range bound
      let (nIn, f1, btm, top, nBtm, nTop) : Int × Nat × Bool × Bool × Nat × Nat :=
        if hasAny t.op woIn then
          ((match t.inSize with | some n => logEst n | none => 46), fColIn, false, false, nw.nBtm, nw.nTop)
        else if hasAny t.op (woEq ||| woIs) then
          let one := col == -1 || (col ≥ 0 && nInMul == 0 && nEq0 + 1 == pr.nKeyCol &&
            (pr.uniqNotNull || (pr.nKeyCol == 1 && pr.unique && hasAny t.op woEq)))
          (0, fColEq ||| (if one then fOneRow else 0), false, false, nw.nBtm, nw.nTop)
        else if hasAny t.op woIsNull then (0, fColNull, false, false, nw.nBtm, nw.nTop)
        else if hasAny t.op (woGt ||| woGe) then (0, fColRange ||| fBtm, true, false, 1, 0)
        else (0, fColRange ||| fTop, hasAny nw.flags fBtm, true, nw.nBtm, 1)
      let flags := nw.flags ||| f1
      let range := hasAny flags fColRange
      let (nEq, nOut) :=
        if range then (nEq0, rangeScanEst btm top nw.nOut)
        else (nEq0 + 1, nw.nOut + (pr.rowEst.getD (nEq0 + 1) 0 - pr.rowEst.getD nEq0 0) + (if hasAny t.op woIsNull then 10 else 0))
      let rCostIdx := if pr.ipk then nOut + 16 else nOut + 1 + (15 * pr.szIdxRow) / item.szTabRow
      let rCostIdx := logEstAdd rLogSize rCostIdx
      let rRun := if !hasAny flags (fIdxOnly ||| fIpk) then logEstAdd rCostIdx (nOut + 16) else rCostIdx
      let l : Loop :=
        { nw with terms, prereq, flags, nEq, nBtm, nTop, rSetup := 0, rRun := rRun + nInMul + nIn,
                  nOut := nOut + nInMul + nIn }
      let ls := insert ls (outputAdjust q l rSize)
      let next : Loop := { l with nOut := if range then nw.nOut else nOut, rRun := rRun }
      if !hasAny flags fTop && nEq < pr.cols.size && (nEq < pr.nKeyCol || !pr.pk) then
        addBtreeIndex q it pi next (nInMul + nIn) ls fuel
      else ls) ls

/-- termCanDriveIndex: an equality an automatic index on item `it` can be built for. -/
def canDriveIndex (q : Query) (t : Term) (it : Nat) : Bool :=
  let item := q.items.getD it default
  match t.left with
  | some (i, c) =>
    i == it && c ≥ 0 && hasAny t.op (woEq ||| woIs) &&
    (!(item.left || item.ltorj || item.right) || compatible q t it) &&
    idxAffOk t.aff (item.affs.getD c.toNat .blob) && item.goodAuto.getD c.toNat true
  | none => false

/-- indexMightHelpWithOrderBy -/
def mightHelpOrder (q : Query) (pr : Idx) (it : Nat) : Bool :=
  q.ob.any fun o => match o.col with
    | some (i, c) => i == it && (c < 0 || (pr.cols.extract 0 pr.nKeyCol).contains c)
    | none => false

/-- whereLoopAddBtree: item `it`'s loops (an automatic index for each equality that can drive one, then each probe's
scans and searches). -/
def addBtree (q : Query) (it : Nat) (mPrereq : Nat) (rightJoin : Bool) (ls : Array Loop) : Array Loop :=
  let item := q.items.getD it default
  let self := bit it
  let ls := if !item.autoOk || item.right || rightJoin then ls else
    let rSize := item.nRow
    let rLogSize := estLog rSize
    q.terms.zipIdx.foldl (fun ls (t, ti) =>
      if hasAny t.prereqRight self || !canDriveIndex q t it then ls else
      insert ls
        { item := it, flags := fAuto, nEq := 1, terms := #[ti],
          rSetup := max 0 (rLogSize + rSize + (if item.ephemeral then -25 else 28)),
          nOut := 43, rRun := logEstAdd rLogSize 43, prereq := mPrereq ||| t.prereqRight }) ls
  item.probes.zipIdx.foldl (fun ls (pr, k) =>
    let rSize := pr.rowEst.getD 0 0
    let b := mightHelpOrder q pr it
    let sortIdx := if b then k + 1 else 0
    let base : Loop := { item := it, prereq := mPrereq, nOut := rSize, probe := some k, sortIdx }
    let (ls, tmpl) :=
      if pr.ipk then
        let l := outputAdjust q { base with flags := fIpk, rRun := rSize + 16 } rSize
        (insert ls l, { base with flags := fIpk })
      else
        let flags := fIndexed ||| (if pr.covering then fIdxOnly else 0)
        if b || !item.rowid || (pr.covering && pr.szIdxRow < item.szTabRow && !q.onePass) then
          let rRun := rSize + 1 + (15 * pr.szIdxRow) / item.szTabRow
          let rRun := if pr.covering then rRun else
            -- each leading term the index alone can check saves table lookups
            let covered (t : Term) : Bool := !t.hasSub && t.refs.all fun (i, c) => i != it || c < 0 || pr.cols.contains c
            let nLookup := (q.terms.toList.takeWhile covered).foldl (fun n t =>
              n - 1 - (if hasAny t.op (woEq ||| woIs) then 19 else 0)) (rSize + 16)
            logEstAdd rRun nLookup
          let l := outputAdjust q { base with flags, rRun } rSize
          (insert ls l, { base with flags })
        else (ls, { base with flags, sortIdx := 0 })
    addBtreeIndex q it k { tmpl with nOut := rSize } 0 ls (pr.cols.size + 2)) ls

/-- whereLoopAddAll: every item's loops; an outer join's item, a CROSS JOIN's, or one after a RIGHT JOIN must follow the
items before it. -/
def addAll (q : Query) : Array Loop :=
  let rightJoin := q.items.any (·.right)
  let (ls, _, _, _, _) := q.items.zipIdx.foldl (fun (st : Array Loop × Nat × Nat × Bool × Bool) (item, it) =>
    let (ls, mPrereq, mPrior, firstPastRJ, hasRCJ) := st
    let (mPrereq, firstPastRJ, hasRCJ) :=
      if firstPastRJ || item.left || item.right || item.cross || item.ltorj then
        (mPrereq ||| mPrior, item.right, hasRCJ || item.ltorj || item.cross)
      else ((if hasRCJ then mPrereq else 0), firstPastRJ, hasRCJ)
    let ls := match item.vtab with
      | some m => ls.push { item := it, flags := fVtab, prereq := mPrereq ||| m, rRun := 0, nOut := 46 }
      | none => addBtree q it mPrereq rightJoin ls
    (ls, mPrereq, mPrior ||| bit it, firstPastRJ, hasRCJ)) (#[], 0, 0, false, false)
  ls

/-- sqlite3WhereFindTerm with no index: the first term on the column whose right side reads only `ready` items (one
reading none, with an operator among `op`'s equalities, preferred). -/
def findTerm (q : Query) (it : Nat) (col : Int) (ready : Nat) (op : Nat) : Option Nat :=
  let cs := scanTerms q.terms it col op none
  let op' := op &&& (woEq ||| woIs)
  let ok := cs.filter fun ti => subset (q.terms.getD ti default).prereqRight ready
  match ok.find? (fun ti => let t := q.terms.getD ti default; t.prereqRight == 0 && hasAny t.op op') with
  | some ti => some ti
  | none => ok[0]?

/-- whereSortingCost -/
def sortingCost (q : Query) (nRow : Int) (nOrderBy nSorted : Nat) : Int :=
  let nCol := logEst ((q.nResult + 59) / 30)
  let r := nRow + nCol
  let r := if nSorted > 0 then r + logEst ((nOrderBy - nSorted) * 100 / nOrderBy) - 66 else r
  let (r, nRow) := match q.limit with
    | some lim => (r + 10 + (if nSorted != 0 then 6 else 0), min nRow lim)
    | none => (r, if q.wantDistinct && nRow > 10 then nRow - 10 else nRow)
  r + estLog nRow

/-- How a path satisfies an ORDER BY: wherePathSatisfiesOrderBy's flags. -/
structure ObFlags where
  groupBy : Bool := false
  distinctBy : Bool := false
  /-- WHERE_ORDERBY_LIMIT: only the last loop's order counts -/
  orderByLimit : Bool := false

/-- wherePathSatisfiesOrderBy: how many leading ORDER BY terms the path's first `nLoop` loops and then `last` give
(-1: none yet, and more loops may), and the levels read backwards. -/
def satisfies (q : Query) (ob : Array OB) (fl : ObFlags) (ls : Array Loop) (path : Array Nat) (nLoop : Nat) (last : Loop) :
    Int × Nat := Id.run do
  let nOrderBy := ob.size
  if nOrderBy > 63 then return (0, 0)
  let obDone := bit nOrderBy - 1
  let eqOpMask := woEq ||| woIs ||| woIsNull ||| (if fl.orderByLimit then woIn else 0)
  let mut isOrderDistinct := true
  let mut obSat := 0
  let mut orderDistinctMask := 0
  let mut ready := 0
  let mut revMask := 0
  let mut prev : Option Loop := none
  for iLoop in [0:nLoop + 1] do
    if !(isOrderDistinct && obSat < obDone) then break
    if let some p := prev then ready := ready ||| bit p.item
    let pLoop := if iLoop < nLoop then ls.getD (path.getD iLoop 0) default else last
    prev := some pLoop
    if iLoop < nLoop && fl.orderByLimit then continue
    if hasAny pLoop.flags fVtab then
      isOrderDistinct := false
      break
    let iCur := pLoop.item
    let item := q.items.getD iCur default
    -- terms pinned to one value by an equality
    for i in [0:nOrderBy] do
      if hasAny obSat (bit i) then continue
      let o := ob.getD i default
      let some (oi, oc) := o.col | continue
      if oi != iCur then continue
      let some ti := findTerm q iCur oc ready eqOpMask | continue
      let t := q.terms.getD ti default
      if clear t.op woEquiv == woIn && !pLoop.terms.contains ti then continue
      if hasAny t.op (woEq ||| woIs) && oc ≥ 0 then
        if o.coll != t.coll then continue
        if t.affRight != .none && t.affRight != t.affLeft then continue
      obSat := obSat ||| bit i
    if !hasAny pLoop.flags fOneRow then
      let (pIndex, nKeyCol, nColumn, uniq) : Option Idx × Nat × Nat × Bool :=
        if hasAny pLoop.flags fIpk then (none, 0, 1, isOrderDistinct)
        else match pLoop.probe with
          | some k => let pr := item.probes.getD k default; (some pr, pr.nKeyCol, pr.cols.size, pr.unique)
          | none => (none, 0, 0, false)
      if !hasAny pLoop.flags fIpk && pIndex.isNone then return (0, revMask)
      isOrderDistinct := uniq
      let mut rev := false
      let mut revSet := false
      let mut distinctColumns := false
      for j in [0:nColumn] do
        if j < pLoop.nEq then
          let eOp := (q.terms.getD (pLoop.terms.getD j 0) default).op
          if hasAny eOp eqOpMask then
            if hasAny eOp (woIsNull ||| woIs) then isOrderDistinct := false
            continue
        let (iColumn, revIdx, icoll) : Int × Bool × Collation := match pIndex with
          | some pr => (pr.cols.getD j (-1), pr.desc.getD j false, pr.colls.getD j .binary)
          | none => (-1, false, .binary)
        if isOrderDistinct && iColumn ≥ 0 && j ≥ pLoop.nEq && !item.notNull.getD iColumn.toNat false then
          isOrderDistinct := false
        let mut isMatch := false
        let mut mi := 0
        let mut bOnce := true
        for i in [0:nOrderBy] do
          if !bOnce then break
          if hasAny obSat (bit i) then continue
          if !(fl.groupBy || fl.distinctBy) then bOnce := false
          let o := ob.getD i default
          if o.col != some (iCur, iColumn) then continue
          if iColumn != -1 && o.coll != icoll then continue
          isMatch := true
          mi := i
          break
        let o := ob.getD mi default
        if isMatch && !fl.groupBy then
          if revSet then
            if (rev != revIdx) != o.desc then isMatch := false
          else
            rev := revIdx != o.desc
            if rev then revMask := revMask ||| bit iLoop
            revSet := true
        -- (NULLs placed against the index's order: sqlite reads them in two passes; here, they are sorted)
        if isMatch && o.bigNull then isMatch := false
        if isMatch then
          if iColumn == -1 then distinctColumns := true
          obSat := obSat ||| bit mi
        else
          if j == 0 || j < nKeyCol then isOrderDistinct := false
          break
      if distinctColumns then isOrderDistinct := true
    if isOrderDistinct then
      orderDistinctMask := orderDistinctMask ||| bit iCur
      for i in [0:nOrderBy] do
        if hasAny obSat (bit i) then continue
        let o := ob.getD i default
        if o.mask == 0 && !o.const then continue
        if subset o.mask orderDistinctMask then obSat := obSat ||| bit i
  if obSat == obDone then return (nOrderBy, revMask)
  if !isOrderDistinct then
    for k in [0:nOrderBy] do
      let i := nOrderBy - 1 - k
      if i == 0 then break
      let m := bit i - 1
      if obSat &&& m == m then return (i, revMask)
    return (0, revMask)
  return (-1, revMask)

/-- A WherePath: loops for the first items of a join order. -/
structure Path where
  mask : Nat := 0
  rev : Nat := 0
  nRow : Int := 0
  rCost : Int := 0
  rUnsort : Int := 0
  isOrdered : Int := 0
  loops : Array Nat := #[]
  deriving Inhabited

/-- whereLoopIsNoBetter -/
def noBetter (q : Query) (c b : Loop) : Bool :=
  if !hasAny c.flags fIndexed || !hasAny b.flags fIndexed then true else
  let sz (l : Loop) : Int := ((q.items.getD l.item default).probes.getD (l.probe.getD 0) default).szIdxRow
  !(sz c < sz b)

/-- wherePathSolver: the cheapest order of loops, keeping the best few paths of each length; `nRowEst`: the query's
rows (0: the ORDER BY is not costed). -/
def solve (q : Query) (ls : Array Loop) (nRowEst : Int) : Option Path := Id.run do
  let nLoop := q.items.size
  let mxChoice := if nLoop ≤ 1 then 1 else if nLoop == 2 then 5 else 12
  let nOrderBy := if q.ob.isEmpty || nRowEst == 0 then 0 else q.ob.size
  let fl : ObFlags := { groupBy := q.obKind == .groupBy, distinctBy := q.obKind == .distinctBy }
  let mut aFrom : Array Path :=
    #[{ nRow := min q.nQueryLoop 48, isOrdered := if nOrderBy > 0 then (if nLoop > 0 then -1 else nOrderBy) else 0 }]
  for iLoop in [0:nLoop] do
    let mut aTo : Array Path := #[]
    let mut mxI := 0
    let mut mxCost : Int := 0
    let mut mxUnsort : Int := 0
    for pFrom in aFrom do
      for (l, li) in ls.zipIdx do
        if !subset l.prereq pFrom.mask then continue
        if hasAny (bit l.item) pFrom.mask then continue
        if hasAny l.flags fAuto && pFrom.nRow < 3 then continue
        let mut rUnsort := l.rRun + pFrom.nRow
        if l.rSetup != 0 then rUnsort := logEstAdd l.rSetup rUnsort
        rUnsort := logEstAdd rUnsort pFrom.rUnsort
        let nOut := pFrom.nRow + l.nOut
        let maskNew := pFrom.mask ||| bit l.item
        let (isOrdered, revMask) := if pFrom.isOrdered < 0 then
            satisfies q q.ob fl ls pFrom.loops iLoop l
          else (pFrom.isOrdered, pFrom.rev)
        let mut rCost := rUnsort
        if isOrdered ≥ 0 && isOrdered < nOrderBy then
          rCost := logEstAdd rUnsort (sortingCost q nRowEst nOrderBy isOrdered.toNat) + 3
        else
          rUnsort := rUnsort - 2
        let np : Path := { mask := maskNew, rev := revMask, nRow := nOut, rCost, rUnsort, isOrdered, loops := pFrom.loops.push li }
        match aTo.findIdx? (fun p => p.mask == maskNew && ((p.isOrdered < 0) == (isOrdered < 0) || iLoop + 1 == nLoop)) with
        | none =>
          if aTo.size ≥ mxChoice && (rCost > mxCost || (rCost == mxCost && rUnsort ≥ mxUnsort)) then continue
          if aTo.size < mxChoice then aTo := aTo.push np else aTo := aTo.setIfInBounds mxI np
        | some jj =>
          let p := aTo.getD jj default
          if p.rCost < rCost || (p.rCost == rCost && p.nRow < nOut)
              || (p.rCost == rCost && p.nRow == nOut && p.rUnsort < rUnsort)
              || (p.rCost == rCost && p.nRow == nOut && p.rUnsort == rUnsort && noBetter q l (ls.getD (p.loops.getD iLoop 0) default)) then
            continue
          aTo := aTo.setIfInBounds jj np
        if aTo.size ≥ mxChoice then
          mxI := 0
          mxCost := (aTo.getD 0 default).rCost
          mxUnsort := (aTo.getD 0 default).nRow
          for jj in [1:aTo.size] do
            let p := aTo.getD jj default
            if p.rCost > mxCost || (p.rCost == mxCost && p.rUnsort > mxUnsort) then
              mxCost := p.rCost
              mxUnsort := p.rUnsort
              mxI := jj
    aFrom := aTo
  return aFrom[0]?

/-- The plan: each level's loop (in join order), the levels read backwards, how many ORDER BY terms the order gives,
and the estimated output rows. -/
structure Plan where
  loops : Array Loop := #[]
  rev : Nat := 0
  nOBSat : Int := 0
  nRowOut : Int := 0
  deriving Inhabited

/-- whereShortCut: one table found through its rowid or a unique index, by equalities on constants. -/
def shortCut (q : Query) : Option Loop :=
  let item := q.items.getD 0 default
  if item.vtab.isSome then none else
  let firstConst (cs : Array Nat) : Option Nat := cs.find? fun ti => (q.terms.getD ti default).prereqRight == 0
  let ipk := if item.rowid then firstConst (scanTerms q.terms 0 (-1) (woEq ||| woIs) none) else none
  match ipk with
  | some ti => some { item := 0, probe := some 0, flags := fColEq ||| fIpk ||| fOneRow, terms := #[ti], nEq := 1, rRun := 33, nOut := 1 }
  | none =>
    item.probes.zipIdx.findSome? fun (pr, k) =>
      if pr.ipk || !pr.unique || pr.nKeyCol > 3 then none else
      let opMask := if pr.uniqNotNull then woEq ||| woIs else woEq
      let ts := (List.range pr.nKeyCol).filterMap fun j =>
        let c := pr.cols.getD j (-1)
        let chk := if c ≥ 0 then some (item.affs.getD c.toNat .blob, pr.colls.getD j .binary) else none
        firstConst (scanTerms q.terms 0 c opMask chk)
      if ts.length != pr.nKeyCol then none else
      some { item := 0, probe := some k, flags := fColEq ||| fOneRow ||| fIndexed ||| (if pr.covering then fIdxOnly else 0),
             terms := ts.toArray, nEq := pr.nKeyCol, rRun := 39, nOut := 1 }

/-- whereInterstageHeuristic: after the first pass, an item the chosen path reads through an equality keeps only its
constrained loops. -/
def interstage (ls : Array Loop) (path : Array Loop) : Array Loop := Id.run do
  let mut ls := ls
  for p in path do
    if hasAny p.flags fVtab then break
    if !hasAny p.flags (fColEq ||| fColNull ||| fColIn) then break
    ls := ls.map fun l => if l.item != p.item || hasAny l.flags (fConstraint ||| fAuto) then l else { l with prereq := allBits }
  return ls

/-- The plan whereShortCut gives: loop `l` alone. -/
def onePlan (q : Query) (l : Loop) : Plan := { loops := #[l], nOBSat := q.ob.size, nRowOut := 1 }

/-- sqlite3WhereBegin's planning without whereShortCut: every loop (whereLoopAddAll), then the solver. -/
def fullPlan (q : Query) : Plan := Id.run do
  if q.items.isEmpty then return {}
  let ls := addAll q
  let some p1 := solve q ls 0 | return {}
  let (ls, p) := if q.ob.isEmpty then (ls, p1) else
    let ls := interstage ls (p1.loops.map (ls.getD · default))
    (ls, (solve q ls (if p1.nRow < 0 then 1 else p1.nRow + 1)).getD p1)
  let loops := p.loops.map (ls.getD · default)
  let mut rev := 0
  let mut nOBSat : Int := 0
  if !q.ob.isEmpty then
    nOBSat := p.isOrdered
    if q.obKind != .distinctBy then
      rev := p.rev
      if nOBSat ≤ 0 then
        nOBSat := 0
        let last := loops.getD (loops.size - 1) default
        if !hasAny last.flags fOneRow && !(hasAny last.flags fIpk && hasAny last.flags fColIn) then
          let (r, m) := satisfies q q.ob { orderByLimit := true } ls p.loops (loops.size - 1) last
          if r == q.ob.size then rev := m
  return { loops, rev, nOBSat, nRowOut := p.nRow - (if q.wantDistinct then 30 else 0) }

/-- sqlite3WhereBegin's planning: the loops in join order. -/
def plan (q : Query) : Plan :=
  match (if q.items.size == 1 then shortCut q else none) with
  | some l => onePlan q l
  | none => fullPlan q

end Where

end LSql
