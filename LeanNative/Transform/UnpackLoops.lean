import Std.Data.TreeMap
import Std.Data.TreeSet
import LeanNative.Analysis.ObjTypes
import LeanNative.Transform.InlineGuard
import LeanNative.Transform.ParCheck
import LeanNative.Transform.RangeSpec

/-!
# Loops whose state travels in registers (`LeanNative.Transform.UnpackLoops`)

A loop over several variables reaches `LNIR0` as a function of one tuple. Each round takes the tuple apart
and builds the next one. `emit` runs the code of a function symbolically: an object that it can see being
built stays virtual, and only its fields are kept. A call that hands virtual objects to a function `f` becomes
a call of a *worker* of `f`, a new function whose parameters are the fields. A virtual object is built for real
only where it leaves this fragment.

The plan (which functions get workers, of what shape, and what is inlined) is untrusted. The theorem
`UnpackLoopsPass.runModule_refines` holds for every plan. It speaks of values and not of types: the types that a
plan gives to a worker are checked by `LLVMLower`, which refuses a call, jump or return that does not fit.
-/

namespace LeanNative.Transform.UnpackLoops

open LeanNative.IR LeanNative.IR.LNIR0
open LeanNative.Analysis.RangeFacts (Cmp)
open LeanNative.Transform.RangeSpec (Arith cmp? arith? cmpOp i64)

abbrev i8 : LNIRType := .scalar .i8

/-- A symbolic value: a variable of the new code, a literal, or a virtual object. -/
inductive SV where
  | var (y : VarId)
  | lit (l : Lit)
  | cell (c : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

/-- What is known of an object: its content, or the variable that holds it since it was built. -/
inductive SCell where
  | virt (rc tag : Nat) (objs : List SV) (scs : List (ScalarTy × SV))
  | real (y : VarId)
  deriving Repr, Inhabited, DecidableEq

abbrev Cells := List (Nat × SCell)
abbrev SEnv := List (VarId × SV)

def Cells.get (s : Cells) (c : Nat) : Option SCell := (s.find? (·.1 == c)).map (·.2)
def Cells.del (s : Cells) (c : Nat) : Cells := s.filter (·.1 != c)
def Cells.set (s : Cells) (c : Nat) (o : SCell) : Cells := (c, o) :: s.del c

def SEnv.get (e : SEnv) (x : VarId) : Option SV := (e.find? (·.1 == x)).map (·.2)
def SEnv.set (e : SEnv) (x : VarId) (v : SV) : SEnv := (x, v) :: e.filter (·.1 != x)

/-- A join point of the old code. `out` is the join point of the new code that stands for it, if there is one,
    and the virtual objects that its body was made for. -/
inductive SJP where
  | mk (id : JoinPointId) (params : List Param) (env : SEnv) (jps : List SJP) (body : Code)
      (out : Option (JoinPointId × Cells))
  deriving Inhabited

def SJP.id : SJP → JoinPointId
  | .mk i _ _ _ _ _ => i

/-- The join points that stay, for the search: no parameter is taken apart. -/
def shared : List SJP → List (JoinPointId × List Bool)
  | [] => []
  | .mk i ps _ _ _ (some _) :: r => (i, ps.map fun _ => false) :: shared r
  | _ :: r => shared r

/-- Where an inlined body returns to. `out` is the join point of the new code that stands for it, if there is one, and the
    objects that its body was made for. The join point has one parameter of the type `ty`. -/
structure Frame where
  dst : VarId
  ty  : LNIRType
  env : SEnv
  jps : List SJP
  k   : Code
  out : Option (JoinPointId × Cells) := none

/-- The shape of an argument: any value, or an unshared object of which only the fields are passed. -/
inductive Pat where
  | any (ty : LNIRType)
  | cell (tag : Nat) (objs : List Pat) (scs : List ScalarTy)
  deriving Repr, Inhabited, BEq

/-- The code that a worker runs on the result of its function: `k` with the result in `dst` and the variables
    `caps`, which the worker gets as further parameters. -/
structure Tail where
  dst  : VarId
  k    : Code
  caps : List (VarId × Pat)
  deriving Repr, Inhabited

structure Worker where
  name : String
  fn   : String
  pats : List Pat
  tail : Option Tail := none
  /-- The type of the result if it is not that of `fn`. -/
  retTy : Option LNIRType := none
  deriving Repr, Inhabited

structure Plan where
  workers : List Worker := []
  /-- Functions whose calls are inlined. -/
  inline  : List String := []
  /-- Functions for which the search still looks for a shape. -/
  wanted  : List String := []
  /-- Functions that get new code. -/
  decls   : List String := []
  /-- Bound on the names one body may use. -/
  limit   : Nat := 4000
  /-- Whether the object bound to this variable by an `alloc` before this code stays virtual. -/
  keep    : Bool → List (JoinPointId × List Bool) → Code → VarId → Bool := fun _ _ _ _ => false
  /-- Whether a join point stays one. Otherwise every jump gets a copy. It sees which variables hold virtual objects,
      the join point, its body, and the code that jumps to it. -/
  share   : Bool → List (JoinPointId × List Bool) → (VarId → Bool) → JoinPointId → List Param → Code → Code → Bool :=
    fun _ _ _ _ _ _ _ => false
  /-- Whether every object is built before this count goes down: a field of a virtual object may be all that is left of
      an object that is gone, and such an object can not be built later. -/
  early   : Cells → SV → Nat → Code → Bool := fun _ _ _ _ => false
  /-- Whether the code after a call should move into the worker: what the call binds, the code, and what it sees. -/
  fuse    : VarId → Code → List VarId → Option (List VarId) := fun _ _ _ => none
  /-- With 0 every call of the runtime is made, and every object is built before it. Otherwise a virtual object is deleted
      without a call, and one less than this many operations on `Nat`s on one path may get a test for small operands. -/
  guards  : Nat := 0
  /-- Functions for which `guards` is 0. -/
  plain   : List String := []

def Plan.start (P : Plan) (f : String) : Nat := if P.plain.contains f then 0 else P.guards

/-- Why there is no new code; only the search reads it. -/
inductive Miss where
  | stop
  | shape (fn : String) (pats : List Pat) (tail : Option Tail)
  deriving Repr, Inhabited

abbrev Out := Except Miss

/-! ## Straight-line steps -/

inductive Step where
  | lit (y : VarId) (l : Lit)
  | alloc (y : VarId) (tag : Nat) (objs : List VarId) (scs : List (VarId × ScalarTy))
  | set (u y i x : VarId)
  | inc (y : VarId) (n : Nat)
  | dec (y : VarId) (n : Nat)
  deriving Repr, Inhabited

def setter : String := "lean_native_rt_ctor_set"

def tyOf : Lit → LNIRType
  | .word s _ => .scalar s
  | .imm _ => .obj
  | .unit => .unit

def wrap : List Step → Code → Code
  | [], k => k
  | .lit y l :: r, k => .letLit y (tyOf l) l (wrap r k)
  | .alloc y t os ss :: r, k => .alloc y t os ss (wrap r k)
  | .set u y i x :: r, k => .call u .unit setter [y, i, x] (wrap r k)
  | .inc y n :: r, k => .rcInc y n (wrap r k)
  | .dec y n :: r, k => .rcDec y n (wrap r k)

/-- Store `xs` in the fields `i, i+1, …` of `y`. -/
def fill (y : VarId) : Nat → Nat → List VarId → List Step × Nat
  | n, _, [] => ([], n)
  | n, i, x :: xs =>
    let (r, n') := fill y (n + 2) (i + 1) xs
    (.lit n (.word .i32 (BitVec.ofNat 64 i)) :: .set (n + 1) y n x :: r, n')

mutual
/-- A variable that holds `v`. Virtual objects are built: with empty fields first, since a field may hold an
    object that is no longer live, which can be stored but not be an operand of `alloc`. The bounds are those of
    `lean_ctor_set`. -/
def hold : Nat → Nat → Cells → SV → Option (VarId × List Step × Nat × Cells)
  | 0, _, _, _ => none
  | _ + 1, n, s, .var y => some (y, [], n, s)
  | _ + 1, n, s, .lit l => some (n, [.lit n l], n + 1, s)
  | f + 1, n, s, .cell c =>
    match s.get c with
    | some (.real y) => some (y, [], n, s)
    | some (.virt rc tag objs scs) => do
      let (xs, a, n, s) ← holdAll f n s objs
      let (ys, b, n, s) ← holdAll f n s (scs.map (·.2))
      if rc = 1 ∧ tag < 244 ∧ xs.length < 256 ∧ s.get c = some (.virt rc tag objs scs) then
        let (st, n') := fill (n + 1) (n + 2) 0 xs
        some (n + 1, a ++ b ++ (.lit n (.imm 0) :: .alloc (n + 1) tag (xs.map fun _ => n) (ys.zip (scs.map (·.1))) :: st),
          n', s.set c (.real (n + 1)))
      else none
    | none => none

def holdAll : Nat → Nat → Cells → List SV → Option (List VarId × List Step × Nat × Cells)
  | 0, _, _, _ => none
  | _ + 1, n, s, [] => some ([], [], n, s)
  | f + 1, n, s, v :: vs => do
    let (y, a, n, s) ← hold f n s v
    let (ys, b, n, s) ← holdAll f n s vs
    some (y :: ys, a ++ b, n, s)
end

/-- `rcInc`. -/
def incr (s : Cells) (v : SV) (m : Nat) : Option (List Step × Cells) :=
  if m == 0 then none else
  match v with
  | .var y => some ([.inc y m], s)
  | .lit _ => some ([], s)
  | .cell c =>
    match s.get c with
    | some (.real y) => some ([.inc y m], s)
    | some (.virt rc tag os ss) => some ([], s.set c (.virt (rc + m) tag os ss))
    | none => none

mutual
/-- `rcDec`: a virtual object that dies drops its fields in order. -/
def decr : Nat → Cells → SV → Nat → Option (List Step × Cells)
  | 0, _, _, _ => none
  | f + 1, s, v, m =>
    if m == 0 then none else
    match v with
    | .var y => some ([.dec y m], s)
    | .lit _ => some ([], s)
    | .cell c =>
      match s.get c with
      | some (.real y) => some ([.dec y m], s)
      | some (.virt rc tag os ss) =>
        if m < rc then some ([], s.set c (.virt (rc - m) tag os ss))
        else if m == rc then decrAll f (s.del c) os
        else none
      | none => none

def decrAll : Nat → Cells → List SV → Option (List Step × Cells)
  | 0, _, _ => none
  | _ + 1, s, [] => some ([], s)
  | f + 1, s, v :: vs => do
    let (a, s) ← decr f s v 1
    let (b, s) ← decrAll f s vs
    some (a ++ b, s)
end

/-- Build the objects `cs`. -/
def holdCells : Nat → Cells → List Nat → Option (List Step × Nat × Cells)
  | n, s, [] => some ([], n, s)
  | n, s, c :: cs => do
    let (_, a, n, s) ← hold 100 n s (.cell c)
    let (b, n, s) ← holdCells n s cs
    some (a ++ b, n, s)

/-- The objects that are not built. -/
def virtuals : Cells → List Nat
  | [] => []
  | (c, .virt ..) :: r => c :: virtuals r
  | (_, .real _) :: r => virtuals r

/-- Build every object, before a call that stays and before a return: the function that is called or returned to may
    call the runtime, and nothing is assumed of what the runtime does when an object is missing. -/
def flush (n : Nat) (s : Cells) : Option (List Step × Nat × Cells) := do
  let (a, n, s) ← holdCells n s (virtuals s)
  if (virtuals s).isEmpty then some (a, n, s) else none

/-! ## Operations on virtual objects -/

/-- An object that was built is the variable that holds it. -/
def norm (s : Cells) : SV → SV
  | .cell c => match s.get c with
    | some (.real y) => .var y
    | _ => .cell c
  | v => v

def scalarAt : Nat → ScalarTy → List (ScalarTy × SV) → Option SV
  | _, _, [] => none
  | 0, s, (t, v) :: _ => if t == s && s.bits == 64 then some v else none
  | off, s, (t, _) :: rest => if off < t.byteSize then none else scalarAt (off - t.byteSize) s rest

/-- Operations on literals that decide which way the code goes. The rest is left to LLVM. -/
def foldLit : PrimOp → List Lit → Option Lit
  | .eq s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then some (.word .i1 (if s.clamp a == s.clamp b then 1#64 else 0#64)) else none
  | .ne s, [.word s1 a, .word s2 b] =>
    if s == s1 && s == s2 then some (.word .i1 (if s.clamp a != s.clamp b then 1#64 else 0#64)) else none
  | .ctorTag, [.imm t] => some (.word .i32 (BitVec.ofNat 64 t))
  | .box s, [.word s1 a] => if s == s1 && s.bits ≤ 32 then some (.imm (s.clamp a).toNat) else none
  | .unbox s, [.imm n] => if s.bits ≤ 32 then some (.word s (BitVec.ofNat 64 n)) else none
  | _, _ => none

/-- The branch for a literal. -/
def pickLit (l : Lit) : List (Alt Code) → Option Code → Option Code
  | [], d => d
  | .litAlt l' b :: r, d => if l'.normalized == l.normalized then some b else pickLit l r d
  | .ctorAlt t os ss b :: r, d =>
    match l with
    | .imm n => if n == t && os.isEmpty && ss.isEmpty then some b else pickLit l r d
    | _ => none

def litsOf : List SV → Option (List Lit)
  | [] => some []
  | .lit l :: r => (litsOf r).map (l :: ·)
  | _ => none

/-- The result of an operation that needs no code. -/
def fold (s : Cells) (op : PrimOp) (vs : List SV) : Option SV :=
  match op, vs with
  | .copy, [v] => some v
  | op, [.cell c] =>
    match s.get c with
    | some (.virt rc tag os ss) =>
      match op with
      | .projObj i => os[i]?
      | .projScalar off t => if off < os.length * 8 then none else scalarAt (off - os.length * 8) t ss
      | .ctorTag => some (.lit (.word .i32 (BitVec.ofNat 64 tag)))
      | .isShared => some (.lit (.word .i8 (if rc != 1 then 1#64 else 0#64)))
      | _ => none
    | _ => none
  | op, v :: vs =>
    match litsOf (v :: vs) with
    | some ls => (foldLit op ls).map .lit
    | none => none
  | _, _ => none

/-- `lean_native_rt_ctor_set` on a virtual object that a constructor can have made. -/
def store (s : Cells) (vs : List SV) : Option Cells :=
  match vs with
  | [.cell c, .lit (.word .i32 i), v] =>
    match s.get c with
    | some (.virt rc tag os ss) =>
      let i := (ScalarTy.i32.clamp i).toNat
      if rc == 1 && i < os.length && tag < 244 && os.length < 256 then some (s.set c (.virt 1 tag (os.set i v) ss)) else none
    | _ => none
  | _ => none

def deleter : String := "lean_native_rt_del_object"
def scalarSym : String := "lean_native_rt_is_scalar"
/-- The word of a small `Nat`. Not `lean_native_rt_unbox`: for a pointer that gives a number made from the address, so the
    laws by which a stage may move or drop an object can not hold for it. -/
def wordSym : String := "lean_native_rt_uint64_of_nat"
def boxSym : String := "lean_native_rt_box"

/-- The parts of the runtime that the new code calls. No function of the module may have such a name. -/
def reserved : List String := [setter, scalarSym, wordSym, boxSym]

/-- `lean_native_rt_del_object` on a virtual object: the cell goes, its fields stay. -/
def delete (s : Cells) (vs : List SV) : Option Cells :=
  match vs with
  | [.cell c] => match s.get c with
    | some (.virt ..) => some (s.del c)
    | _ => none
  | _ => none

/-- The calls of the runtime that change a virtual object. -/
def shim (fn : String) (s : Cells) (vs : List SV) : Option Cells :=
  if fn == setter then store s vs else if fn == deleter then delete s vs else none

/-! ## `Nat` operations while objects wait

A call of the runtime needs every object. An operation on two small `Nat`s does not need the runtime: after a test the
fast path does it in a register, and its objects stay virtual. The other path builds them and makes the call. -/

inductive NatOp where
  | cmp (op : Cmp)
  | arith (op : Arith)
  deriving Repr, Inhabited, DecidableEq

def natOp? (fn : String) : Option NatOp := ((cmp? fn).map .cmp).or ((arith? fn).map .arith)

/-- Operands below these bounds have a sum, or a product, below `2^63`. A literal operand leaves the other more room. -/
def bounds (op : Arith) (vs : List SV) : Nat × Nat :=
  match op, vs with
  | .mul, [_, .lit (.imm c)] => (2 ^ 63 / (c + 1), c + 1)
  | .mul, [.lit (.imm c), _] => (c + 1, 2 ^ 63 / (c + 1))
  | .mul, _ => (2 ^ 31, 2 ^ 31)
  | _, _ => (2 ^ 62, 2 ^ 62)

/-- `op` on the words `a` and `b`, which are below `2^63`. The names from `n` are free; the result is in `n + 6`. `miss` runs
    where the result may be too large for a small `Nat`. -/
def wordOp (op : NatOp) (L : Nat × Nat) (n : Nat) (a b : VarId) (miss k : Code) : Code :=
  let box (w : VarId) : Code := .call (n + 6) .obj boxSym [w] k
  let bounded (o : PrimOp) : Code :=
    .letLit n i64 (.word .i64 (BitVec.ofNat 64 L.1)) <| .letLit (n + 1) i64 (.word .i64 (BitVec.ofNat 64 L.2)) <|
    .letOp (n + 2) (.scalar .i1) (.ult .i64) [a, n] <| .letOp (n + 3) (.scalar .i1) (.ult .i64) [b, n + 1] <|
    .letOp (n + 4) (.scalar .i1) (.band .i1) [n + 2, n + 3] <|
    .cases (n + 4) [.litAlt (.word .i1 1) (.letOp (n + 5) i64 o [a, b] (box (n + 5)))] (some miss)
  match op with
  | .cmp o => .letOp n (.scalar .i1) (cmpOp o .i64) [a, b] <| .letOp (n + 6) i8 (.zext .i1 .i8) [n] k
  | .arith .add => bounded (.add .i64)
  | .arith .mul => bounded (.mul .i64)
  | .arith .div => .letOp n i64 (.udiv .i64) [a, b] (box n)
  | .arith .mod => .letOp n i64 (.urem .i64) [a, b] (box n)
  | .arith .sub =>
    .letLit n i64 (.word .i64 0) <| .letOp (n + 1) (.scalar .i1) (.ult .i64) [a, b] <|
    .letOp (n + 2) i64 (.sub .i64) [a, b] <| .letOp (n + 3) i64 (.select .i64) [n + 1, n, n + 2] (box (n + 3))

/-- `fast` with the result of `op` in `n + 12` if `a` and `b` are small `Nat`s and so is the result. Otherwise `slow`. -/
def small (op : NatOp) (L : Nat × Nat) (n : Nat) (a b : VarId) (fast slow : Code) : Code :=
  .jp n [] slow <| .call (n + 1) i8 scalarSym [a] <| .call (n + 2) i8 scalarSym [b] <|
  .letOp (n + 3) i8 (.band .i8) [n + 1, n + 2] <|
  .cases (n + 3) [.litAlt (.word .i8 1) (.call (n + 4) i64 wordSym [a] <| .call (n + 5) i64 wordSym [b] <|
    wordOp op L (n + 6) (n + 4) (n + 5) (.jmp n []) fast)] (some (.jmp n []))

/-- The branch for an object with this tag. Alternatives that bind fields are refused. -/
def pick (tag : Nat) : List (Alt Code) → Option Code → Option Code
  | [], d => d
  | .litAlt _ _ :: r, d => pick tag r d
  | .ctorAlt t os ss b :: r, d => if t == tag then (if os.isEmpty && ss.isEmpty then some b else none) else pick tag r d

/-! ## Workers -/

mutual
/-- The fields of `v` in the order of the parameters, if it has shape `p`; its objects leave `s`. -/
def split : Pat → Cells → SV → Option (List SV × Cells)
  | .any _, s, v => some ([v], s)
  | .cell tag ps ts, s, .cell c =>
    match s.get c with
    | some (.virt rc t os ss) =>
      if rc == 1 && t == tag && ss.map (·.1) == ts then do
        let (a, s) ← splitAll ps (s.del c) os
        some (a ++ ss.map (·.2), s)
      else none
    | _ => none
  | .cell .., _, _ => none

def splitAll : List Pat → Cells → List SV → Option (List SV × Cells)
  | [], s, [] => some ([], s)
  | p :: ps, s, v :: vs => do
    let (a, s) ← split p s v
    let (b, s) ← splitAll ps s vs
    some (a ++ b, s)
  | _, _, _ => none
end

mutual
/-- The other direction: a value of shape `p` whose fields are the parameters `n, n+1, …`. -/
def join : Pat → Nat → Cells → SV × List Param × Nat × Cells
  | .any ty, n, s => (.var n, [{ id := n, ty }], n + 1, s)
  | .cell tag ps ts, n, s =>
    let (os, a, n, s) := joinAll ps n s
    let ss := ts.mapIdx fun i t => (t, SV.var (n + i))
    let b := ts.mapIdx fun i t => { id := n + i, ty := .scalar t }
    let n := n + ts.length
    (.cell n, a ++ b, n + 1, s.set n (.virt 1 tag os ss))

def joinAll : List Pat → Nat → Cells → List SV × List Param × Nat × Cells
  | [], n, s => ([], [], n, s)
  | p :: ps, n, s =>
    let (v, a, n, s) := join p n s
    let (vs, b, n, s) := joinAll ps n s
    (v :: vs, a ++ b, n, s)
end

def bindAll : List Param → List SV → SEnv → Option SEnv
  | [], [], e => some e
  | p :: ps, v :: vs, e => bindAll ps vs (e.set p.id v)
  | _, _, _ => none

/-- Whether `x` holds a virtual object, for the search. -/
def isVirtual (s : Cells) (env : SEnv) (x : VarId) : Bool :=
  match env.get x with
  | some (.cell c) => match s.get c with
    | some (.virt ..) => true
    | _ => false
  | _ => false

/-- The shape of an argument, for the search. -/
def shapeOf : Nat → Cells → SV → Pat
  | f + 1, s, .cell c =>
    match s.get c with
    | some (.virt 1 tag os ss) => .cell tag (os.map (shapeOf f s)) (ss.map (·.1))
    | _ => .any .obj
  | _, _, .lit l => .any (tyOf l)
  | _, _, _ => .any .obj

def Pat.isCell : Pat → Bool
  | .cell .. => true
  | _ => false

mutual
/-- Whether shape `p` keeps every object of shape `q` in pieces, for the search. -/
def Pat.covers : Pat → Pat → Bool
  | .any _, q => !q.isCell
  | .cell t ps ts, .cell t' qs ts' => t == t' && ts == ts' && coversAll ps qs
  | .cell .., .any _ => false
def coversAll : List Pat → List Pat → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.covers q && coversAll ps qs
  | _, _ => false
end

/-- `x := call; ret x` returns to where the caller returns to. -/
def push (x : VarId) (ty : LNIRType) (env : SEnv) (jps : List SJP) (k : Code) (K : List Frame) : List Frame :=
  match k with
  | .ret y => if x == y then K else { dst := x, ty, env, jps, k } :: K
  | _ => { dst := x, ty, env, jps, k } :: K

/-- Whether `v` is still used after a call that returns to `K`, when `tail` moves into the worker. -/
def usedAfter (K : List Frame) (tail : Option Tail) (v : SV) : Bool :=
  match K, tail with
  | [], _ => false
  | _, none => true
  | fr :: _, some t => t.caps.any fun (x, _) => fr.env.get x == some v

/-- For every parameter: whether it is borrowed and its object is used after the call. Such an object stays whole. -/
def heldArgs (d : Option Decl) (used : SV → Bool) (vs : List SV) : List Bool :=
  match d with
  | some d => List.zipWith (fun (q : Param) v => q.borrow && used v) d.params vs
  | none => vs.map fun _ => false

/-- A call of `fn` as a call of `w`: the arguments, and where the worker returns to. -/
def enter (w : Worker) (fn : String) (s : Cells) (vs : List SV) (K : List Frame) : Option (List SV × Cells × List Frame) :=
  if w.fn != fn then none else
  match w.tail, K with
  | none, K => (splitAll w.pats s vs).map fun (vs, s) => (vs, s, K)
  | some t, fr :: K => do
    if !(fr.dst == t.dst && fr.k.exactEq t.k) then none else
    let ws ← (t.caps.map (·.1)).mapM fr.env.get
    let (vs, s) ← splitAll (w.pats ++ t.caps.map (·.2)) s (vs ++ ws)
    return (vs, s, K)
  | some _, [] => none

/-- A jump with `v` to the join point `j` that stands for a frame, if the objects `s0` are as they were where it is. -/
def arrive (n : Nat) (s : Cells) (v : SV) : JoinPointId × Cells → Option (List Step × JoinPointId × VarId × Nat)
  | (j, s0) => do
    let (y, a, n, s) ← hold 100 n s v
    let (b, n, s) ← flush n s
    if s0.all fun (c, _) => s.get c = s0.get c then some (a ++ b, j, y, n) else none

/-- `k` after the join points of `tails`. -/
def joins : List (Nat × LNIRType × Code) → Code → Code
  | [], k => k
  | (j, ty, body) :: r, k => .jp j [{ id := j + 1, ty }] body (joins r k)

/-! ## The new code of a body -/

mutual
def testsAlts : List (Alt Code) → Nat
  | [] => 0
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => max (tests b) (testsAlts r)
def testsOpt : Option Code → Nat
  | none => 0
  | some d => tests d
/-- At least the calls of `scalarSym` on any path of the code, up to a jump out of it. `small` makes two for an operation. -/
def tests : Code → Nat
  | .call _ _ f _ k => tests k + if f == scalarSym then 1 else 0
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => tests k
  | .cases _ as d => max (testsAlts as) (testsOpt d)
  | .jp _ _ b k => tests b + tests k
  | .guard _ a b => max (tests a) (tests b)
  | .jmp .. | .ret _ | .unreachable => 0
end

/-- What is left of `g` for the code before a join point with this body: a path through both has its tests in both. With
    1 no operation gets a test; 0 would also mean that every object is built before a call that frees one. -/
def left (g : Nat) (body : Code) : Nat := if g == 0 then 0 else max 1 (g - (tests body + 1) / 2)

def lift {α : Type} (o : Option α) : Out α := match o with | some a => .ok a | none => .error .stop

mutual
/-- The new code for `c`. `n` is the next free name, `s` the virtual objects, `env` and `jps` what the old code
    sees, `K` the inlined calls that `c` returns to. -/
def emit (P : Plan) (decls : List Decl) : Nat → Nat → Nat → Cells → SEnv → List SJP → List Frame → Code → Out (Code × Nat)
  | 0, _, _, _, _, _, _, _ => .error .stop
  | f + 1, g, n, s, env, jps, K, c =>
    if P.limit < n then .error .stop else
    match c with
    | .letLit x _ l k => emit P decls f g (n + 1) s (env.set x (.lit l)) jps K k
    | .letOp x ty op args k => do
      let vs ← lift (args.mapM env.get)
      match fold s op (vs.map (norm s)) with
      | some v => emit P decls f g (n + 1) s (env.set x v) jps K k
      | none =>
        let (ys, a, n, s) ← lift (holdAll 100 n s vs)
        let (k', n') ← emit P decls f g (n + 1) s (env.set x (.var n)) jps K k
        return (wrap a (.letOp n ty op ys k'), n')
    | .alloc x tag os ss k => do
      let vs ← lift (os.mapM env.get)
      let ws ← lift ((ss.map (·.1)).mapM env.get)
      if P.keep (!K.isEmpty) (shared jps) k x then
        emit P decls f g (n + 1) (s.set n (.virt 1 tag vs ((ss.map (·.2)).zip ws))) (env.set x (.cell n)) jps K k
      else
        let (ys, a, n, s) ← lift (holdAll 100 n s vs)
        let (zs, b, n, s) ← lift (holdAll 100 n s ws)
        let (k', n') ← emit P decls f g (n + 1) s (env.set x (.var n)) jps K k
        return (wrap (a ++ b) (.alloc n tag ys (zs.zip (ss.map (·.2))) k'), n')
    | .rcInc x m k => do
      let v ← lift (env.get x)
      let (a, s) ← lift (incr s v m)
      let (k', n') ← emit P decls f g (n + 1) s env jps K k
      return (wrap a k', n')
    | .rcDec x m k => do
      let v ← lift (env.get x)
      let (b, n, s) ← lift (if P.early s v m k then flush n s else some ([], n, s))
      let (a, s) ← lift (decr 100 s v m)
      let (k', n') ← emit P decls f g (n + 1) s env jps K k
      return (wrap (b ++ a) k', n')
    | .call x ty fn args k => do
      if P.workers.any (·.name == fn) then .error .stop else
      let vs ← lift (args.mapM env.get)
      let outside := decls.all (·.name != fn)
      match (if outside && (0 < g || fn == setter) then shim fn s (vs.map (norm s)) else none) with
      | some s => emit P decls f g (n + 1) s (env.set x (.lit .unit)) jps K k
      | none =>
      match (if outside && 1 < g && !(virtuals s).isEmpty then natOp? fn else none) with
      | some op => do
        let (ys, a, n, s) ← lift (holdAll 100 n s vs)
        match ys with
        | [y, z] => do
          let L := match op with | .arith o => bounds o vs | .cmp _ => (0, 0)
          let (fast, n1) ← emit P decls f (g - 1) (n + 13) s (env.set x (.var (n + 12))) jps K k
          if n + 13 ≤ n1 then do
            let (b, n2, s) ← lift (flush n1 s)
            let (ts, n3, K') ← tails P decls f n2 s K
            let (slow, n4) ← emit P decls f 0 (n3 + 1) s (env.set x (.var n3)) jps K' k
            return (wrap a (small op L n y z fast (wrap b (joins ts (.call n3 ty fn ys slow)))), n4)
          else .error .stop
        | _ => .error .stop
      | none =>
      match (if P.inline.contains fn then decls.find? (·.name == fn) else none) with
      | some d => do
        let e ← lift (bindAll d.params vs [])
        emit P decls f g (n + 1) s e [] (push x ty env jps k K) d.body
      | none =>
      let K' := push x ty env jps k K
      let tail := match K' with
        | [] => none
        | fr :: _ => (P.fuse fr.dst fr.k (fr.env.map (·.1))).map fun xs =>
          { dst := fr.dst, k := fr.k, caps := xs.map fun x => (x, match fr.env.get x with
              | some v => if vs.contains v then .any .obj else shapeOf 6 s v
              | none => .any .obj) : Tail }
      let callee := decls.find? (·.name == fn)
      let ps := List.zipWith (fun h v => if h then .any .obj else shapeOf 6 s v) (heldArgs callee (usedAfter K' tail) vs) vs
      if P.wanted.contains fn && (ps.any Pat.isCell || tail.isSome) && !(P.workers.any fun w =>
          w.fn == fn && coversAll w.pats ps && w.tail.isSome == tail.isSome) then .error (.shape fn ps tail) else
      let fits := P.workers.filter fun w => (List.zipWith (· && Pat.isCell ·) (heldArgs callee (usedAfter K' w.tail) vs) w.pats).all not
      match fits.findSome? fun w => (enter w fn s vs K').map (w, ·) with
      | some (w, vs, s, K') => do
        let (ys, a, n, s) ← lift (holdAll 100 n s vs)
        let (b, n, s) ← lift (flush n s)
        let (k', n') ← back P decls f g (n + 1) s (.var n) K'
        return (wrap (a ++ b) (.call n (w.retTy.getD ty) w.name ys k'), n')
      | none => do
        let (ys, a, n, s) ← lift (holdAll 100 n s vs)
        let (b, n, s) ← lift (flush n s)
        let (k', n') ← emit P decls f g (n + 1) s (env.set x (.var n)) jps K k
        return (wrap (a ++ b) (.call n ty fn ys k'), n')
    | .cases x alts d? => do
      let v ← lift (env.get x)
      match norm s v with
      | .lit l =>
        match pickLit l alts d? with
        | some b => emit P decls f g (n + 1) s env jps K b
        | none => .error .stop
      | .cell c =>
        match s.get c with
        | some (.virt _ tag _ _) =>
          let b ← lift (pick tag alts d?)
          emit P decls f g (n + 1) s env jps K b
        | _ => .error .stop
      | .var y => do
        let (alts, n) ← emitAlts P decls f g (n + 1) s env jps K alts
        match d? with
        | none => return (.cases y alts none, n)
        | some d => do
          let (d', n') ← emit P decls f g (n + 1) s env jps K d
          return (.cases y alts (some d'), n')
    | .jp id ps body k => do
      let jps' := jps.filter (·.id != id)
      if P.share (!K.isEmpty) (shared jps) (isVirtual s env) id ps body k then
        let vs := ps.mapIdx fun i _ => SV.var (n + 1 + i)
        let e ← lift (bindAll ps vs env)
        let j := SJP.mk id ps env jps body none
        let (body', n1) ← emit P decls f g (n + 1 + ps.length) s e (j :: jps') K body
        if n + 1 ≤ n1 then do
          let (k', n2) ← emit P decls f (left g body') n1 s env (.mk id ps env jps body (some (n, s)) :: jps') K k
          return (.jp n (ps.mapIdx fun i p => { id := n + 1 + i, ty := p.ty }) body' k', n2)
        else .error .stop
      else emit P decls f g (n + 1) s env (.mk id ps env jps body none :: jps') K k
    | .jmp id args => do
      let vs ← lift (args.mapM env.get)
      match jps.find? (·.id == id) with
      | some (.mk i ps e js body out) =>
        -- a function, so that a jump to a join point that stays does not make a copy only to throw it away
        let copy : Unit → Out (Code × Nat) := fun _ => do
          let e' ← lift (bindAll ps vs e)
          emit P decls f g (n + 1) s e' (.mk i ps e js body none :: js.filter (·.id != id)) K body
        match out with
        | none => copy ()
        | some (j, s0) =>
          match holdAll 100 n s vs with
          | some (ys, a, n, s') => if s' = s0 ∧ ys.length = ps.length then return (wrap a (.jmp j ys), n) else copy ()
          | none => copy ()
      | none => .error .stop
    | .ret x => do
      let v ← lift (env.get x)
      back P decls f g n s v K
    | .unreachable => return (.unreachable, n)
    | .reuse .. | .guard .. => .error .stop

/-- The new code that returns `v` to `K`. -/
def back (P : Plan) (decls : List Decl) : Nat → Nat → Nat → Cells → SV → List Frame → Out (Code × Nat)
  | 0, _, _, _, _, _ => .error .stop
  | f + 1, g, n, s, v, fr :: K =>
    match fr.out.bind (arrive n s v) with
    | some (a, j, y, n) => .ok (wrap a (.jmp j [y]), n)
    | none => emit P decls f g n s (fr.env.set fr.dst v) fr.jps K fr.k
  | _ + 1, _, n, s, v, [] => do
    let (y, a, n, s) ← lift (hold 100 n s v)
    let (b, n, _) ← lift (flush n s)
    return (wrap (a ++ b) (.ret y), n)

/-- A join point for every frame, so that the code after an operation that needed the runtime has each of them once. The
    objects `s` are all built. -/
def tails (P : Plan) (decls : List Decl) : Nat → Nat → Cells → List Frame → Out (List (Nat × LNIRType × Code) × Nat × List Frame)
  | 0, _, _, _ => .error .stop
  | _ + 1, n, _, [] => .ok ([], n, [])
  | f + 1, n, s, fr :: K => do
    let (ts, n1, K') ← tails P decls f n s K
    let (body, n2) ← back P decls f 0 (n1 + 2) s (.var (n1 + 1)) (fr :: K')
    if n1 + 2 ≤ n2 then return (ts ++ [(n1, fr.ty, body)], n2, { fr with out := some (n1, s) } :: K') else .error .stop

/-- The alternatives of a `cases` that stays. Every one takes its names after those of the one before. -/
def emitAlts (P : Plan) (decls : List Decl) : Nat → Nat → Nat → Cells → SEnv → List SJP → List Frame → List (Alt Code) →
    Out (List (Alt Code) × Nat)
  | 0, _, _, _, _, _, _, _ => .error .stop
  | _ + 1, _, n, _, _, _, _, [] => .ok ([], n)
  | f + 1, g, n, s, env, jps, K, a :: r => do
    let (a', n1) ← match a with
      | .litAlt l b => do
        let (b, n) ← emit P decls f g n s env jps K b
        pure (Alt.litAlt l b, n)
      | .ctorAlt t os ss b => do
        if os.isEmpty && ss.isEmpty then
          let (b, n) ← emit P decls f g n s env jps K b
          pure (Alt.ctorAlt t [] [] b, n)
        else .error .stop
    if n ≤ n1 then do
      let (r', n2) ← emitAlts P decls f g n1 s env jps K r
      return (a' :: r', n2)
    else .error .stop
end

/-! ## Modules -/

def fuel : Nat := 100000

/-- `d` with new code, or as it is. -/
def newDecl (P : Plan) (m : Module) (d : Decl) : Decl :=
  if P.decls.contains d.name then
    match emit P m.decls fuel (P.start d.name) (d.maxVar + 1) [] (d.params.map fun p => (p.id, .var p.id)) [] [] d.body with
    | .ok (body, _) => { d with body }
    | .error _ => d
  else d

def workerDecl (P : Plan) (m : Module) (w : Worker) : Out Decl := do
  let d ← lift (m.findDecl? w.fn)
  let caps := match w.tail with | some t => t.caps | none => []
  let (vs, params, n, s) := joinAll (w.pats ++ caps.map (·.2)) 0 []
  let e ← lift (bindAll d.params (vs.take w.pats.length) [])
  let K := match w.tail with
    | some t => [{ dst := t.dst, ty := d.retTy, env := (caps.map (·.1)).zip (vs.drop w.pats.length), jps := [], k := t.k }]
    | none => []
  let (body, _) ← emit P m.decls fuel (P.start w.fn) n s e [] K d.body
  return { name := w.name, params, retTy := w.retTy.getD d.retTy, body, recursive := true }

/-- A worker's name is new: no function, no function or constant from outside and no part of the runtime has it, and
    no call or address mentions it. -/
def free (m : Module) (name : String) : Bool :=
  (m.decls.all fun d => d.name != name && !d.body.callees.contains name) &&
  !m.externSigs.any (·.1 == name) && !m.constReads.any (·.1 == name) &&
  !name.startsWith "lean_native_rt_" && !m.decls.any fun d => (ThreadRules.takenAddrs d.body).contains name

def build (P : Plan) (m : Module) : Option Module := do
  if !(P.workers.all fun w => free m w.name) then none else
  if !(P.workers.map (·.name)).Nodup then none else
  if !((m.decls.map (·.name) ++ P.workers.map (·.name)).all (!reserved.contains ·)) then none else
  let ws ← (P.workers.mapM (workerDecl P m)).toOption
  return { m with decls := m.decls.map (newDecl P m) ++ ws }

/-- Who calls whom. -/
def callsOf (m : Module) : List (String × String) := m.decls.flatMap fun d => d.body.callees.map (d.name, ·)

/-- The names that each name calls. Trees and not hash tables, since a proof by evaluation runs this. -/
abbrev Next := Std.TreeMap String (List String)

def nextOf (calls : List (String × String)) : Next :=
  calls.foldl (fun t (a, b) => t.insert a (b :: t.getD a [])) {}

/-- `seen` and the names that `last` leads to. `last` are the ones that came in the round before; every name is in it once. -/
def leadsFrom (next : Next) : Nat → List String → Std.TreeSet String → Std.TreeSet String
  | 0, _, seen => seen
  | n + 1, last, seen =>
    let (more, seen) := (last.flatMap (next.getD · [])).foldl (fun (more, seen) b =>
      if seen.contains b then (more, seen) else (b :: more, seen.insert b)) ([], seen)
    if more.isEmpty then seen else leadsFrom next n more seen

/-- The names that lead from `seen` in at most `n` calls, with `seen`. -/
def leadsToIn (next : Next) (n : Nat) (seen : List String) : List String :=
  (leadsFrom next n seen (.ofList seen)).toList

def leadsTo (calls : List (String × String)) : Nat → List String → List String := leadsToIn (nextOf calls)

/-- Whether no call of another function leads back to `f`. `f` may still call itself. -/
def onlySelfCycle (next : Next) (f : String) : Bool :=
  !(leadsToIn next next.size ((next.getD f []).filter (· != f))).contains f

/-- **No worker is on a cycle through another function.** The lowering writes `musttail` before a self call only
    (`LLVMLower.markFn`). Workers that lead to each other, also through other functions, would need stack for every round
    where the old loop needed none. The inliner works on a whole module or not at all, and it can turn two functions that
    call each other into one self call: if it takes the old module, it must take the new one.
    This is necessary for constant stack and not enough: code may stay after a self call of a worker that the later stages
    remove in the old loop. An empty plan changes nothing. `UnpackPlan.losesStack` looks for that in what the later stages leave. -/
def stackKept (P : Plan) (m m' : Module) : Bool :=
  let next := nextOf (callsOf m')
  (P.workers.isEmpty && P.decls.isEmpty) ||
    P.workers.all (fun w => onlySelfCycle next w.name) && (!InlineGuard.inlineForwardOK m || InlineGuard.inlineForwardOK m')

/-- The pass. `plan` is untrusted. The code before and after must pass `ObjTypes.typed`, or the module stays as it is:
    the check shows that the runtime's setter is handed nothing but objects. `stackKept` is about the stack, of which
    the theorems do not speak; the other half of that check is in `UnpackPlan.settle`. -/
def runModule (plan : Module → Plan) (m : Module) : Module :=
  match build (plan m) m with
  | some m' => if Analysis.ObjTypes.typed m && Analysis.ObjTypes.typed m' && stackKept (plan m) m m' then m' else m
  | none => m

end LeanNative.Transform.UnpackLoops
