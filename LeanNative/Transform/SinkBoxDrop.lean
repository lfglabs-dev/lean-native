import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Transform.Stop

/-!
# Move the drop of a known constructor cell to the next layout-compatible constructor allocation

Lean's compiler projects object and scalar fields from an algebraic constructor (or unboxes a
64-bit scalar box), drops the old cell, computes new field values, and allocates a new constructor:

    a := x.obj[0]; b := x.obj[1]; dec x; a' := f a; y := ctor tag [a', b] []

`sinkCode` moves `dec x` over pure `letLit`/`letOp` computations (excluding `isShared` and rebindings
of `x`) so that it stands directly before a layout-compatible `.alloc` where `PerceusReuse` can fuse
`rcDec x 1 + alloc` into `.reuse` (`lean_native_rt_reuse_or_alloc_ctor`).

Two facts guide which drops move and fuse:
* **Observed cell layout bounds (`CellHint`)**:
  - `.projObj idx [x]` proves `x` is a heap cell with `numObjs ≥ idx + 1` and `payloadBytes ≥ 8 * (idx + 1)`.
  - `.projScalar byteOff s [x]` proves `x` is a heap cell with `numObjs ≤ byteOff / 8` and
    `payloadBytes ≥ byteOff + s.byteSize`.
  - `.alloc dst tag objs scs` / `.reuse dst _ tag objs scs` (non-nullary, non-`.i1`, `< 256` fields)
    proves `dst` has exact `(numObjs, payloadBytes)`.
* **Heap preservation across pure steps**: the moved-over instructions neither rebind `x` nor read a
  reference count (`op != .isShared`), and none of them calls, allocates, or mutates the heap.

The move by itself keeps results and heap identically for every oracle and admission (`SinkBoxDropProofs`).
-/

namespace LeanNative.Transform.SinkBoxDrop
open LeanNative.IR LeanNative.IR.LNIR0

/-- Observed layout bounds for a known heap constructor cell:
    - `minObjs`: lower bound on object pointer fields,
    - `maxObjs?`: upper bound on object pointer fields (`some (byteOff / 8)` from scalar reads),
    - `minBytes`: lower bound on payload bytes `8 * numObjs + scalarBytes`,
    - `hasBox64At0`: `true` when `.projScalar 0 .i64` (or an `isBox` allocation) witnessed `0`
      object fields and an 8-byte scalar word at payload offset `0`,
    - `exact`: `true` when created by a local `alloc`/`reuse` so `(minObjs, minBytes)` are exact. -/
structure CellHint where
  minObjs     : Nat := 0
  maxObjs?    : Option Nat := some 0
  minBytes    : Nat := 8
  hasBox64At0 : Bool := true
  exact       : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A variable known to hold a heap constructor cell together with its observed `CellHint`. -/
structure KnownBox where
  id   : VarId
  hint : CellHint := {}
  deriving DecidableEq, Repr, Inhabited

instance (n : Nat) : OfNat KnownBox n := ⟨{ id := n }⟩

abbrev Boxes := List KnownBox

def forget (boxes : Boxes) (x : VarId) : Boxes := boxes.filter (·.id != x)

def lookupHint? (boxes : Boxes) (x : VarId) : Option CellHint :=
  (boxes.find? (·.id == x)).map (·.hint)

def containsBox (boxes : Boxes) (x : VarId) : Bool :=
  (lookupHint? boxes x).isSome

/-- Every new name walks the list of known cells, so the list stays short: a function with many
live cells keeps the latest ones, and an older cell is only a missed reuse. -/
def maxBoxes : Nat := 32

def mergeHint (old new : CellHint) : CellHint :=
  if old.exact then old
  else if new.exact then new
  else
    let minO := max old.minObjs new.minObjs
    { minObjs := minO
      maxObjs? := match old.maxObjs?, new.maxObjs? with
        | some a, some b => some (min a b)
        | some a, none => some a
        | none, some b => some b
        | none, none => none
      minBytes := max old.minBytes new.minBytes
      hasBox64At0 := (old.hasBox64At0 || new.hasBox64At0) && minO == 0
      exact := false }

/-- Record or refine `x` with observed layout `h`. A cell read again takes no second slot. -/
def note (boxes : Boxes) (x : VarId) (h : CellHint := {}) : Boxes :=
  let h' := match lookupHint? boxes x with | some old => mergeHint old h | none => h
  ⟨x, h'⟩ :: (forget boxes x).take (maxBoxes - 1)

/-- After `dst := op args`: an object or scalar field projection proves its source `x` is a heap
constructor cell and refines `x`'s `CellHint`. -/
def noteOp (boxes : Boxes) (dst : VarId) (op : PrimOp) (args : List VarId) : Boxes :=
  match op, args with
  | .projObj idx, [x] =>
    if x == dst then forget boxes dst
    else note (forget boxes dst) x
      { minObjs := idx + 1, maxObjs? := none, minBytes := 8 * (idx + 1),
        hasBox64At0 := false, exact := false }
  | .projScalar byteOff s, [x] =>
    if x == dst then forget boxes dst
    else note (forget boxes dst) x
      { minObjs := 0, maxObjs? := some (byteOff / 8), minBytes := byteOff + s.byteSize,
        hasBox64At0 := (byteOff == 0 && s == .i64), exact := false }
  | _, _ => forget boxes dst

/-- Does this allocation make a boxed 64-bit number? -/
def isBox (objs : List VarId) (scalars : List (VarId × ScalarTy)) : Bool :=
  match objs, scalars with
  | [], [(_, .i64)] => true
  | _, _ => false

def allocPayloadBytes (objs : List VarId) (scalars : List (VarId × ScalarTy)) : Nat :=
  8 * objs.length + scalars.foldl (fun acc (_, s) => acc + s.byteSize) 0

/-- Valid non-nullary heap constructor fields lowerable by `LLVMLower.emitCtorInitSeq`. -/
def isCtorFields (objs : List VarId) (scalars : List (VarId × ScalarTy)) : Bool :=
  objs.length < 256 && (!objs.isEmpty || !scalars.isEmpty) && !scalars.any (·.2 == .i1)

/-- Valid non-nullary heap constructor allocation (`tag < 244` preserves `RtReads.readsKnown`). -/
def isCtorShape (tag : Nat) (objs : List VarId) (scalars : List (VarId × ScalarTy)) : Bool :=
  tag < 244 && isCtorFields objs scalars

def CellHint.matchesAlloc (h : CellHint) (tag : Nat) (objs : List VarId)
    (scalars : List (VarId × ScalarTy)) : Bool :=
  isCtorShape tag objs scalars &&
  ((h.hasBox64At0 && h.minBytes == 8 && isBox objs scalars) ||
   (let nObj := objs.length
    let nBytes := allocPayloadBytes objs scalars
    nObj == h.minObjs &&
    nBytes == h.minBytes &&
    (match h.maxObjs? with | some mx => decide (nObj ≤ mx) | none => true)))

def canReuseAny (slot : VarId) (tag : Nat) (objs : List VarId)
    (scalars : List (VarId × ScalarTy)) : Bool :=
  isCtorShape tag objs scalars && !objs.contains slot

def canReuseHint (h : CellHint) (slot : VarId) (tag : Nat) (objs : List VarId)
    (scalars : List (VarId × ScalarTy)) : Bool :=
  !objs.contains slot && h.matchesAlloc tag objs scalars

def canReuseBox (boxes : Boxes) (slot : VarId) (tag : Nat) (objs : List VarId)
    (scalars : List (VarId × ScalarTy)) : Bool :=
  match lookupHint? boxes slot with
  | some h => canReuseHint h slot tag objs scalars
  | none => false

theorem canReuseHint_implies_any {h : CellHint} {slot : VarId} {tag : Nat}
    {objs : List VarId} {scs : List (VarId × ScalarTy)}
    (hc : canReuseHint h slot tag objs scs = true) :
    canReuseAny slot tag objs scs = true := by
  simp only [canReuseHint, CellHint.matchesAlloc, canReuseAny, Bool.and_eq_true] at hc ⊢
  exact ⟨hc.2.1, hc.1⟩

theorem canReuseBox_implies_any {boxes : Boxes} {slot : VarId} {tag : Nat}
    {objs : List VarId} {scs : List (VarId × ScalarTy)}
    (hc : canReuseBox boxes slot tag objs scs = true) :
    canReuseAny slot tag objs scs = true := by
  unfold canReuseBox at hc
  split at hc
  · exact canReuseHint_implies_any hc
  · cases hc

theorem canReuseBox_not_mem_objs {boxes : Boxes} {slot : VarId} {tag : Nat}
    {objs : List VarId} {scs : List (VarId × ScalarTy)}
    (hc : canReuseBox boxes slot tag objs scs = true) :
    slot ∉ objs := by
  have ha := canReuseBox_implies_any hc
  simp only [canReuseAny, Bool.and_eq_true, List.contains_eq_mem,
    Bool.not_eq_true', decide_eq_false_iff_not] at ha
  exact ha.2

def noteAlloc (boxes : Boxes) (dst : VarId) (objs : List VarId)
    (scalars : List (VarId × ScalarTy)) : Boxes :=
  if isCtorFields objs scalars then
    let exactHint : CellHint :=
      { minObjs := objs.length
        maxObjs? := some objs.length
        minBytes := allocPayloadBytes objs scalars
        hasBox64At0 := isBox objs scalars
        exact := true }
    ⟨dst, exactHint⟩ :: (forget boxes dst).take (maxBoxes - 1)
  else forget boxes dst

/-- `k` with `rcDec x 1` placed directly before its first layout-compatible constructor allocation,
    when only literals and heap-preserving primitives stand in between. -/
def sink (h : CellHint) (x : VarId) : Code → Except Stop Code
  | here@(.letLit d t l k) => if d == x then .error here else (sink h x k).map (.letLit d t l)
  | here@(.letOp d t op args k) =>
    if d == x || op == .isShared then .error here else (sink h x k).map (.letOp d t op args)
  | here@(.alloc _ tag objs scs _) =>
    if canReuseHint h x tag objs scs then .ok (.rcDec x 1 here) else .error here
  | here => .error here

def sinkDrop? (h : CellHint) (x : VarId) (k : Code) : Option Code := (sink h x k).toOption

/-- Context-free over-approximation of `sinkDrop?` for `Eligible.PerceusReuse`: succeeds whenever
    *some* `CellHint` could sink `rcDec x 1` to a valid constructor `.alloc`. -/
def sinkAny (x : VarId) : Code → Except Stop Code
  | here@(.letLit d t l k) => if d == x then .error here else (sinkAny x k).map (.letLit d t l)
  | here@(.letOp d t op args k) =>
    if d == x || op == .isShared then .error here else (sinkAny x k).map (.letOp d t op args)
  | here@(.alloc _ tag objs scs _) =>
    if canReuseAny x tag objs scs then .ok (.rcDec x 1 here) else .error here
  | here => .error here

def sinkAnyDrop? (x : VarId) (k : Code) : Option Code := (sinkAny x k).toOption

theorem sinkDrop?_eqs (h : CellHint) :
    (∀ x d t l k, sinkDrop? h x (.letLit d t l k) =
      if d == x then none else (sinkDrop? h x k).map (.letLit d t l)) ∧
    (∀ x d t op args k, sinkDrop? h x (.letOp d t op args k) =
      if d == x || op == .isShared then none else (sinkDrop? h x k).map (.letOp d t op args)) ∧
    (∀ x d tag objs scs k, sinkDrop? h x (.alloc d tag objs scs k) =
      if canReuseHint h x tag objs scs then some (.rcDec x 1 (.alloc d tag objs scs k)) else none) ∧
    (∀ x d s t os ss k, sinkDrop? h x (.reuse d s t os ss k) = none) ∧
    (∀ x y n k, sinkDrop? h x (.rcInc y n k) = none) ∧
    (∀ x y n k, sinkDrop? h x (.rcDec y n k) = none) ∧
    (∀ x d t f as k, sinkDrop? h x (.call d t f as k) = none) ∧
    (∀ x y as d, sinkDrop? h x (.cases y as d) = none) ∧
    (∀ x j ps b k, sinkDrop? h x (.jp j ps b k) = none) ∧
    (∀ x j as, sinkDrop? h x (.jmp j as) = none) ∧
    (∀ x c f r, sinkDrop? h x (.guard c f r) = none) ∧
    (∀ x y, sinkDrop? h x (.ret y) = none) ∧
    (∀ x, sinkDrop? h x .unreachable = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [sinkDrop?, sink]

theorem sinkAnyDrop?_eqs :
    (∀ x d t l k, sinkAnyDrop? x (.letLit d t l k) =
      if d == x then none else (sinkAnyDrop? x k).map (.letLit d t l)) ∧
    (∀ x d t op args k, sinkAnyDrop? x (.letOp d t op args k) =
      if d == x || op == .isShared then none else (sinkAnyDrop? x k).map (.letOp d t op args)) ∧
    (∀ x d tag objs scs k, sinkAnyDrop? x (.alloc d tag objs scs k) =
      if canReuseAny x tag objs scs then some (.rcDec x 1 (.alloc d tag objs scs k)) else none) ∧
    (∀ x d s t os ss k, sinkAnyDrop? x (.reuse d s t os ss k) = none) ∧
    (∀ x y n k, sinkAnyDrop? x (.rcInc y n k) = none) ∧
    (∀ x y n k, sinkAnyDrop? x (.rcDec y n k) = none) ∧
    (∀ x d t f as k, sinkAnyDrop? x (.call d t f as k) = none) ∧
    (∀ x y as d, sinkAnyDrop? x (.cases y as d) = none) ∧
    (∀ x j ps b k, sinkAnyDrop? x (.jp j ps b k) = none) ∧
    (∀ x j as, sinkAnyDrop? x (.jmp j as) = none) ∧
    (∀ x c f r, sinkAnyDrop? x (.guard c f r) = none) ∧
    (∀ x y, sinkAnyDrop? x (.ret y) = none) ∧
    (∀ x, sinkAnyDrop? x .unreachable = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [sinkAnyDrop?, sinkAny]

theorem sinkAny_none_implies_sinkDrop_none (h : CellHint) (x : VarId) :
    ∀ (c : Code), sinkAnyDrop? x c = none → sinkDrop? h x c = none
  | .letLit d t l k, ha => by
    simp only [sinkAnyDrop?_eqs, sinkDrop?_eqs] at ha ⊢
    split
    · rfl
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at ha ⊢
      exact sinkAny_none_implies_sinkDrop_none h x k ha
  | .letOp d t op args k, ha => by
    simp only [sinkAnyDrop?_eqs, sinkDrop?_eqs] at ha ⊢
    split
    · rfl
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at ha ⊢
      exact sinkAny_none_implies_sinkDrop_none h x k ha
  | .alloc d tag objs scs k, ha => by
    simp only [sinkAnyDrop?_eqs, sinkDrop?_eqs] at ha ⊢
    split
    · rename_i hc
      rw [ite_eq_left (canReuseHint_implies_any hc)] at ha; cases ha
    · rfl
  | .reuse .., _ | .rcInc .., _ | .rcDec .., _ | .call .., _ | .cases .., _
  | .jp .., _ | .jmp .., _ | .guard .., _ | .ret _, _ | .unreachable, _ => rfl

mutual
def sinkCode (boxes : Boxes) : Code → Code
  | .letLit d t l k => .letLit d t l (sinkCode (forget boxes d) k)
  | .letOp d t op args k => .letOp d t op args (sinkCode (noteOp boxes d op args) k)
  | .alloc d tag objs scs k => .alloc d tag objs scs (sinkCode (noteAlloc boxes d objs scs) k)
  | .reuse d s tag objs scs k => .reuse d s tag objs scs (sinkCode (noteAlloc boxes d objs scs) k)
  | .rcInc x n k => .rcInc x n (sinkCode boxes k)
  | .rcDec x n k =>
    let k' := sinkCode boxes k
    if n == 1 then
      match lookupHint? boxes x with
      | some h => (sinkDrop? h x k').getD (.rcDec x n k')
      | none => .rcDec x n k'
    else .rcDec x n k'
  | .call d t f args k => .call d t f args (sinkCode (forget boxes d) k)
  | .cases x alts df => .cases x (sinkAlts boxes alts) (sinkOpt boxes df)
  | .jp i ps b k => .jp i ps (sinkCode (ps.foldl (fun bs p => forget bs p.id) boxes) b) (sinkCode boxes k)
  | .jmp i args => .jmp i args
  | .guard c f r => .guard c (sinkCode boxes f) (sinkCode boxes r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def sinkAlts (boxes : Boxes) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (sinkCode boxes b) :: sinkAlts boxes as
  | .ctorAlt t os ss b :: as =>
    .ctorAlt t os ss (sinkCode (ss.foldl (fun bs p => forget bs p.1) (os.foldl forget boxes)) b) ::
      sinkAlts boxes as
def sinkOpt (boxes : Boxes) : Option Code → Option Code
  | none => none
  | some b => some (sinkCode boxes b)
end

def runDecl (d : Decl) : Decl := { d with body := sinkCode [] d.body }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.SinkBoxDrop
