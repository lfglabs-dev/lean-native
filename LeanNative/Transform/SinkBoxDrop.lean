import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Transform.Stop

/-!
# Move the drop of a boxed 64-bit number to the next boxed 64-bit allocation

Lean's compiler unboxes a number, drops the box, computes, and boxes the result:

    v := x.scalar[0]; dec x; w := v * c; y := box w

`sinkCode` moves `dec x` over the computation, so that it stands directly before the allocation
and `PerceusReuse` can write the result into the old cell. Two facts are needed:

* the size of the cell of `x`: a successful 64-bit read at byte offset 0 shows that the cell has no
  object fields and starts with a 64-bit scalar (`noteOp`). A longer cell is possible; the size test
  of `reuse` then allocates as before. Object types alone say nothing: an
  `.obj` variable is often an unboxed `Nat`;
* the moved-over instructions neither rebind `x` nor read a reference count, and none of them
  calls, allocates, or changes the heap.

The move by itself keeps results and heap exactly (`SinkBoxDropProofs`).
-/

namespace LeanNative.Transform.SinkBoxDrop
open LeanNative.IR LeanNative.IR.LNIR0

def forget (boxes : List VarId) (x : VarId) : List VarId := boxes.filter (· != x)

/-- Every new name walks the list of known boxes, so the list stays short: a function with many
live boxes keeps the latest ones, and an older box is only a missed reuse. -/
def maxBoxes : Nat := 32

/-- `x` is now a known box. A box that is read again takes no second place. -/
def note (boxes : List VarId) (x : VarId) : List VarId := x :: (forget boxes x).take (maxBoxes - 1)

/-- After `dst := op args`: a 64-bit read at offset 0 shows that the cell of its argument starts with
a 64-bit word and has no object fields. -/
def noteOp (boxes : List VarId) (dst : VarId) (op : PrimOp) (args : List VarId) : List VarId :=
  match op, args with
  | .projScalar 0 .i64, [x] => if x == dst then forget boxes dst else note (forget boxes dst) x
  | _, _ => forget boxes dst

/-- Does this allocation make a boxed 64-bit number? -/
def isBox (objs : List VarId) (scalars : List (VarId × ScalarTy)) : Bool :=
  match objs, scalars with
  | [], [(_, .i64)] => true
  | _, _ => false

def noteAlloc (boxes : List VarId) (dst : VarId) (objs : List VarId)
    (scalars : List (VarId × ScalarTy)) : List VarId :=
  if isBox objs scalars then note boxes dst else forget boxes dst

/-- `k` with `rcDec x 1` placed directly before its first boxed-number allocation, when only
    literals and heap-preserving primitives stand in between. In `sinkCode` this scan stays linear for
    all drops together: a drop that does not move stops the scan of every earlier drop, and an
    allocation takes one drop. On failure it returns the instruction where it stopped. -/
def sink (x : VarId) : Code → Except Stop Code
  | here@(.letLit d t l k) => if d == x then .error here else (sink x k).map (.letLit d t l)
  | here@(.letOp d t op args k) =>
    if d == x || op == .isShared then .error here else (sink x k).map (.letOp d t op args)
  | here@(.alloc _ _ objs scs _) => if isBox objs scs then .ok (.rcDec x 1 here) else .error here
  | here => .error here

def sinkDrop? (x : VarId) (k : Code) : Option Code := (sink x k).toOption

theorem sinkDrop?_eqs :
    (∀ x d t l k, sinkDrop? x (.letLit d t l k) =
      if d == x then none else (sinkDrop? x k).map (.letLit d t l)) ∧
    (∀ x d t op args k, sinkDrop? x (.letOp d t op args k) =
      if d == x || op == .isShared then none else (sinkDrop? x k).map (.letOp d t op args)) ∧
    (∀ x d tag objs scs k, sinkDrop? x (.alloc d tag objs scs k) =
      if isBox objs scs then some (.rcDec x 1 (.alloc d tag objs scs k)) else none) ∧
    (∀ x d s t os ss k, sinkDrop? x (.reuse d s t os ss k) = none) ∧
    (∀ x y n k, sinkDrop? x (.rcInc y n k) = none) ∧
    (∀ x y n k, sinkDrop? x (.rcDec y n k) = none) ∧
    (∀ x d t f as k, sinkDrop? x (.call d t f as k) = none) ∧
    (∀ x y as d, sinkDrop? x (.cases y as d) = none) ∧
    (∀ x j ps b k, sinkDrop? x (.jp j ps b k) = none) ∧
    (∀ x j as, sinkDrop? x (.jmp j as) = none) ∧
    (∀ x c f r, sinkDrop? x (.guard c f r) = none) ∧
    (∀ x y, sinkDrop? x (.ret y) = none) ∧
    (∀ x, sinkDrop? x .unreachable = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [sinkDrop?, sink]

mutual
def sinkCode (boxes : List VarId) : Code → Code
  | .letLit d t l k => .letLit d t l (sinkCode (forget boxes d) k)
  | .letOp d t op args k => .letOp d t op args (sinkCode (noteOp boxes d op args) k)
  | .alloc d tag objs scs k => .alloc d tag objs scs (sinkCode (noteAlloc boxes d objs scs) k)
  | .reuse d s tag objs scs k => .reuse d s tag objs scs (sinkCode (noteAlloc boxes d objs scs) k)
  | .rcInc x n k => .rcInc x n (sinkCode boxes k)
  | .rcDec x n k =>
    let k' := sinkCode boxes k
    if n == 1 && boxes.contains x then (sinkDrop? x k').getD (.rcDec x n k') else .rcDec x n k'
  | .call d t f args k => .call d t f args (sinkCode (forget boxes d) k)
  | .cases x alts df => .cases x (sinkAlts boxes alts) (sinkOpt boxes df)
  | .jp i ps b k => .jp i ps (sinkCode (ps.foldl (fun bs p => forget bs p.id) boxes) b) (sinkCode boxes k)
  | .jmp i args => .jmp i args
  | .guard c f r => .guard c (sinkCode boxes f) (sinkCode boxes r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def sinkAlts (boxes : List VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (sinkCode boxes b) :: sinkAlts boxes as
  | .ctorAlt t os ss b :: as =>
    .ctorAlt t os ss (sinkCode (ss.foldl (fun bs p => forget bs p.1) (os.foldl forget boxes)) b) ::
      sinkAlts boxes as
def sinkOpt (boxes : List VarId) : Option Code → Option Code
  | none => none
  | some b => some (sinkCode boxes b)
end

def runDecl (d : Decl) : Decl := { d with body := sinkCode [] d.body }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.SinkBoxDrop
