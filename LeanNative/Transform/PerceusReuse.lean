import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Transform.SinkBoxDrop
import LeanNative.Transform.Stop

/-!
# Pass 3: Perceus RC Borrow Cancellation & `rc == 1` Constructor Reuse (`LeanNative.Transform.PerceusReuse`)

Deterministic verified default pass:
1. **Zero-count RC elision**: `rcInc x 0 k → k`, `rcDec x 0 k → k`, and adjacent merging
   `rcInc x m (rcInc x n k) → rcInc x (m + n) k`.
2. **RC Borrow Pair Cancellation**:
   `rcInc x n k` where `k` performs pure read-only operations (`letLit`, `letOp` not shadowing `x`
   nor reading `.isShared`) followed immediately by `rcDec x n kRest` cancels both `rcInc` and `rcDec`
   (borrowing `x` across the read-only region).
3. **General Constructor FBIP `rc == 1` Reuse Fusion**:
   `rcDec slot 1 (.alloc dst tag objs scs k)`, where `SinkBoxDrop` (`noteOp`, `noteAlloc`) has
   witnessed that `slot` holds a heap constructor cell whose observed layout bounds (`CellHint`) are
   compatible with `(tag, objs, scs)` and `slot ∉ objs`, fuses into `.reuse dst slot tag objs scs k`.
   `runModule` first sinks such drops to the next compatible allocation (`SinkBoxDrop`). At runtime,
   `lean_native_rt_reuse_or_alloc_ctor` checks `rc == 1`, `num_objs`, and `byte_size`, reusing the
   cache-hot cell in-place or falling back to `lean_dec` + `lean_alloc_ctor`.
-/

namespace LeanNative.Transform.PerceusReuse

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.SinkBoxDrop (Boxes forget noteOp noteAlloc isBox containsBox canReuseBox)

/-- Strip a matching `rcDec x n` at the end of a pure read-only `letLit`/`letOp` prefix where `x`
    is never overwritten (`dst != x`) and zero heap mutations/calls occur. -/
def cancelBorrow (x : VarId) (n : Nat) : Code → Except Stop Code
  | here@(.rcDec src m kRest) =>
    if src == x then
      if m == n then .ok kRest
      else if n < m then .ok (.rcDec x (m - n) kRest)
      else .error here
    else .error here
  | here@(.letLit dst ty lit k) =>
    if dst == x then .error here
    else (cancelBorrow x n k).map (.letLit dst ty lit)
  | here@(.letOp dst ty op args k) =>
    if dst == x || op == .isShared then .error here
    else (cancelBorrow x n k).map (.letOp dst ty op args)
  | here => .error here

def cancelReadOnlyBorrow? (x : VarId) (n : Nat) (k : Code) : Option Code :=
  (cancelBorrow x n k).toOption

theorem cancel_eqs :
    (∀ x n src m k, cancelReadOnlyBorrow? x n (.rcDec src m k) =
      if src == x then
        if m == n then some k else if n < m then some (.rcDec x (m - n) k) else none
      else none) ∧
    (∀ x n dst ty lit k, cancelReadOnlyBorrow? x n (.letLit dst ty lit k) =
      if dst == x then none else (cancelReadOnlyBorrow? x n k).map (.letLit dst ty lit)) ∧
    (∀ x n dst ty op args k, cancelReadOnlyBorrow? x n (.letOp dst ty op args k) =
      if dst == x || op == .isShared then none
      else (cancelReadOnlyBorrow? x n k).map (.letOp dst ty op args)) ∧
    (∀ x n d t os ss k, cancelReadOnlyBorrow? x n (.alloc d t os ss k) = none) ∧
    (∀ x n d s t os ss k, cancelReadOnlyBorrow? x n (.reuse d s t os ss k) = none) ∧
    (∀ x n y m k, cancelReadOnlyBorrow? x n (.rcInc y m k) = none) ∧
    (∀ x n d t f as k, cancelReadOnlyBorrow? x n (.call d t f as k) = none) ∧
    (∀ x n y as d, cancelReadOnlyBorrow? x n (.cases y as d) = none) ∧
    (∀ x n j ps b k, cancelReadOnlyBorrow? x n (.jp j ps b k) = none) ∧
    (∀ x n j as, cancelReadOnlyBorrow? x n (.jmp j as) = none) ∧
    (∀ x n c f r, cancelReadOnlyBorrow? x n (.guard c f r) = none) ∧
    (∀ x n y, cancelReadOnlyBorrow? x n (.ret y) = none) ∧
    (∀ x n, cancelReadOnlyBorrow? x n .unreachable = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [cancelReadOnlyBorrow?, cancelBorrow]

mutual

def perceusAlt (boxes : Boxes) : Alt Code → Alt Code
  | .ctorAlt tag ob sb body =>
    let ov1 := ob.foldl forget boxes
    let ov2 := sb.foldl (fun acc p => forget acc p.1) ov1
    .ctorAlt tag ob sb (perceusCode ov2 body)
  | .litAlt l body => .litAlt l (perceusCode boxes body)

def perceusAltList (boxes : Boxes) : List (Alt Code) → List (Alt Code)
  | [] => []
  | a :: rest => perceusAlt boxes a :: perceusAltList boxes rest

def perceusOpt (boxes : Boxes) : Option Code → Option Code
  | none => none
  | some d => some (perceusCode boxes d)

/-- Total Perceus RC borrow & `rc == 1` constructor reuse pass over `LNIR0.Code`. -/
def perceusCode (boxes : Boxes) : Code → Code
  | .letLit dst ty lit k =>
    .letLit dst ty lit (perceusCode (forget boxes dst) k)
  | .letOp dst ty op args k =>
    .letOp dst ty op args (perceusCode (noteOp boxes dst op args) k)
  | .alloc dst tag objs scalars k =>
    .alloc dst tag objs scalars (perceusCode (noteAlloc boxes dst objs scalars) k)
  | .reuse dst slot tag objs scalars k =>
    .reuse dst slot tag objs scalars (perceusCode (noteAlloc boxes dst objs scalars) k)
  | .rcInc src n k =>
    let k' := perceusCode boxes k
    if n == 0 then k'
    else
      match k' with
      | .rcInc src2 m k2 =>
        if src == src2 then
          match cancelReadOnlyBorrow? src (n + m) k2 with
          | some kBorrowed => kBorrowed
          | none => .rcInc src (n + m) k2
        else
          match cancelReadOnlyBorrow? src n k' with
          | some kBorrowed => kBorrowed
          | none => .rcInc src n k'
      | _ =>
        match cancelReadOnlyBorrow? src n k' with
        | some kBorrowed => kBorrowed
        | none => .rcInc src n k'
  | .rcDec slot n k =>
    let k' := perceusCode boxes k
    if n == 0 then k'
    else
      match k' with
      | .alloc dst tag objs scalars kRest =>
        if n == 1 && containsBox boxes slot && canReuseBox boxes slot tag objs scalars then
          .reuse dst slot tag objs scalars kRest
        else
          .rcDec slot n k'
      | _ => .rcDec slot n k'
  | .call dst ty fn args k =>
    .call dst ty fn args (perceusCode (forget boxes dst) k)
  | .cases scrut alts default? =>
    .cases scrut (perceusAltList boxes alts) (perceusOpt boxes default?)
  | .jp id params body k =>
    let ovBody := params.foldl (fun acc p => forget acc p.id) boxes
    .jp id params (perceusCode ovBody body) (perceusCode boxes k)
  | .jmp id args =>
    .jmp id args
  | .guard cond fast ref =>
    .guard cond (perceusCode boxes fast) (perceusCode boxes ref)
  | .ret src => .ret src
  | .unreachable => .unreachable

end

def runDecl (d : Decl) : Decl := { d with body := perceusCode [] d.body }

/-- Cancellation and fusion, without moving drops. -/
def fuseModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

/-- The pass: move the drops of known constructor cells to the next compatible allocation, then cancel and fuse. -/
def runModule (m : Module) : Module := fuseModule (SinkBoxDrop.runModule m)

end LeanNative.Transform.PerceusReuse
