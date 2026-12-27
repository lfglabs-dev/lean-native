import LeanNative.IR.LNIR0

/-!
# A branch around a signed division (`LeanNative.Transform.SignedDivBranch`)

The lowering of `sdiv` and `srem` replaces a zero divisor by one and selects the result afterwards. Both
selects wait for the divisor or the quotient, so a loop that feeds a remainder into the next one pays for
them each time round. C from `lean.h` tests the divisor and jumps, which costs nothing when predicted.

Where the divisor is not a nonzero literal, this pass makes the same test a guard: the division runs in
one arm, the other gives Lean's value for a zero divisor (the dividend, or zero), and both jump to the
rest of the code. In the first arm LLVM knows the divisor is not zero and drops the selects.

Unsigned division is left alone.
-/

namespace LeanNative.Transform.SignedDivBranch
open LeanNative.IR LeanNative.IR.LNIR0

/-- One division `d := op a b; k`, with the join `j` and the scratch variable `y`. -/
def split (j : JoinPointId) (y d : VarId) (t : LNIRType) (op : PrimOp) (s : ScalarTy) (a b : VarId)
    (zero : Code → Code) (k : Code) : Code :=
  .jp j [{ id := d, ty := t }] k <|
    .guard (.nonZero s b) (.letOp y t op [a, b] (.jmp j [y])) (zero (.jmp j [y]))

/-- `nz` holds the variables bound to a nonzero literal; it decides only whether the branch is worth it. -/
def letOp (j : JoinPointId) (y : VarId) (nz : List VarId) (d : VarId) (t : LNIRType) (op : PrimOp)
    (args : List VarId) (k : Code) : Code :=
  match op, args with
  | .srem s, [a, b] =>
    if nz.contains b then .letOp d t op args k
    else split j y d t op s a b (.letOp y t (.band s) [a, a]) k
  | .sdiv s, [a, b] =>
    if nz.contains b then .letOp d t op args k
    else split j y d t op s a b (.letLit y t (.word s 0)) k
  | _, _ => .letOp d t op args k

def nonzero : Lit → Bool
  | .word s w => s.clamp w != 0
  | _ => false

mutual
def go (j : JoinPointId) (y : VarId) (nz : List VarId) : Code → Code
  | .letLit d t l k => .letLit d t l (go j y (if nonzero l then d :: nz else nz.filter (· != d)) k)
  | .letOp d t op args k => letOp j y nz d t op args (go j y (nz.filter (· != d)) k)
  | .alloc d tag os ss k => .alloc d tag os ss (go j y nz k)
  | .reuse d slot tag os ss k => .reuse d slot tag os ss (go j y nz k)
  | .rcInc x n k => .rcInc x n (go j y nz k)
  | .rcDec x n k => .rcDec x n (go j y nz k)
  | .call d t f args k => .call d t f args (go j y nz k)
  | .cases x as df => .cases x (goAlts j y nz as) (goOpt j y nz df)
  | .jp i ps b k => .jp i ps (go j y nz b) (go j y nz k)
  | .guard c f r => .guard c (go j y nz f) (go j y nz r)
  | .ret x => .ret x
  | .jmp i args => .jmp i args
  | .unreachable => .unreachable
def goAlts (j : JoinPointId) (y : VarId) (nz : List VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (go j y nz b) :: goAlts j y nz as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (go j y nz b) :: goAlts j y nz as
def goOpt (j : JoinPointId) (y : VarId) (nz : List VarId) : Option Code → Option Code
  | none => none
  | some b => some (go j y nz b)
end

/-- Join ids and variables of the lowering are scoped, so one fresh pair serves every division. -/
def runDecl (d : Decl) : Decl :=
  { d with body := go (d.body.maxJp + 1) (d.maxVar + 1) [] d.body }

def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.SignedDivBranch
