import Entry.Rule
import Rules.Size

/-!
# How large a kernel may be

The kernel is what the last step before the lowering makes, and it can have copies too: the choice of a body has a copy for each `&&` before it,
and the new slot is twice the word. So the limit of `Rules/Size.lean` holds for it as for the terms.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop

/-- What is left of `left` after one for every part. -/
def expWithin : {w : IntWidth} → Exp w → (left : Nat) → Option Nat
  | _, _, 0 => none
  | _, .lit _, i + 1 | _, .var _, i + 1 => some i
  | _, .bin _ a b, i + 1 | _, .cmp _ a b, i + 1 => (expWithin a i).bind (expWithin b)
  | _, .sel c a b, i + 1 => ((expWithin c i).bind (expWithin a)).bind (expWithin b)
  | _, .conv _ _ a, i + 1 | _, .popcount a, i + 1 => expWithin a i

def vexpWithin : {n : Nat} → {w : IntWidth} → VExp n w → (left : Nat) → Option Nat
  | _, _, _, 0 => none
  | _, _, .splat e, i + 1 => expWithin e i
  | _, _, .var _, i + 1 => some i
  | _, _, .bin _ a b, i + 1 | _, _, .shuffle _ a b, i + 1 | _, _, .compress a b, i + 1 => (vexpWithin a i).bind (vexpWithin b)
  | _, _, .sel _ a b c d, i + 1 => (((vexpWithin a i).bind (vexpWithin b)).bind (vexpWithin c)).bind (vexpWithin d)

def stmtWithin : Stmt → (left : Nat) → Option Nat
  | _, 0 => none
  | .skip, i + 1 => some i
  | .seq a b, i + 1 => (stmtWithin a i).bind (stmtWithin b)
  | .set _ _ e, i + 1 | .load _ _ _ e, i + 1 | .vload _ _ _ _ e, i + 1 => expWithin e i
  | .store _ _ a b, i + 1 => (expWithin a i).bind (expWithin b)
  | .ite c a b, i + 1 => ((expWithin c i).bind (stmtWithin a)).bind (stmtWithin b)
  | .for_ _ a b c d, i + 1 => (((expWithin a i).bind (expWithin b)).bind (expWithin c)).bind (stmtWithin d)
  | .alloc _ a b, i + 1 => (expWithin a i).bind (stmtWithin b)
  | .while_ a b c, i + 1 => ((expWithin a i).bind (expWithin b)).bind (stmtWithin c)
  | .vset _ _ _ e, i + 1 | .lane _ _ _ e _, i + 1 | .count _ _ e, i + 1 => vexpWithin e i
  | .vstore _ _ _ a b, i + 1 => (expWithin a i).bind (vexpWithin b)

/-- Whether the kernels of a plan are small enough. One has the term for one element and for two, and a new slot has it twice. -/
def Plan.fits (p : Plan) : Bool := ((stmtWithin p.base.body (4 * grown)).bind fun _ => match p.sve with
  | some k => stmtWithin k.body (4 * grown)
  | none => some 0).isSome

end Entry
