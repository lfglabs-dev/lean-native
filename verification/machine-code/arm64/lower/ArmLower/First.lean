import ArmLower.Search
import Lean

/-!
# `compile` in the kernel, step by step

For a program with copies in its loop, one evaluation of `compile` needs too much memory. `compile_first` splits it into
three evaluations around the value of `search`. `found% t` writes that value down: the elaborator computes it, and the
first premise of `compile_first`, which the kernel checks, says that it is right.
-/

namespace ArmLower

open LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open Lean Elab Term Meta

deriving instance DecidableEq for Hint
deriving instance DecidableEq for Found
deriving instance ToExpr for IntWidth
deriving instance ToExpr for VR
deriving instance ToExpr for Hint
deriving instance ToExpr for Found

unsafe def evalFoundUnsafe (e : Expr) : TermElabM Found := evalExpr Found (mkConst ``Found) e
@[implemented_by evalFoundUnsafe] opaque evalFound (e : Expr) : TermElabM Found

elab "found% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``Found)
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalFound (← instantiateMVars e))

theorem compile_first {k : K} {f : Found} {b : List (BitVec 8)} (hf : search (k.unroll 3) 2 = f)
    (hb : assemble (optimize 2 (comp f.zero (k.unroll 3))) f = some b) (hc : check (k.unroll 3) f b = true) :
    compile k = some b := by
  have h : compileAt (k.unroll 3) 2 = some b := by
    simp only [compileAt, hf, hb, Option.bind_eq_bind, Option.bind_some, hc, ite_true]
  simp only [compile, versions, List.findSome?, h]

end ArmLower

#print axioms ArmLower.compile_first
