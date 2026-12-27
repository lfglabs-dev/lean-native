import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.NatCountdownSpec

/-! Decision records of `NatCountdownSpec`: every declaration is a site. -/

namespace LeanNative.Transform.Decision.NatCountdownSpec
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.NatCountdownSpec

inductive Reason where
  /-- The pass's own reason for this declaration. -/
  | kept (why : Kept)
  /-- A function of the module has the name of a runtime function that the loop calls. -/
  | runtimeRedefined
  /-- Somewhere in the module a variable declared as an object is not known to hold one (`ObjTypes.typed`). -/
  | untyped

instance : Explains Reason where
  code
    | .kept .shape => "other-shape" | .kept (.step _) => stopped
    | .runtimeRedefined => "runtime-function-redefined" | .untyped => "object-types-not-certain"
  at? | .kept (.step at_) => some at_ | _ => none
  codes := ["other-shape", "runtime-function-redefined", "object-types-not-certain", stopped]
  code_mem r := by rcases r with (_ | _) | _ | _ <;> simp

def judge (isClear isTyped : Bool) (d : Decl) : Decision Reason :=
  match countdown d with
  | .ok _ => ⟨.declaration, 0, if !isClear then some .runtimeRedefined else if !isTyped then some .untyped else none⟩
  | .error why => ⟨.declaration, 0, some (.kept why)⟩

def trace (m : Module) : Module × List Record :=
  let isClear := decide (clear m)
  let isTyped := Analysis.ObjTypes.typed m
  (runModule m, m.decls.map fun d => record d.name (judge isClear isTyped d))

/-- An applied record is exactly a declaration the module's own test lets through. -/
theorem judge_applied (m : Module) {d : Decl} (hd : d ∈ m.decls) :
    (judge (decide (clear m)) (Analysis.ObjTypes.typed m) d).why? = none ↔ (enabled m = true ∧ (candidate d).isSome = true) := by
  unfold judge enabled
  cases hx : countdown d with
  | error why => simp [candidate, hx]
  | ok j =>
    have hc : (candidate d).isSome = true := by simp [candidate, hx]
    have hany : m.decls.any (fun d => (candidate d).isSome) = true := List.any_eq_true.mpr ⟨d, hd, hc⟩
    by_cases hm : clear m <;> cases ht : Analysis.ObjTypes.typed m <;> simp [hm, hc, hany]

end LeanNative.Transform.Decision.NatCountdownSpec
