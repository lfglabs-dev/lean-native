import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.NatCountdownSpec

/-! Decision records of `NatCountdownSpec`: every declaration is a site. -/

namespace LeanNative.Transform.Decision.NatCountdownSpec
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.NatCountdownSpec

inductive Reason where
  | notRecursive
  | signature
  | noNatTest
  | stepNotScalar
  | runtimeRedefined
  deriving Repr, DecidableEq

instance : Explains Reason where
  code
    | .notRecursive => "not-recursive" | .signature => "signature" | .noNatTest => "no-nat-test"
    | .stepNotScalar => "step-not-scalar" | .runtimeRedefined => "runtime-function-redefined"
  refusal | .stepNotScalar | .runtimeRedefined => true | _ => false
  codes := [("not-recursive", false), ("signature", false), ("no-nat-test", false),
    ("step-not-scalar", true), ("runtime-function-redefined", true)]
  code_mem r := by cases r <;> simp

/-- `candidate` with the reason for a refusal: the first of its patterns that does not fit. -/
def explain (d : Decl) : Except Reason Code :=
  match candidate d with
  | some j => .ok j
  | none => .error (match d.params, d.retTy with
      | [⟨0, _, .obj, false⟩, ⟨1, _, .scalar .i64, false⟩], .scalar .i64 =>
        if !d.recursive then .notRecursive else if (extract d.body).isNone then .noNatTest else .stepNotScalar
      | _, _ => .signature)

theorem explain_eq (d : Decl) : (explain d).toOption = candidate d := by
  unfold explain; split <;> simp_all [Except.toOption]

def judge (isClear : Bool) (d : Decl) : Decision Reason :=
  match explain d with
  | .ok _ => ⟨.declaration, 0, if isClear then none else some .runtimeRedefined⟩
  | .error why => ⟨.declaration, 0, some why⟩

def trace (m : Module) : Module × List Record :=
  let isClear := decide (clear m)
  (runModule m, m.decls.map fun d => record d.name (judge isClear d))

/-- An applied record is exactly a declaration the module's own test lets through. -/
theorem judge_applied (m : Module) {d : Decl} (hd : d ∈ m.decls) :
    (judge (decide (clear m)) d).why? = none ↔ (enabled m = true ∧ (candidate d).isSome = true) := by
  have h := explain_eq d
  unfold judge enabled
  cases hx : explain d with
  | error why => simp_all [Except.toOption]
  | ok j =>
    have hc : (candidate d).isSome = true := by rw [← h, hx]; rfl
    by_cases hm : clear m <;> simp [hm, hc]
    exact ⟨d, hd, hc⟩

end LeanNative.Transform.Decision.NatCountdownSpec
