import LeanNative.Analysis.RangePlan
import LeanNative.Transform.Decision.Basic

/-! Decision records of `RangeSpec`: every declaration is a site. The planner gives the reasons. It picks a plan only
after the rewrite has accepted it (`choose_accepted`), so a plan is an applied rewrite. -/

namespace LeanNative.Transform.Decision.RangeSpec
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.RangeSpec
open LeanNative.Analysis (RangePlan.Kept RangePlan.choose RangePlan.plan RangePlan.effect)

inductive Reason where
  /-- The planner's own reason for this declaration. -/
  | kept (why : RangePlan.Kept)
  /-- A function of the module has the name of a runtime function that the rewrite interprets or calls. -/
  | runtimeRedefined
  /-- Somewhere in the module a variable declared as an object is not known to hold one (`ObjTypes.typed`). -/
  | untyped

instance : Explains Reason where
  code
    | .kept .done => "tag-already-read" | .kept .noOps => "no-nat-operation" | .kept .size => "too-large"
    | .kept .noLoop => "no-self-tail-call" | .kept .countdown => "only-counts-down"
    | .kept .round => "round-allocates-or-applies" | .kept .noGain => "no-plan-pays"
    | .runtimeRedefined => "runtime-function-redefined" | .untyped => "object-types-not-certain"
  codes := ["tag-already-read", "no-nat-operation", "too-large", "no-self-tail-call", "only-counts-down",
    "round-allocates-or-applies", "no-plan-pays", "runtime-function-redefined",
    "object-types-not-certain"]
  code_mem r := by rcases r with (_ | _ | _ | _ | _ | _ | _) | _ | _ <;> simp

/-- The rewrite accepts every plan that the planner picks. -/
theorem choose_accepted {d : Decl} {p : Plan} (h : RangePlan.choose d = .ok p) : ∃ c, trDecl p d = .ok c := by
  unfold RangePlan.choose at h
  dsimp only at h
  iterate 3 (split at h; · cases h)
  split at h
  · cases h
  · split at h <;> cases h
    rename_i hf
    have gain := List.find?_some hf
    cases hc : trDecl p d with
    | ok c => exact ⟨c, rfl⟩
    | error => simp [RangePlan.effect, hc] at gain

/-- Why the pass leaves the whole module alone. -/
def refused (m : Module) : Option Reason :=
  if !clear m then some .runtimeRedefined else if !Analysis.ObjTypes.typed m then some .untyped else none

def traceDecl (refused : Option Reason) (d : Decl) : Decl × Log Reason :=
  match refused with
  | none =>
    let v := RangePlan.choose d
    (match v with | .ok p => runDecl (fun _ => some p) d | .error _ => d, [judged .declaration 0 (v.mapError .kept)])
  | some why => (d, [⟨.declaration, 0, some why⟩])

theorem traceDecl_fst (d : Decl) : (traceDecl none d).1 = runDecl RangePlan.plan d := by
  simp only [traceDecl, runDecl, RangePlan.plan]
  cases RangePlan.choose d <;> rfl

theorem trace_fst (m : Module) : (overDecls (traceDecl (refused m)) m).1 = runModule RangePlan.plan m := by
  unfold runModule refused
  cases clear m <;> cases Analysis.ObjTypes.typed m
  case true.true => exact overDecls_fst traceDecl_fst m
  all_goals simp [overDecls, traceDecl, Function.comp_def]

end LeanNative.Transform.Decision.RangeSpec
