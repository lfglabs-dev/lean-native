import LeanNative.GPU.Meta.EnvRecursorExport
namespace LeanNative.Tests.MetaGPUEnvRecursorExportTests
open LeanNative.GPU.Meta.EnvRecursorExport
#check exprClosedAt_sound
#check validateIotaRuleRhs_sound
#check exportRecursor_slice_bounds_and_arity_sound
#check exportRecursor_missing_or_bad_rhs_fails_closed
#print axioms exprClosedAt_sound
#print axioms validateIotaRuleRhs_sound
#print axioms exportRecursor_slice_bounds_and_arity_sound
#print axioms exportRecursor_missing_or_bad_rhs_fails_closed
private def mkLams : Nat → Lean.Expr → Lean.Expr
  | 0, body => body | k + 1, body => .lam `x (.sort .zero) (mkLams k body) .default
private def sampleTable : RecursorExportTable :=
  let r0 : IotaRuleEntry := { recName := `Nat.rec, ctorName := `Nat.zero, cidx := 0, numParams := 0, numMotives := 1, numMinors := 2, numFields := 0, expectedArity := 3, rhs := mkLams 3 (.bvar 1) }
  let r1 : IotaRuleEntry := { recName := `Nat.rec, ctorName := `Nat.succ, cidx := 1, numParams := 0, numMotives := 1, numMinors := 2, numFields := 1, expectedArity := 4, rhs := mkLams 4 (.app (.bvar 1) (.bvar 0)) }
  let re : RecursorEntry := { name := `Nat.rec, all := #[`Nat], numLevelParams := 1, numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2, rulesOff := 0, rulesLen := 2, isK := false }
  { recursors := #[re], iotaRules := #[r0, r1], recMap := ({} : Std.HashMap Lean.Name Nat).insert `Nat.rec 0 }
#guard expectedRhsArity 0 1 2 0 == 3
#guard expectedRhsArity 1 1 2 2 == 6
#guard validateIotaRuleRhs 3 (mkLams 3 (.bvar 1)) == true
#guard validateIotaRuleRhs 4 (mkLams 4 (.app (.bvar 1) (.bvar 0))) == true
#guard validateIotaRuleRhs 3 (mkLams 2 (.bvar 0)) == false
#guard validateIotaRuleRhs 3 (mkLams 3 (.bvar 4)) == false
#guard validateIotaRuleRhs 3 (mkLams 3 (.fvar ⟨`f⟩)) == false
#guard checkTableWF sampleTable == true && (sampleTable.findIotaRule? `Nat.rec `Nat.succ).map (·.expectedArity) == some 4
end LeanNative.Tests.MetaGPUEnvRecursorExportTests
