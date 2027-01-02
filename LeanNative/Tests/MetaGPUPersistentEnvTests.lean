import LeanNative.GPU.Meta.PersistentEnv
namespace LeanNative.Tests.MetaGPUPersistentEnvTests
open LeanNative.GPU.Meta.PersistentEnv
#check empty_envDagWF
#check internLevelState_preserves_topo
#check internExprState_preserves_topo
#check pushConstInfo_lookup_deterministic
#check exportEnvCone_missing_fails_closed
#print axioms empty_envDagWF
#print axioms internLevelState_preserves_topo
#print axioms internExprState_preserves_topo
#print axioms pushConstInfo_lookup_deterministic
#print axioms exportEnvCone_missing_fails_closed
private def sampleRoundtrip : Bool :=
  match internLevelToEnv {} (.max (.succ .zero) (.param `u)) with
  | .ok (p1, lr) => match internExprToEnv p1 (.app (.sort (.succ .zero)) (.sort (.succ .zero))) with
    | .ok (p2, er) => let c : PackedConstInfo := { nameId := 0, kind := .defnInfo, typeRef := er, valueRef := er }
      match pushConstInfo p2 c with
      | .ok p3 => lr.idx == 3 && p1.levels.size == 4 && p2.exprs.size == 2 && checkEnvDagWF p3 && p3.findConstByNameId? 0 == some c && (pushConstInfo p3 c).isOk == false
      | .error _ => false
    | .error _ => false
  | .error _ => false
#guard sampleRoundtrip = true
end LeanNative.Tests.MetaGPUPersistentEnvTests
