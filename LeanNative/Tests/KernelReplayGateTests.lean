import LeanNative.Certs.KernelReplayGate

namespace LeanNative.Tests.KernelReplayGateTests

open LeanNative.Certs.KernelReplayGate

#check @defaultAllowedAxioms
#check @forbiddenPlaceholderConst
#check @isAllowedAxiomName
#check @checkCleanLevel
#check @checkCleanExprAt
#check @checkCleanClosedExpr
#check @auditAxiomCone
#check @replayKernelTheorem
#check @checkCleanClosedExpr_valid_term
#check @checkCleanClosedExpr_rejects_unsound_mutants
#check @isAllowedAxiomName_allows_standard_rejects_sorry_and_custom

#print axioms checkCleanClosedExpr_valid_term
#print axioms checkCleanClosedExpr_rejects_unsound_mutants
#print axioms isAllowedAxiomName_allows_standard_rejects_sorry_and_custom

end LeanNative.Tests.KernelReplayGateTests
