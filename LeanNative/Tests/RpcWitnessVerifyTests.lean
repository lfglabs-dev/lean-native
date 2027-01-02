import LeanNative.Certs.RpcWitnessVerify

/-!
# Compile-Time Spec Lock for `LeanNative.Certs.RpcWitnessVerify`

Pins exported verifier types and verifies that all kernel theorems depend only on
standard axioms.
-/

namespace LeanNative.Tests.RpcWitnessVerifyTests

open LeanNative.Certs.RpcWitnessVerify

#check (checkCnfSat : Array UInt64 → Array UInt64 → Bool)
#check (checkUint64DecideEq : Array UInt64 → Array UInt64 → Bool)
#check (checkNatArithCert : Array UInt64 → Array UInt64 → Bool)
#check (verifyRpcCert : RpcCertKind → Array UInt64 → Array UInt64 → Bool)
#check (verifyRpcCertBatch : Array RpcCertTicket → Bool)

#check @verifyRpcCert_cnf_sat_accepted
#check @verifyRpcCert_cnf_mutants_rejected
#check @verifyRpcCert_uint64_and_nat_arith_tamper_rejected

#print axioms verifyRpcCert_cnf_sat_accepted
#print axioms verifyRpcCert_cnf_mutants_rejected
#print axioms verifyRpcCert_uint64_and_nat_arith_tamper_rejected

end LeanNative.Tests.RpcWitnessVerifyTests
