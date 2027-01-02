/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.CUDA.SubgroupSeamEmit

namespace LeanNative.Tests.CudaSubgroupSeamTests

open LeanNative.CUDA.SubgroupSeamEmit

#check (checkVendorNeutralSource : String → Bool)
#check (emitCudaLaunchAdapter : UInt32 → UInt32 → String)
#check (emitOption2SubgroupSeamSpec : String)
#check option2Seam_clean_and_contains_six_primitives
#check cudaAdapter_clean_and_targets_requested_sm
#check vendorLock_mutants_rejected

#print axioms option2Seam_clean_and_contains_six_primitives
#print axioms cudaAdapter_clean_and_targets_requested_sm
#print axioms vendorLock_mutants_rejected

end LeanNative.Tests.CudaSubgroupSeamTests
