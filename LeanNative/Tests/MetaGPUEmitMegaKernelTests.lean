import LeanNative.GPU.Meta.EmitMegaKernel

open LeanNative.GPU.Meta.EmitMegaKernel

#check @validateLaunchBounds_iff
#check @emitCudaMegaKernelSource_invalid_fails_closed
#check @emitCudaMegaKernelSource_vendor_neutral_all
#check @emitCudaMegaKernelSource_markers_all
#check @vendorLock_forbidden_shim_mutants_rejected
#print axioms validateLaunchBounds_iff
#print axioms emitCudaMegaKernelSource_invalid_fails_closed
#print axioms emitCudaMegaKernelSource_vendor_neutral_all
#print axioms emitCudaMegaKernelSource_markers_all
#print axioms vendorLock_forbidden_shim_mutants_rejected

def smokeTestEmitMegaKernel : Bool :=
  let badAlign : MegaKernelConfig := { threadsPerBlock := 48 }
  let badOcc : MegaKernelConfig := { threadsPerBlock := 1024, minBlocksPerSm := 3 }
  let goodCfg : MegaKernelConfig := { smMajor := 9, smMinor := 0, threadsPerBlock := 256, minBlocksPerSm := 2 }
  match emitCudaMegaKernelSource badAlign, emitCudaMegaKernelSource badOcc, emitCudaMegaKernelSource goodCfg with
  | .error _, .error _, .ok src =>
    checkVendorNeutralSource src && hasRequiredDispatchMarkers src &&
    containsToken src "sm_90" && containsToken src "__launch_bounds__(256, 2)" &&
    !checkVendorNeutralSource (src ++ "\ndlopen(\"libcuda.so\")")
  | _, _, _ => false

#guard smokeTestEmitMegaKernel = true
