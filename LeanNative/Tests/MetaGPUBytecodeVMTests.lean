import LeanNative.GPU.Meta.BytecodeVM

open LeanNative.GPU.Meta.BytecodeVM

#check writeAt_read_self_and_other
#check moveParallelRegs_swap_exact
#check stepOp_callFn_and_ret_roundtrip
#check stepFuel_terminal_and_strict_progress
#check allocHeap_preserves_prior

#print axioms writeAt_read_self_and_other
#print axioms moveParallelRegs_swap_exact
#print axioms stepOp_callFn_and_ret_roundtrip
#print axioms stepFuel_terminal_and_strict_progress
#print axioms allocHeap_preserves_prior

def smokeTestBytecodeVM : Bool :=
  let mod : BytecodeModule := {
    fns := [
      { name := "main", arity := 0, numRegs := 4, entryPc := 0, codeLen := 4 },
      { name := "swapAdd", arity := 2, numRegs := 4, entryPc := 4, codeLen := 3 }
    ]
    code := [
      .letLit 0 (.word 10),
      .letLit 1 (.word 32),
      .callFn 2 1 [0, 1],
      .ret 2,
      .moveParallel [(0, 1), (1, 0)] 5,
      .primOp 2 .add 0 1,
      .ret 2
    ]
  }
  let resOk :=
    match stepFuel mod 16 (initVM 0 0 []) with
    | .ok (vm, rem) => vm.status == .haltOk && vm.retVal == .word 42 && rem < 16
    | .error _ => false
  let divZeroMod : BytecodeModule := {
    fns := [{ name := "div0", arity := 0, numRegs := 3, entryPc := 0, codeLen := 4 }]
    code := [.letLit 0 (.word 9), .letLit 1 (.word 0), .primOp 2 .udiv 0 1, .ret 2]
  }
  let divZeroErr := !(stepFuel divZeroMod 8 (initVM 1 0 [])).isOk
  let unreachMod : BytecodeModule := {
    fns := [{ name := "bad", arity := 0, numRegs := 1, entryPc := 0, codeLen := 1 }]
    code := [.unreachable]
  }
  let unreachFail :=
    match stepFuel unreachMod 4 (initVM 2 0 []) with
    | .ok (vm, _) => match vm.status with | .haltErr _ => true | _ => false
    | .error _ => false
  resOk && divZeroErr && unreachFail

#guard smokeTestBytecodeVM = true
