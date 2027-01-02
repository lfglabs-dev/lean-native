import LeanNative.GPU.Meta.BytecodeTrapYield

open LeanNative.GPU.Meta.BytecodeTrapYield

#check trap_classification_partition_and_terminal_guard
#check trap_yield_resume_determinism
#check execTrapOp_metaTrap_yield_resume_next_pc
#check readRpcWord_bounds_and_fail_closed
#check stepTrapProgram_nonrunning_idempotent

#print axioms trap_classification_partition_and_terminal_guard
#print axioms trap_yield_resume_determinism
#print axioms execTrapOp_metaTrap_yield_resume_next_pc
#print axioms readRpcWord_bounds_and_fail_closed
#print axioms stepTrapProgram_nonrunning_idempotent

def smokeTestBytecodeTrapYield : Bool :=
  let prog : List TrapOp := [
    .trapHostRpc 0 .uint64DecideEq [1, 2],
    .readRpcWord 3 4,
    .ret 3
  ]
  let vm0 : TrapVmState := { vmId := 1, regs := [.unit, .word 7, .word 7, .unit, .word 0], status := .running }
  let stepped := stepTrapProgram prog 8 vm0
  let hostOk :=
    match stepped with
    | .ok vmY =>
      vmY.status == .hostRpc &&
      vmY.trap.rpcWords == [7, 7] &&
      match stepTrapProgram prog 8 (resumeHostRpc vmY [42]) with
      | .ok vmDone => vmDone.status == .haltOk && vmDone.retVal == .word 42
      | .error _ => false
    | .error _ => false
  let forbidErr := !(execTrapOp (.trapHostRpc 0 (.forbiddenHostIO "IO.println") []) vm0).isOk
  hostOk && forbidErr

#guard smokeTestBytecodeTrapYield = true
