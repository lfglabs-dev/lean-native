import LeanNative.GPU.Meta.RpcQueue

open LeanNative.GPU.Meta.RpcQueue

#check @init_ringInvariant
#check @enqueue_full_fails_closed
#check @enqueue_preserves_invariant_and_no_overwrite
#check @dequeue_preserves_invariant_and_fifo
#check @flushBatchOnHost_drains_and_forbidden_io_fails_closed
#print axioms init_ringInvariant
#print axioms enqueue_full_fails_closed
#print axioms enqueue_preserves_invariant_and_no_overwrite
#print axioms dequeue_preserves_invariant_and_fifo
#print axioms flushBatchOnHost_drains_and_forbidden_io_fails_closed

private def respEq? (r? : Option RpcResponse) (exp : RpcResponse) : Bool :=
  match r? with | some r => RpcResponse.eq r exp | none => false

def smokeTestRpcQueue : Bool :=
  let satPayload : Array UInt64 := #[2, 2, 2, 0, 2, 2, 1, 2]
  let q0 := RpcRingQueue.init 3
  match q0.enqueue { vmId := 1, dstReg := 0, req := .propSatCnf, payloadWords := satPayload } with
  | .error _ => false
  | .ok q1 => match q1.enqueue { vmId := 2, dstReg := 1, req := .natArithCert, payloadWords := #[0, 7, 35, 42] } with
    | .error _ => false
    | .ok q2 => match q2.enqueue { vmId := 3, dstReg := 2, req := .forbiddenHostIO "fs.read", payloadWords := #[] } with
      | .error _ => false
      | .ok q3 =>
        let fullRejected := !(q3.enqueue { vmId := 4, dstReg := 0, req := .uint64DecideEq, payloadWords := #[1, 1] }).isOk
        let qOut := flushBatchOnHost q3
        fullRejected && qOut.count == 0 && qOut.completed.size == 3 &&
        respEq? qOut.completed[0]? { vmId := 1, dstReg := 0, seq := 0, result := .ok #[1, 3] } &&
        respEq? qOut.completed[1]? { vmId := 2, dstReg := 1, seq := 1, result := .ok #[1] } &&
        respEq? qOut.completed[2]? { vmId := 3, dstReg := 2, seq := 2, result := .error "forbidden_host_io:fs.read" }

#guard smokeTestRpcQueue = true
