/-!
# Bytecode VM Host-RPC Yield/Resume & Trap Classification (`LeanNative.GPU.Meta.BytecodeTrapYield`)

Self-contained model of the GPU `LNIR0` bytecode VM yield/resume protocol:
intrinsic MetaM/Discr32/Host-RPC yield traps, trap classification taxonomy,
witness-checked `readRpcWord`, and resume determinism theorems.
-/

namespace LeanNative.GPU.Meta.BytecodeTrapYield

inductive TransparencyMode where
  | reducible
  | instances
  | default
  | all
  deriving Repr, DecidableEq, Inhabited, BEq

inductive RpcKind where
  | propSatCnf
  | uint64DecideEq
  | natArithCert
  | forbiddenHostIO (sym : String)
  deriving Repr, DecidableEq, Inhabited, BEq

inductive MetaTrapOp where
  | metaWhnf
  | metaInferType
  | metaIsDefEq
  | metaSynthInstance (strict : Bool)
  | metaSaveState
  | metaRestoreState
  deriving Repr, DecidableEq, Inhabited, BEq

inductive VmYieldStatus where
  | running
  | whnf
  | isDefEq
  | discrMatch32
  | hostRpc
  | metaTrap (op : MetaTrapOp)
  | haltOk
  | haltErr (msg : String)
  deriving Repr, DecidableEq, Inhabited, BEq

inductive TrapCategory where
  | active
  | kernelMeta
  | hostRpc
  | terminal
  deriving Repr, DecidableEq, Inhabited, BEq

inductive TrapVmVal where
  | word (bits : UInt64)
  | imm (tag : UInt32)
  | arenaExpr (raw : UInt32)
  | unit
  deriving Repr, DecidableEq, Inhabited, BEq

structure TrapPayload where
  resumePc : UInt32 := 0
  dstReg   : UInt16 := 0
  lhsRef   : UInt32 := 0xFFFFFFFF
  rhsRef   : UInt32 := 0xFFFFFFFF
  mode     : TransparencyMode := .default
  rpcKind  : RpcKind := .uint64DecideEq
  rpcWords : List UInt64 := []
  metaOp   : MetaTrapOp := .metaWhnf
  metaArgs : List UInt16 := []
  deriving Repr, DecidableEq, Inhabited, BEq

inductive TrapOp where
  | trapWhnf (dst exprReg : UInt16) (mode : TransparencyMode)
  | trapIsDefEq (dst lhsReg rhsReg : UInt16) (mode : TransparencyMode)
  | trapDiscr32 (dst exprReg : UInt16)
  | trapHostRpc (dst : UInt16) (kind : RpcKind) (argRegs : List UInt16)
  | trapMetaM (dst : UInt16) (op : MetaTrapOp) (argRegs : List UInt16)
  | readRpcWord (dst idxReg : UInt16)
  | ret (src : UInt16)
  | unreachable
  deriving Repr, DecidableEq, Inhabited, BEq

structure TrapVmState where
  vmId           : UInt32 := 0
  pc             : UInt32 := 0
  regBase        : UInt32 := 0
  regs           : List TrapVmVal := []
  status         : VmYieldStatus := .running
  trap           : TrapPayload := {}
  retVal         : TrapVmVal := .unit
  lastRpcWitness : List UInt64 := []
  deriving Repr, DecidableEq, Inhabited, BEq

def classifyYield (st : VmYieldStatus) : TrapCategory :=
  match st with
  | .running => .active
  | .whnf | .isDefEq | .discrMatch32 | .metaTrap _ => .kernelMeta
  | .hostRpc => .hostRpc
  | .haltOk | .haltErr _ => .terminal

def isResumableYield (st : VmYieldStatus) : Bool :=
  match classifyYield st with
  | .kernelMeta | .hostRpc => true
  | .active | .terminal => false

def readAt (regs : List TrapVmVal) (idx : Nat) : TrapVmVal :=
  regs.getD idx .unit

def writeAt (regs : List TrapVmVal) (idx : Nat) (v : TrapVmVal) : List TrapVmVal :=
  match regs, idx with
  | [], 0 => [v]
  | [], n + 1 => .unit :: writeAt [] n v
  | _ :: xs, 0 => v :: xs
  | x :: xs, n + 1 => x :: writeAt xs n v

@[inline] def readReg (regs : List TrapVmVal) (base : UInt32) (reg : UInt16) : TrapVmVal :=
  readAt regs (base.toNat + reg.toNat)

@[inline] def writeReg (regs : List TrapVmVal) (base : UInt32) (reg : UInt16) (v : TrapVmVal) :
    List TrapVmVal :=
  writeAt regs (base.toNat + reg.toNat) v

def encodeRpcWord (v : TrapVmVal) : UInt64 :=
  match v with
  | .word bits => bits
  | .imm tag => tag.toUInt64
  | .arenaExpr raw => raw.toUInt64
  | .unit => 0

def readRpcWords (regs : List TrapVmVal) (base : UInt32) (argRegs : List UInt16) : List UInt64 :=
  argRegs.map (fun r => encodeRpcWord (readReg regs base r))

def asArenaRef? (v : TrapVmVal) : Except String UInt32 :=
  match v with
  | .arenaExpr raw => .ok raw
  | _ => .error "bytecode_expected_arena_expr"

def extractRpcIndex? (v : TrapVmVal) : Except String Nat :=
  match v with
  | .word w => .ok w.toNat
  | .imm tag => .ok tag.toNat
  | _ => .error "bytecode_readRpcWord_invalid_index"

def execTrapOp (op : TrapOp) (vm : TrapVmState) : Except String TrapVmState :=
  match vm.status with
  | .running =>
    match op with
    | .trapWhnf dst exprReg mode =>
      match asArenaRef? (readReg vm.regs vm.regBase exprReg) with
      | .error e => .error e
      | .ok lhsRef =>
        let trap' : TrapPayload := { resumePc := vm.pc + 1, dstReg := dst, lhsRef := lhsRef, mode := mode }
        .ok { vm with status := .whnf, trap := trap' }
    | .trapIsDefEq dst lhsReg rhsReg mode =>
      match asArenaRef? (readReg vm.regs vm.regBase lhsReg), asArenaRef? (readReg vm.regs vm.regBase rhsReg) with
      | .ok lhsRef, .ok rhsRef =>
        let trap' : TrapPayload :=
          { resumePc := vm.pc + 1, dstReg := dst, lhsRef := lhsRef, rhsRef := rhsRef, mode := mode }
        .ok { vm with status := .isDefEq, trap := trap' }
      | .error e, _ => .error e
      | _, .error e => .error e
    | .trapDiscr32 dst exprReg =>
      match asArenaRef? (readReg vm.regs vm.regBase exprReg) with
      | .error e => .error e
      | .ok lhsRef =>
        let trap' : TrapPayload := { resumePc := vm.pc + 1, dstReg := dst, lhsRef := lhsRef }
        .ok { vm with status := .discrMatch32, trap := trap' }
    | .trapHostRpc dst kind argRegs =>
      match kind with
      | .forbiddenHostIO sym => .error s!"bytecode_forbidden_host_io: {sym}"
      | _ =>
        let words := readRpcWords vm.regs vm.regBase argRegs
        let trap' : TrapPayload := { resumePc := vm.pc + 1, dstReg := dst, rpcKind := kind, rpcWords := words }
        .ok { vm with status := .hostRpc, trap := trap' }
    | .trapMetaM dst mOp argRegs =>
      let trap' : TrapPayload := { resumePc := vm.pc + 1, dstReg := dst, metaOp := mOp, metaArgs := argRegs }
      .ok { vm with status := .metaTrap mOp, trap := trap' }
    | .readRpcWord dst idxReg =>
      match extractRpcIndex? (readReg vm.regs vm.regBase idxReg) with
      | .error e => .ok { vm with status := .haltErr e }
      | .ok k =>
        match vm.lastRpcWitness[k]? with
        | some w =>
          .ok { vm with pc := vm.pc + 1, regs := writeReg vm.regs vm.regBase dst (.word w) }
        | none =>
          .ok { vm with status := .haltErr s!"bytecode_rpc_word_oob: idx={k} size={vm.lastRpcWitness.length}" }
    | .ret src =>
      .ok { vm with status := .haltOk, retVal := readReg vm.regs vm.regBase src }
    | .unreachable =>
      .ok { vm with status := .haltErr "bytecode_unreachable" }
  | .whnf | .isDefEq | .discrMatch32 | .hostRpc | .metaTrap _ | .haltOk | .haltErr _ => .ok vm

def resumeVM (vm : TrapVmState) (result : TrapVmVal) : TrapVmState :=
  if isResumableYield vm.status then
    { vm with
      regs := writeReg vm.regs vm.regBase vm.trap.dstReg result
      pc := vm.trap.resumePc
      status := .running }
  else
    vm

def resumeHostRpc (vm : TrapVmState) (witness : List UInt64) : TrapVmState :=
  if vm.status == .hostRpc then
    let vmW := { vm with lastRpcWitness := witness }
    resumeVM vmW (.word (witness.headD 0))
  else
    vm

def stepTrapProgram (code : List TrapOp) (fuel : Nat) (vm : TrapVmState) : Except String TrapVmState :=
  match vm.status with
  | .running =>
    match fuel with
    | 0 => .error "bytecode_step_budget_exhausted"
    | fuel' + 1 =>
      match code[vm.pc.toNat]? with
      | none => .error s!"bytecode_pc_oob: {vm.pc}"
      | some op =>
        match execTrapOp op vm with
        | .error e => .error e
        | .ok vm' => stepTrapProgram code fuel' vm'
  | .whnf | .isDefEq | .discrMatch32 | .hostRpc | .metaTrap _ | .haltOk | .haltErr _ => .ok vm

private theorem writeAt_readAt_self (regs : List TrapVmVal) (i : Nat) (v : TrapVmVal) :
    readAt (writeAt regs i v) i = v := by
  induction i generalizing regs with
  | zero => cases regs <;> rfl
  | succ n ih =>
    cases regs with
    | nil => simp [writeAt, readAt, List.getD]; exact ih []
    | cons x xs => simp [writeAt, readAt, List.getD]; exact ih xs

private theorem writeAt_readAt_ne (regs : List TrapVmVal) (i j : Nat) (v : TrapVmVal) (hne : j ≠ i) :
    readAt (writeAt regs i v) j = readAt regs j := by
  induction i generalizing regs j with
  | zero =>
    cases j with
    | zero => exact False.elim (hne rfl)
    | succ k => cases regs <;> simp [writeAt, readAt, List.getD]
  | succ n ih =>
    cases j with
    | zero => cases regs <;> rfl
    | succ k =>
      have hk : k ≠ n := fun h => hne (congrArg Nat.succ h)
      cases regs with
      | nil => simpa [writeAt, readAt, List.getD] using ih [] k hk
      | cons x xs => simpa [writeAt, readAt, List.getD] using ih xs k hk

theorem trap_classification_partition_and_terminal_guard
    (st : VmYieldStatus) (vm : TrapVmState) (result : TrapVmVal) :
    (classifyYield st = .terminal ↔ st = .haltOk ∨ ∃ m, st = .haltErr m) ∧
    (isResumableYield st = true ↔ classifyYield st = .kernelMeta ∨ classifyYield st = .hostRpc) ∧
    (classifyYield vm.status = .terminal → resumeVM vm result = vm) := by
  refine ⟨?_, ?_, ?_⟩
  · cases st <;> simp [classifyYield]
  · cases st <;> simp [isResumableYield, classifyYield]
  · intro hterm
    have hres : isResumableYield vm.status = false := by
      cases hs : vm.status <;> simp [classifyYield, hs] at hterm <;> simp [isResumableYield, classifyYield]
    simp [resumeVM, hres]

theorem trap_yield_resume_determinism
    (vm : TrapVmState) (res : TrapVmVal) (j : Nat)
    (hYield : isResumableYield vm.status = true) :
    (resumeVM vm res).status = .running ∧
    (resumeVM vm res).pc = vm.trap.resumePc ∧
    readReg (resumeVM vm res).regs vm.regBase vm.trap.dstReg = res ∧
    (j ≠ vm.regBase.toNat + vm.trap.dstReg.toNat →
      readAt (resumeVM vm res).regs j = readAt vm.regs j) := by
  rw [resumeVM, ite_eq_left (by simp [hYield])]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [readReg, writeReg, writeAt_readAt_self]
  · intro hne; exact writeAt_readAt_ne _ _ j res hne

theorem execTrapOp_metaTrap_yield_resume_next_pc
    (vm : TrapVmState) (dst : UInt16) (mOp : MetaTrapOp) (argRegs : List UInt16) (res : TrapVmVal)
    (hRun : vm.status = .running) :
    ∃ vmY,
      execTrapOp (.trapMetaM dst mOp argRegs) vm = .ok vmY ∧
      isResumableYield vmY.status = true ∧
      (resumeVM vmY res).status = .running ∧
      (resumeVM vmY res).pc = vm.pc + 1 ∧
      readReg (resumeVM vmY res).regs vm.regBase dst = res := by
  let vmY : TrapVmState := { vm with
    status := .metaTrap mOp
    trap := { resumePc := vm.pc + 1, dstReg := dst, metaOp := mOp, metaArgs := argRegs } }
  refine ⟨vmY, ?_, rfl, rfl, rfl, ?_⟩
  · simp [vmY, execTrapOp, hRun]
  · simp [vmY, resumeVM, isResumableYield, classifyYield, readReg, writeReg, writeAt_readAt_self]

theorem readRpcWord_bounds_and_fail_closed
    (vm : TrapVmState) (dst idxReg : UInt16) (idxVal : UInt64)
    (hRun : vm.status = .running)
    (hIdx : readReg vm.regs vm.regBase idxReg = .word idxVal) :
    (∀ w, vm.lastRpcWitness[idxVal.toNat]? = some w →
      ∃ vm', execTrapOp (.readRpcWord dst idxReg) vm = .ok vm' ∧
        vm'.status = .running ∧ vm'.pc = vm.pc + 1 ∧
        readReg vm'.regs vm.regBase dst = .word w) ∧
    (vm.lastRpcWitness.length ≤ idxVal.toNat →
      ∃ vm', execTrapOp (.readRpcWord dst idxReg) vm = .ok vm' ∧
        vm'.regs = vm.regs ∧ ∃ msg, vm'.status = .haltErr msg) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    refine ⟨{ vm with pc := vm.pc + 1, regs := writeReg vm.regs vm.regBase dst (.word w) },
      ?_, hRun, rfl, ?_⟩
    · simp [execTrapOp, hRun, hIdx, extractRpcIndex?, hw]
    · simp [readReg, writeReg, writeAt_readAt_self]
  · intro hoob
    have hnone : vm.lastRpcWitness[idxVal.toNat]? = none := List.getElem?_eq_none hoob
    refine ⟨{ vm with status := .haltErr s!"bytecode_rpc_word_oob: idx={idxVal.toNat} size={vm.lastRpcWitness.length}" },
      ?_, rfl, _, rfl⟩
    simp [execTrapOp, hRun, hIdx, extractRpcIndex?, hnone]

theorem stepTrapProgram_nonrunning_idempotent
    (code : List TrapOp) (fuel : Nat) (vm : TrapVmState) (hne : vm.status ≠ .running) :
    stepTrapProgram code fuel vm = .ok vm := by
  cases hs : vm.status with
  | running => exact False.elim (hne hs)
  | whnf => unfold stepTrapProgram; rw [hs]
  | isDefEq => unfold stepTrapProgram; rw [hs]
  | discrMatch32 => unfold stepTrapProgram; rw [hs]
  | hostRpc => unfold stepTrapProgram; rw [hs]
  | metaTrap _ => unfold stepTrapProgram; rw [hs]
  | haltOk => unfold stepTrapProgram; rw [hs]
  | haltErr _ => unfold stepTrapProgram; rw [hs]

end LeanNative.GPU.Meta.BytecodeTrapYield
