/-!
# Flat `LNIR0` Register-File Bytecode VM (`LeanNative.GPU.Meta.BytecodeVM`)

Self-contained, fuel-bounded register-file bytecode VM implementing scalar
primitives, bump-allocated heap objects, parallel join-point moves, call/return
stack frames, and fuel-progress / frame-roundtrip theorems.
-/

namespace LeanNative.GPU.Meta.BytecodeVM

inductive PrimOp where
  | copy | add | sub | mul | udiv | urem | eq | ult
  deriving Repr, DecidableEq, Inhabited, BEq

inductive VmVal where
  | word (bits : UInt64)
  | imm (tag : UInt32)
  | heapRef (slot : UInt32)
  | unit
  deriving Repr, DecidableEq, Inhabited, BEq

inductive VmStatus where
  | running | haltOk | haltErr (msg : String)
  deriving Repr, DecidableEq, Inhabited, BEq

structure CallFrame where
  fnIdx : UInt32
  returnPc : UInt32
  retReg : UInt16
  regBase : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

structure BytecodeFn where
  name : String
  arity : UInt16
  numRegs : UInt16
  entryPc : UInt32
  codeLen : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq

inductive FlatOp where
  | letLit (dst : UInt16) (val : VmVal)
  | primOp (dst : UInt16) (op : PrimOp) (a0 a1 : UInt16)
  | allocObj (dst : UInt16) (tag : UInt16) (fieldRegs : List UInt16)
  | callFn (dst : UInt16) (calleeIdx : UInt32) (argRegs : List UInt16)
  | moveParallel (moves : List (UInt16 × UInt16)) (targetPc : UInt32)
  | branchEq (rA rB : UInt16) (truePc falsePc : UInt32)
  | ret (src : UInt16)
  | unreachable
  deriving Repr, DecidableEq, Inhabited, BEq

structure BytecodeModule where
  fns : List BytecodeFn := []
  code : List FlatOp := []
  deriving Repr, DecidableEq, Inhabited, BEq

structure VmState where
  vmId : UInt32 := 0
  fnIdx : UInt32 := 0
  pc : UInt32 := 0
  regBase : UInt32 := 0
  regs : List VmVal := []
  frames : List CallFrame := []
  objHeap : List (UInt16 × List VmVal) := []
  status : VmStatus := .running
  retVal : VmVal := .unit
  deriving Repr, DecidableEq, Inhabited, BEq

def readAt (regs : List VmVal) (idx : Nat) : VmVal := regs.getD idx .unit

def writeAt (regs : List VmVal) (idx : Nat) (v : VmVal) : List VmVal :=
  match regs, idx with
  | [], 0 => [v]
  | [], n + 1 => .unit :: writeAt [] n v
  | _ :: xs, 0 => v :: xs
  | x :: xs, n + 1 => x :: writeAt xs n v

@[inline] def readReg (regs : List VmVal) (base : UInt32) (reg : UInt16) : VmVal :=
  readAt regs (base.toNat + reg.toNat)

@[inline] def writeReg (regs : List VmVal) (base : UInt32) (reg : UInt16) (v : VmVal) : List VmVal :=
  writeAt regs (base.toNat + reg.toNat) v

def readRegs (regs : List VmVal) (base : UInt32) (argRegs : List UInt16) : List VmVal :=
  argRegs.map (readReg regs base)

def clearRange (regs : List VmVal) (base count : Nat) : List VmVal :=
  match count with
  | 0 => regs
  | n + 1 => clearRange (writeAt regs (base + n) .unit) base n

def writeArgs (regs : List VmVal) (base idx : Nat) (vals : List VmVal) : List VmVal :=
  match vals with
  | [] => regs
  | v :: rest => writeArgs (writeAt regs (base + idx) v) base (idx + 1) rest

def clearAndWriteArgs (regs : List VmVal) (base frameRegs : Nat) (argVals : List VmVal) : List VmVal :=
  writeArgs (clearRange regs base frameRegs) base 0 argVals

def readMoves (regs : List VmVal) (base : UInt32) (pairs : List (UInt16 × UInt16)) : List (UInt16 × VmVal) :=
  pairs.map (fun p => (p.1, readReg regs base p.2))

def applyMoves (regs : List VmVal) (base : UInt32) (moves : List (UInt16 × VmVal)) : List VmVal :=
  match moves with
  | [] => regs
  | m :: rest => applyMoves (writeReg regs base m.1 m.2) base rest

def moveParallelRegs (regs : List VmVal) (base : UInt32) (pairs : List (UInt16 × UInt16)) : List VmVal :=
  applyMoves regs base (readMoves regs base pairs)

def allocHeap (heap : List (UInt16 × List VmVal)) (tag : UInt16) (fields : List VmVal) :
    List (UInt16 × List VmVal) × UInt32 :=
  (heap ++ [(tag, fields)], heap.length.toUInt32)

def lookupHeap (heap : List (UInt16 × List VmVal)) (slot : UInt32) : Option (UInt16 × List VmVal) :=
  heap[slot.toNat]?

def evalPrimOp (op : PrimOp) (v0 v1 : VmVal) : Except String VmVal :=
  match op with
  | .copy => .ok v0
  | .add => match v0, v1 with | .word a, .word b => .ok (.word (a + b)) | _, _ => .error "bytecode_primop_type_error"
  | .sub => match v0, v1 with | .word a, .word b => .ok (.word (a - b)) | _, _ => .error "bytecode_primop_type_error"
  | .mul => match v0, v1 with | .word a, .word b => .ok (.word (a * b)) | _, _ => .error "bytecode_primop_type_error"
  | .udiv => match v0, v1 with
    | .word a, .word b => if b == 0 then .error "bytecode_div_by_zero" else .ok (.word (a / b))
    | _, _ => .error "bytecode_primop_type_error"
  | .urem => match v0, v1 with
    | .word a, .word b => if b == 0 then .error "bytecode_div_by_zero" else .ok (.word (a % b))
    | _, _ => .error "bytecode_primop_type_error"
  | .eq => match v0, v1 with
    | .word a, .word b => .ok (.word (if a == b then 1 else 0)) | _, _ => .error "bytecode_primop_type_error"
  | .ult => match v0, v1 with
    | .word a, .word b => .ok (.word (if a < b then 1 else 0)) | _, _ => .error "bytecode_primop_type_error"

def initVM (vmId fnIdx : UInt32) (args : List VmVal) (entryPc : UInt32 := 0) : VmState :=
  { vmId := vmId, fnIdx := fnIdx, pc := entryPc, regBase := 0, regs := args, status := .running }

def stepOp (mod : BytecodeModule) (vm : VmState) : Except String VmState :=
  match vm.status with
  | .running =>
    match mod.code[vm.pc.toNat]? with
    | none => .error s!"bytecode_pc_oob: {vm.pc}"
    | some (.letLit dst val) =>
      .ok { vm with pc := vm.pc + 1, regs := writeReg vm.regs vm.regBase dst val }
    | some (.primOp dst p a0 a1) =>
      match evalPrimOp p (readReg vm.regs vm.regBase a0) (readReg vm.regs vm.regBase a1) with
      | .error e => .error e
      | .ok val => .ok { vm with pc := vm.pc + 1, regs := writeReg vm.regs vm.regBase dst val }
    | some (.allocObj dst tag fieldRegs) =>
      let (heap', slot) := allocHeap vm.objHeap tag (readRegs vm.regs vm.regBase fieldRegs)
      .ok { vm with pc := vm.pc + 1, regs := writeReg vm.regs vm.regBase dst (.heapRef slot), objHeap := heap' }
    | some (.callFn dst calleeIdx argRegs) =>
      match mod.fns[calleeIdx.toNat]?, mod.fns[vm.fnIdx.toNat]? with
      | none, _ => .error s!"bytecode_unknown_fn: {calleeIdx}"
      | _, none => .error s!"bytecode_unknown_caller_fn: {vm.fnIdx}"
      | some callee, some caller =>
        if callee.codeLen == 0 then .error s!"bytecode_empty_function: {callee.name}"
        else
          let newBase := vm.regBase.toNat + caller.numRegs.toNat
          if newBase > 0xFFFFFFFF then .error "bytecode_reg_overflow"
          else
            let frame : CallFrame := { fnIdx := vm.fnIdx, returnPc := vm.pc + 1, retReg := dst, regBase := vm.regBase }
            let regs' := clearAndWriteArgs vm.regs newBase callee.numRegs.toNat (readRegs vm.regs vm.regBase argRegs)
            .ok { vm with fnIdx := calleeIdx, pc := callee.entryPc, regBase := newBase.toUInt32, regs := regs', frames := frame :: vm.frames }
    | some (.moveParallel moves targetPc) =>
      .ok { vm with pc := targetPc, regs := moveParallelRegs vm.regs vm.regBase moves }
    | some (.branchEq rA rB truePc falsePc) =>
      .ok { vm with pc := if readReg vm.regs vm.regBase rA == readReg vm.regs vm.regBase rB then truePc else falsePc }
    | some (.ret src) =>
      let val := readReg vm.regs vm.regBase src
      match vm.frames with
      | [] => .ok { vm with status := .haltOk, retVal := val }
      | frame :: rest =>
        .ok { vm with
          fnIdx := frame.fnIdx
          pc := frame.returnPc
          regBase := frame.regBase
          regs := writeReg vm.regs frame.regBase frame.retReg val
          frames := rest }
    | some .unreachable => .ok { vm with status := .haltErr "bytecode_unreachable" }
  | .haltOk | .haltErr _ => .ok vm

def stepFuel (mod : BytecodeModule) (fuel : Nat) (vm : VmState) : Except String (VmState × Nat) :=
  match vm.status with
  | .running =>
    match fuel with
    | 0 => .error "bytecode_step_budget_exhausted"
    | fuel' + 1 =>
      match stepOp mod vm with
      | .error e => .error e
      | .ok vm' => stepFuel mod fuel' vm'
  | .haltOk | .haltErr _ => .ok (vm, fuel)

private theorem writeAt_readAt_self (regs : List VmVal) (i : Nat) (v : VmVal) :
    readAt (writeAt regs i v) i = v := by
  induction i generalizing regs with
  | zero => cases regs <;> rfl
  | succ n ih =>
    cases regs with
    | nil => simp [writeAt, readAt, List.getD]; exact ih []
    | cons x xs => simp [writeAt, readAt, List.getD]; exact ih xs

private theorem writeAt_readAt_ne (regs : List VmVal) (i j : Nat) (v : VmVal) (hne : j ≠ i) :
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

theorem writeAt_read_self_and_other (regs : List VmVal) (i j : Nat) (v : VmVal) :
    readAt (writeAt regs i v) i = v ∧ (j ≠ i → readAt (writeAt regs i v) j = readAt regs j) :=
  ⟨writeAt_readAt_self regs i v, fun hne => writeAt_readAt_ne regs i j v hne⟩

theorem moveParallelRegs_swap_exact (regs : List VmVal) (base : UInt32) (r0 r1 : UInt16)
    (hne : r0.toNat ≠ r1.toNat) :
    readReg (moveParallelRegs regs base [(r0, r1), (r1, r0)]) base r0 = readReg regs base r1 ∧
    readReg (moveParallelRegs regs base [(r0, r1), (r1, r0)]) base r1 = readReg regs base r0 := by
  have hidx : base.toNat + r0.toNat ≠ base.toNat + r1.toNat := by omega
  simp only [moveParallelRegs, readMoves, applyMoves, List.map, writeReg, readReg]
  refine ⟨?_, ?_⟩
  · rw [writeAt_readAt_ne _ (base.toNat + r1.toNat) (base.toNat + r0.toNat) _ hidx]
    exact writeAt_readAt_self regs (base.toNat + r0.toNat) _
  · exact writeAt_readAt_self _ (base.toNat + r1.toNat) _

theorem stepOp_callFn_and_ret_roundtrip
    (mod : BytecodeModule) (vm : VmState) (dst : UInt16) (calleeIdx : UInt32)
    (argRegs : List UInt16) (caller callee : BytecodeFn) (retSrc : UInt16)
    (hRun : vm.status = .running)
    (hCall : mod.code[vm.pc.toNat]? = some (.callFn dst calleeIdx argRegs))
    (hCaller : mod.fns[vm.fnIdx.toNat]? = some caller)
    (hCallee : mod.fns[calleeIdx.toNat]? = some callee)
    (hNonEmpty : callee.codeLen ≠ 0)
    (hNoOv : vm.regBase.toNat + caller.numRegs.toNat ≤ 0xFFFFFFFF)
    (hRet : mod.code[callee.entryPc.toNat]? = some (.ret retSrc)) :
    ∃ vm1 vm2,
      stepOp mod vm = .ok vm1 ∧ vm1.fnIdx = calleeIdx ∧ vm1.pc = callee.entryPc ∧
      vm1.frames = { fnIdx := vm.fnIdx, returnPc := vm.pc + 1, retReg := dst, regBase := vm.regBase } :: vm.frames ∧
      stepOp mod vm1 = .ok vm2 ∧ vm2.fnIdx = vm.fnIdx ∧ vm2.pc = vm.pc + 1 ∧
      vm2.regBase = vm.regBase ∧ vm2.frames = vm.frames ∧
      readReg vm2.regs vm.regBase dst = readReg vm1.regs vm1.regBase retSrc := by
  let vm1 : VmState := { vm with
    fnIdx := calleeIdx, pc := callee.entryPc, regBase := (vm.regBase.toNat + caller.numRegs.toNat).toUInt32
    regs := clearAndWriteArgs vm.regs (vm.regBase.toNat + caller.numRegs.toNat) callee.numRegs.toNat
      (readRegs vm.regs vm.regBase argRegs)
    frames := { fnIdx := vm.fnIdx, returnPc := vm.pc + 1, retReg := dst, regBase := vm.regBase } :: vm.frames }
  let vm2 : VmState := { vm1 with
    fnIdx := vm.fnIdx, pc := vm.pc + 1, regBase := vm.regBase
    regs := writeReg vm1.regs vm.regBase dst (readReg vm1.regs vm1.regBase retSrc), frames := vm.frames }
  refine ⟨vm1, vm2, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [vm1, stepOp, hRun, hCall, hCallee, hCaller, hNonEmpty, Nat.not_lt.mpr hNoOv]
  · simp [vm2, vm1, stepOp, hRun, hRet]
  · simp [vm2, readReg, writeReg, writeAt_readAt_self]

theorem stepFuel_terminal_and_strict_progress (mod : BytecodeModule) (fuel : Nat) (vm : VmState) :
    (vm.status ≠ .running → stepFuel mod fuel vm = .ok (vm, fuel)) ∧
    (vm.status = .running → stepFuel mod 0 vm = .error "bytecode_step_budget_exhausted") ∧
    (∀ vm' rem, stepFuel mod fuel vm = .ok (vm', rem) → rem ≤ fuel ∧ (vm.status = .running → rem < fuel)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases hs : vm.status with
    | running => exact False.elim (hne hs)
    | haltOk => unfold stepFuel; rw [hs]
    | haltErr _ => unfold stepFuel; rw [hs]
  · intro hrun; simp [stepFuel, hrun]
  · induction fuel generalizing vm with
    | zero =>
      intro vm' rem hok
      cases hs : vm.status with
      | running => simp [stepFuel, hs] at hok
      | haltOk =>
        simp [stepFuel, hs] at hok; rcases hok with ⟨_, rfl⟩
        exact ⟨Nat.le_refl 0, fun h => by simp at h⟩
      | haltErr _ =>
        simp [stepFuel, hs] at hok; rcases hok with ⟨_, rfl⟩
        exact ⟨Nat.le_refl 0, fun h => by simp at h⟩
    | succ f ih =>
      intro vm' rem hok
      cases hs : vm.status with
      | running =>
        simp only [stepFuel, hs] at hok
        cases hstep : stepOp mod vm with
        | error e => simp [hstep] at hok
        | ok vm1 =>
          simp only [hstep] at hok
          have hsub := ih vm1 vm' rem hok
          exact ⟨Nat.le_trans hsub.1 (Nat.le_succ f), fun _ => Nat.lt_succ_of_le hsub.1⟩
      | haltOk =>
        simp [stepFuel, hs] at hok; rcases hok with ⟨_, rfl⟩
        exact ⟨Nat.le_refl _, fun h => by simp at h⟩
      | haltErr _ =>
        simp [stepFuel, hs] at hok; rcases hok with ⟨_, rfl⟩
        exact ⟨Nat.le_refl _, fun h => by simp at h⟩

theorem allocHeap_preserves_prior (heap : List (UInt16 × List VmVal))
    (tag : UInt16) (fields : List VmVal) (slot : UInt32) (hlt : slot.toNat < heap.length) :
    lookupHeap (allocHeap heap tag fields).1 slot = lookupHeap heap slot := by
  simp only [allocHeap, lookupHeap]
  exact List.getElem?_append_left hlt

end LeanNative.GPU.Meta.BytecodeVM
