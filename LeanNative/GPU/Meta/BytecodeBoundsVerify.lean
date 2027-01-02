/-! # Static Bytecode Bounds Verifier & No-OOB Soundness (`LeanNative.GPU.Meta.BytecodeBoundsVerify`)
Static verifier checking per-function register bounds, constant-pool indices, jump targets,
and slice bounds (`caseTables`, `bindRegs`, `jpMoves`), with single-step and multi-step no-OOB soundness. -/

namespace LeanNative.GPU.Meta.BytecodeBoundsVerify

structure BytecodeFn where
  name : String
  arity : UInt16
  numRegs : UInt16
  entryPc : UInt32
  codeLen : UInt32
  deriving Repr, DecidableEq, Inhabited, BEq
structure CaseBranchEntry where
  tagOrLit : UInt64
  bindsOff : UInt32 := 0
  bindsLen : UInt16 := 0
  targetPc : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited, BEq
inductive FlatOp where
  | loadConst    (dst : UInt16) (poolIdx : UInt32)
  | primOp       (dst : UInt16) (opTag : UInt8) (args : Array UInt16)
  | callFn       (dst : UInt16) (fnIdx : UInt32) (args : Array UInt16)
  | branchCases  (scrut : UInt16) (tableOff tableLen defaultPc : UInt32)
  | moveParallel (movesOff movesLen targetPc : UInt32)
  | guardBranch  (condReg : UInt16) (failPc : UInt32)
  | ret          (src : UInt16)
  | unreachable
  deriving Repr, DecidableEq, Inhabited, BEq
structure BytecodeModule where
  fns : Array BytecodeFn := #[]
  code : Array FlatOp := #[]
  constPool : Array UInt64 := #[]
  caseTables : Array CaseBranchEntry := #[]
  bindRegs : Array UInt16 := #[]
  jpMoves : Array (UInt16 × UInt16) := #[]
  deriving Repr, DecidableEq, Inhabited, BEq
def checkReg (numRegs : Nat) (r : UInt16) : Except String Unit :=
  if r.toNat < numRegs then .ok () else .error s!"oob_reg:{r}"
def checkJump (entry codeEnd codeSize tgt : Nat) : Except String Unit :=
  if entry ≤ tgt && tgt < codeEnd && tgt < codeSize then .ok () else .error s!"oob_jmp:{tgt}"
def checkSlice (off len total : Nat) : Except String Unit :=
  if off + len ≤ total then .ok () else .error s!"oob_slice:{off}+{len}/{total}"
def checkRegsLoop (numRegs : Nat) (regs : Array UInt16) (i : Nat) : Nat → Except String Unit
  | 0 => .ok ()
  | r + 1 => match regs[i]? with | none => .ok () | some rg => do checkReg numRegs rg; checkRegsLoop numRegs regs (i + 1) r
def checkBindRegsLoop (numRegs : Nat) (bindRegs : Array UInt16) (bi : Nat) : Nat → Except String Unit
  | 0 => .ok ()
  | r + 1 => match bindRegs[bi]? with | none => .error s!"oob_bind:{bi}" | some rg => do checkReg numRegs rg; checkBindRegsLoop numRegs bindRegs (bi + 1) r
def checkCaseTableLoop (bm : BytecodeModule) (numRegs entry codeEnd ti : Nat) : Nat → Except String Unit
  | 0 => .ok ()
  | r + 1 => match bm.caseTables[ti]? with
    | none => .error s!"oob_case:{ti}"
    | some e => do
      checkJump entry codeEnd bm.code.size e.targetPc.toNat
      checkSlice e.bindsOff.toNat e.bindsLen.toNat bm.bindRegs.size
      checkBindRegsLoop numRegs bm.bindRegs e.bindsOff.toNat e.bindsLen.toNat
      checkCaseTableLoop bm numRegs entry codeEnd (ti + 1) r
def checkJpMovesLoop (numRegs : Nat) (jpMoves : Array (UInt16 × UInt16)) (mi : Nat) : Nat → Except String Unit
  | 0 => .ok ()
  | r + 1 => match jpMoves[mi]? with
    | none => .error s!"oob_jpm:{mi}"
    | some (d, s) => if d.toNat < numRegs && s.toNat < numRegs then checkJpMovesLoop numRegs jpMoves (mi + 1) r else .error s!"oob_jpr:{mi}"
def verifyOpBounds (bm : BytecodeModule) (numRegs entry codeEnd pc : Nat) (op : FlatOp) : Except String Unit :=
  let fall := if pc + 1 < codeEnd then .ok () else .error s!"fall_oob:{pc}"
  match op with
  | .loadConst dst poolIdx => do checkReg numRegs dst; if poolIdx.toNat < bm.constPool.size then fall else .error s!"oob_const:{poolIdx}"
  | .primOp dst _ args => do checkReg numRegs dst; checkRegsLoop numRegs args 0 args.size; fall
  | .callFn dst fnIdx args => do checkReg numRegs dst; checkRegsLoop numRegs args 0 args.size; if fnIdx.toNat < bm.fns.size then fall else .error s!"oob_call:{fnIdx}"
  | .branchCases scrut tableOff tableLen defaultPc => do
    checkReg numRegs scrut; checkJump entry codeEnd bm.code.size defaultPc.toNat
    checkSlice tableOff.toNat tableLen.toNat bm.caseTables.size
    checkCaseTableLoop bm numRegs entry codeEnd tableOff.toNat tableLen.toNat
  | .moveParallel movesOff movesLen targetPc => do
    checkJump entry codeEnd bm.code.size targetPc.toNat
    checkSlice movesOff.toNat movesLen.toNat bm.jpMoves.size
    checkJpMovesLoop numRegs bm.jpMoves movesOff.toNat movesLen.toNat
  | .guardBranch condReg failPc => do checkReg numRegs condReg; checkJump entry codeEnd bm.code.size failPc.toNat; fall
  | .ret src => checkReg numRegs src
  | .unreachable => .ok ()
def verifyFnCodeLoop (bm : BytecodeModule) (numRegs entry codeEnd pc : Nat) : Nat → Except String Unit
  | 0 => .ok ()
  | r + 1 => match bm.code[pc]? with
    | none => .error s!"oob_code:{pc}"
    | some op => do verifyOpBounds bm numRegs entry codeEnd pc op; verifyFnCodeLoop bm numRegs entry codeEnd (pc + 1) r
def verifyFnsLoop (bm : BytecodeModule) (i : Nat) : Nat → Except String Unit
  | 0 => .ok ()
  | r + 1 => match bm.fns[i]? with
    | none => .error s!"oob_fn:{i}"
    | some fn =>
      if fn.arity.toNat > fn.numRegs.toNat then .error s!"arity:{fn.name}"
      else
        let entry := fn.entryPc.toNat; let codeEnd := entry + fn.codeLen.toNat
        if fn.codeLen.toNat == 0 || codeEnd > bm.code.size then .error s!"fn_code:{fn.name}"
        else do verifyFnCodeLoop bm fn.numRegs.toNat entry codeEnd entry fn.codeLen.toNat; verifyFnsLoop bm (i + 1) r
def verifyModuleBounds (bm : BytecodeModule) : Except String Unit := verifyFnsLoop bm 0 bm.fns.size
structure StepState where
  fnIdx : Nat
  pc : Nat
  regs : Array UInt64
  halted : Bool := false
  deriving Repr, DecidableEq, Inhabited, BEq
def readReg (regs : Array UInt64) (r : UInt16) : Except String UInt64 :=
  match regs[r.toNat]? with | some v => .ok v | none => .error "oob_reg_read"
def writeReg (regs : Array UInt64) (r : UInt16) (v : UInt64) : Except String (Array UInt64) :=
  if h : r.toNat < regs.size then .ok (regs.set r.toNat v h) else .error "oob_reg_write"
def readArgsLoop (regs : Array UInt64) (args : Array UInt16) (i : Nat) (acc : UInt64) : Nat → Except String UInt64
  | 0 => .ok acc
  | r + 1 => match args[i]? with | none => .ok acc | some rg => do let v ← readReg regs rg; readArgsLoop regs args (i + 1) (acc ^^^ v) r
def applyJpMovesLoop (regs : Array UInt64) (jpMoves : Array (UInt16 × UInt16)) (mi : Nat) : Nat → Except String (Array UInt64)
  | 0 => .ok regs
  | r + 1 => match jpMoves[mi]? with
    | none => .error "oob_jp_move"
    | some (d, s) => do let v ← readReg regs s; let regs' ← writeReg regs d v; applyJpMovesLoop regs' jpMoves (mi + 1) r
def pickCaseTarget (bm : BytecodeModule) (tableOff tableLen defaultPc : UInt32) (sv : UInt64) : UInt32 :=
  match tableLen.toNat with
  | 0 => defaultPc
  | _ + 1 => match bm.caseTables[tableOff.toNat]? with | some e => if e.tagOrLit == sv then e.targetPc else defaultPc | none => defaultPc
def stepChecked (bm : BytecodeModule) (st : StepState) : Except String StepState :=
  if st.halted then .ok st
  else match bm.fns[st.fnIdx]? with
  | none => .error "oob_fn"
  | some fn =>
    let entry := fn.entryPc.toNat; let codeEnd := entry + fn.codeLen.toNat
    if st.pc < entry || st.pc >= codeEnd then .error "oob_pc"
    else match bm.code[st.pc]? with
    | none => .error "oob_code"
    | some (.loadConst dst poolIdx) => do
      let v ← match bm.constPool[poolIdx.toNat]? with | some x => .ok x | none => .error "oob_const"
      let regs' ← writeReg st.regs dst v; .ok { st with pc := st.pc + 1, regs := regs' }
    | .some (.primOp dst tag args) => do
      let acc ← readArgsLoop st.regs args 0 tag.toUInt64 args.size
      let regs' ← writeReg st.regs dst acc; .ok { st with pc := st.pc + 1, regs := regs' }
    | .some (.callFn dst fnIdx args) => do
      let _ ← match bm.fns[fnIdx.toNat]? with | some f => .ok f | none => .error "oob_call"
      let acc ← readArgsLoop st.regs args 0 fnIdx.toUInt64 args.size
      let regs' ← writeReg st.regs dst acc; .ok { st with pc := st.pc + 1, regs := regs' }
    | .some (.branchCases scrut tableOff tableLen defaultPc) => do
      let sv ← readReg st.regs scrut; let tgt := pickCaseTarget bm tableOff tableLen defaultPc sv
      let _ ← match bm.code[tgt.toNat]? with | some op => .ok op | none => .error "oob_branch"
      .ok { st with pc := tgt.toNat }
    | .some (.moveParallel movesOff movesLen targetPc) => do
      let regs' ← applyJpMovesLoop st.regs bm.jpMoves movesOff.toNat movesLen.toNat
      let _ ← match bm.code[targetPc.toNat]? with | some op => .ok op | none => .error "oob_jmp"
      .ok { st with pc := targetPc.toNat, regs := regs' }
    | .some (.guardBranch condReg failPc) => do
      let cv ← readReg st.regs condReg; let nextPc := if cv != 0 then st.pc + 1 else failPc.toNat
      let _ ← match bm.code[nextPc]? with | some op => .ok op | none => .error "oob_guard"
      .ok { st with pc := nextPc }
    | .some (.ret src) => do let _ ← readReg st.regs src; .ok { st with halted := true }
    | .some .unreachable => .ok { st with halted := true }
def runChecked (bm : BytecodeModule) (fuel : Nat) (st : StepState) : Except String StepState :=
  match fuel with | 0 => .ok st | f + 1 => do let st' ← stepChecked bm st; runChecked bm f st'

private theorem bind_ok {α β} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error e => cases h | ok a => exact ⟨a, rfl, h⟩
private theorem checkReg_ok {n : Nat} {r : UInt16} (h : checkReg n r = .ok ()) : r.toNat < n := by
  simp only [checkReg] at h; split at h <;> first | assumption | contradiction
private theorem checkJump_ok {e ce cs t : Nat} (h : checkJump e ce cs t = .ok ()) : e ≤ t ∧ t < ce ∧ t < cs := by
  simp only [checkJump] at h; split at h; · simp_all
  · contradiction
private theorem readArgsLoop_ok (regs : Array UInt64) (args : Array UInt16) (rem i : Nat) (acc : UInt64)
    (h : checkRegsLoop regs.size args i rem = .ok ()) : ∃ v, readArgsLoop regs args i acc rem = .ok v := by
  induction rem generalizing i acc with
  | zero => exact ⟨acc, rfl⟩
  | succ r ih =>
    simp only [checkRegsLoop] at h; cases hget : args[i]? with
    | none => exact ⟨acc, by simp [readArgsLoop, hget]⟩
    | some rg =>
      simp only [hget] at h; obtain ⟨_, hr, hrest⟩ := bind_ok h
      have hrg : rg.toNat < regs.size := checkReg_ok hr
      have hread : readReg regs rg = .ok regs[rg.toNat] := by simp [readReg, hrg]
      obtain ⟨v, hv⟩ := ih (i + 1) (acc ^^^ regs[rg.toNat]) hrest
      exact ⟨v, by simp [readArgsLoop, hget, hread, bind, Except.bind, hv]⟩
private theorem applyJpMovesLoop_ok (regs : Array UInt64) (jpMoves : Array (UInt16 × UInt16)) (rem mi : Nat)
    (h : checkJpMovesLoop regs.size jpMoves mi rem = .ok ()) :
    ∃ regs', applyJpMovesLoop regs jpMoves mi rem = .ok regs' ∧ regs'.size = regs.size := by
  induction rem generalizing regs mi with
  | zero => exact ⟨regs, rfl, rfl⟩
  | succ r ih =>
    simp only [checkJpMovesLoop] at h; cases hget : jpMoves[mi]? with
    | none => simp [hget] at h
    | some ds =>
      rcases ds with ⟨d, s⟩; simp only [hget] at h
      by_cases hds : d.toNat < regs.size ∧ s.toNat < regs.size
      · simp only [hds.1, hds.2, decide_true, Bool.and_self, ↓reduceIte] at h
        have hrs : readReg regs s = .ok regs[s.toNat] := by simp [readReg, hds.2]
        let regs1 := regs.set d.toNat regs[s.toNat] hds.1
        have hw : writeReg regs d regs[s.toNat] = .ok regs1 := by simp [writeReg, hds.1, regs1]
        have hsz1 : regs1.size = regs.size := Array.size_set ..
        obtain ⟨regs2, hrec, hsz2⟩ := ih regs1 (mi + 1) (hsz1 ▸ h)
        exact ⟨regs2, by simp [applyJpMovesLoop, hget, hrs, hw, bind, Except.bind, hrec], hsz2.trans hsz1⟩
      · have hf : (decide (d.toNat < regs.size) && decide (s.toNat < regs.size)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [hf] at h
private theorem pickCaseTarget_ok (bm : BytecodeModule) (numRegs entry codeEnd : Nat) (tableOff tableLen defaultPc : UInt32) (sv : UInt64)
    (hDef : entry ≤ defaultPc.toNat ∧ defaultPc.toNat < codeEnd ∧ defaultPc.toNat < bm.code.size)
    (hLoop : checkCaseTableLoop bm numRegs entry codeEnd tableOff.toNat tableLen.toNat = .ok ()) :
    let t := pickCaseTarget bm tableOff tableLen defaultPc sv
    entry ≤ t.toNat ∧ t.toNat < codeEnd ∧ t.toNat < bm.code.size := by
  simp only [pickCaseTarget]; cases htl : tableLen.toNat with
  | zero => exact hDef
  | succ r =>
    simp only [checkCaseTableLoop, htl] at hLoop
    cases hget : bm.caseTables[tableOff.toNat]? with
    | none => simp [hget] at hLoop
    | some e =>
      simp only [hget] at hLoop; obtain ⟨_, hje, _⟩ := bind_ok hLoop
      simp only; split <;> first | exact checkJump_ok hje | exact hDef
private theorem verifyFnCodeLoop_at (bm : BytecodeModule) (numRegs entry codeEnd k rem pc : Nat)
    (hLoop : verifyFnCodeLoop bm numRegs entry codeEnd k rem = .ok ()) (hle : k ≤ pc) (hlt : pc < k + rem) :
    ∃ op, bm.code[pc]? = some op ∧ verifyOpBounds bm numRegs entry codeEnd pc op = .ok () := by
  induction rem generalizing k with
  | zero => omega
  | succ r ih =>
    simp only [verifyFnCodeLoop] at hLoop
    cases hCode : bm.code[k]? with
    | none => simp [hCode] at hLoop
    | some opk =>
      simp only [hCode] at hLoop; obtain ⟨_, hOp, hRest⟩ := bind_ok hLoop
      rcases Nat.eq_or_lt_of_le hle with rfl | hgt
      · exact ⟨opk, hCode, hOp⟩
      · exact ih (k + 1) hRest hgt (by omega)
private theorem verifyFnsLoop_at (bm : BytecodeModule) (i rem idx : Nat)
    (hLoop : verifyFnsLoop bm i rem = .ok ()) (hle : i ≤ idx) (hlt : idx < i + rem) :
    ∃ fn, bm.fns[idx]? = some fn ∧ fn.arity.toNat ≤ fn.numRegs.toNat ∧ 0 < fn.codeLen.toNat ∧
      fn.entryPc.toNat + fn.codeLen.toNat ≤ bm.code.size ∧
      verifyFnCodeLoop bm fn.numRegs.toNat fn.entryPc.toNat (fn.entryPc.toNat + fn.codeLen.toNat) fn.entryPc.toNat fn.codeLen.toNat = .ok () := by
  induction rem generalizing i with
  | zero => omega
  | succ r ih =>
    simp only [verifyFnsLoop] at hLoop
    cases hFn : bm.fns[i]? with
    | none => simp [hFn] at hLoop
    | some fni =>
      simp only [hFn] at hLoop
      by_cases har : fni.arity.toNat > fni.numRegs.toNat
      · simp [har] at hLoop
      · simp only [har, ↓reduceIte] at hLoop
        by_cases hlen : fni.codeLen.toNat == 0 || fni.entryPc.toNat + fni.codeLen.toNat > bm.code.size
        · simp [hlen] at hLoop
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hLoop; obtain ⟨_, hCode, hRest⟩ := bind_ok hLoop
          rcases Nat.eq_or_lt_of_le hle with rfl | hgt
          · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hlen
            exact ⟨fni, hFn, Nat.le_of_not_lt har, by omega, by omega, hCode⟩
          · exact ih (i + 1) hRest hgt (by omega)

theorem verifyOpBounds_sound_step (bm : BytecodeModule) (fn : BytecodeFn) (st : StepState) (op : FlatOp)
    (hFn : bm.fns[st.fnIdx]? = some fn) (hRegs : st.regs.size = fn.numRegs.toNat)
    (hGe : fn.entryPc.toNat ≤ st.pc) (hLt : st.pc < fn.entryPc.toNat + fn.codeLen.toNat)
    (hEnd : fn.entryPc.toNat + fn.codeLen.toNat ≤ bm.code.size) (hCode : bm.code[st.pc]? = some op)
    (hOp : verifyOpBounds bm fn.numRegs.toNat fn.entryPc.toNat (fn.entryPc.toNat + fn.codeLen.toNat) st.pc op = .ok ()) :
    ∃ st', stepChecked bm st = .ok st' ∧ st'.regs.size = st.regs.size ∧ st'.fnIdx = st.fnIdx ∧
      (st'.halted = false → fn.entryPc.toNat ≤ st'.pc ∧ st'.pc < fn.entryPc.toNat + fn.codeLen.toNat) := by
  by_cases hh : st.halted; · refine ⟨st, ?_, rfl, rfl, fun h => by simp [hh] at h⟩; simp [stepChecked, hh]
  · have hNR : ¬(st.pc < fn.entryPc.toNat ∨ st.pc ≥ fn.entryPc.toNat + fn.codeLen.toNat) := by omega
    cases op with
    | loadConst dst poolIdx =>
      simp only [verifyOpBounds] at hOp; obtain ⟨_, hr, h1⟩ := bind_ok hOp
      by_cases hp : poolIdx.toNat < bm.constPool.size <;> simp [hp] at h1
      by_cases hf : st.pc + 1 < fn.entryPc.toNat + fn.codeLen.toNat <;> simp [hf] at h1
      have hcp : bm.constPool[poolIdx.toNat]? = some bm.constPool[poolIdx.toNat] := getElem?_pos ..
      have hdst : dst.toNat < st.regs.size := hRegs ▸ checkReg_ok hr
      have hw : writeReg st.regs dst bm.constPool[poolIdx.toNat] = .ok (st.regs.set dst.toNat bm.constPool[poolIdx.toNat] hdst) := by simp [writeReg, hdst]
      refine ⟨{ st with pc := st.pc + 1, regs := st.regs.set dst.toNat bm.constPool[poolIdx.toNat] hdst }, ?_, by simp, rfl, fun _ => ⟨by dsimp; omega, by dsimp; exact hf⟩⟩
      simp [stepChecked, hh, hFn, hNR, hCode, hcp, hw, bind, Except.bind]
    | primOp dst tag args =>
      simp only [verifyOpBounds] at hOp; obtain ⟨_, hr, h1⟩ := bind_ok hOp; obtain ⟨_, ha, h2⟩ := bind_ok h1
      by_cases hf : st.pc + 1 < fn.entryPc.toNat + fn.codeLen.toNat <;> simp [hf] at h2
      obtain ⟨acc, hRead⟩ := readArgsLoop_ok st.regs args args.size 0 tag.toUInt64 (hRegs ▸ ha)
      have hdst : dst.toNat < st.regs.size := hRegs ▸ checkReg_ok hr
      have hw : writeReg st.regs dst acc = .ok (st.regs.set dst.toNat acc hdst) := by simp [writeReg, hdst]
      refine ⟨{ st with pc := st.pc + 1, regs := st.regs.set dst.toNat acc hdst }, ?_, by simp, rfl, fun _ => ⟨by dsimp; omega, by dsimp; exact hf⟩⟩
      simp [stepChecked, hh, hFn, hNR, hCode, hRead, hw, bind, Except.bind]
    | callFn dst fnIdx args =>
      simp only [verifyOpBounds] at hOp; obtain ⟨_, hr, h1⟩ := bind_ok hOp; obtain ⟨_, ha, h2⟩ := bind_ok h1
      by_cases hfn : fnIdx.toNat < bm.fns.size <;> simp [hfn] at h2; by_cases hf : st.pc + 1 < fn.entryPc.toNat + fn.codeLen.toNat <;> simp [hf] at h2
      obtain ⟨acc, hRead⟩ := readArgsLoop_ok st.regs args args.size 0 fnIdx.toUInt64 (hRegs ▸ ha)
      have hdst : dst.toNat < st.regs.size := hRegs ▸ checkReg_ok hr
      have hw : writeReg st.regs dst acc = .ok (st.regs.set dst.toNat acc hdst) := by simp [writeReg, hdst]
      have hcf : bm.fns[fnIdx.toNat]? = some bm.fns[fnIdx.toNat] := getElem?_pos ..
      refine ⟨{ st with pc := st.pc + 1, regs := st.regs.set dst.toNat acc hdst }, ?_, by simp, rfl, fun _ => ⟨by dsimp; omega, by dsimp; exact hf⟩⟩
      simp [stepChecked, hh, hFn, hNR, hCode, hcf, hRead, hw, bind, Except.bind]
    | branchCases scrut tableOff tableLen defaultPc =>
      simp only [verifyOpBounds] at hOp; obtain ⟨_, hr, h1⟩ := bind_ok hOp; obtain ⟨_, hj, h2⟩ := bind_ok h1; obtain ⟨_, _, h3⟩ := bind_ok h2
      have hscrut : scrut.toNat < st.regs.size := hRegs ▸ checkReg_ok hr
      have hrs : readReg st.regs scrut = .ok st.regs[scrut.toNat] := by simp [readReg, hscrut]
      have htgt := pickCaseTarget_ok bm fn.numRegs.toNat fn.entryPc.toNat (fn.entryPc.toNat + fn.codeLen.toNat) tableOff tableLen defaultPc st.regs[scrut.toNat] (checkJump_ok hj) h3
      have hco : bm.code[(pickCaseTarget bm tableOff tableLen defaultPc st.regs[scrut.toNat]).toNat]? = some bm.code[(pickCaseTarget bm tableOff tableLen defaultPc st.regs[scrut.toNat]).toNat] := getElem?_pos ..
      refine ⟨{ st with pc := (pickCaseTarget bm tableOff tableLen defaultPc st.regs[scrut.toNat]).toNat }, ?_, rfl, rfl, fun _ => ⟨htgt.1, htgt.2.1⟩⟩
      simp [stepChecked, hh, hFn, hNR, hCode, hrs, hco, bind, Except.bind]
    | moveParallel movesOff movesLen targetPc =>
      simp only [verifyOpBounds] at hOp; obtain ⟨_, hj, h1⟩ := bind_ok hOp; obtain ⟨_, _, h2⟩ := bind_ok h1
      have htg := checkJump_ok hj; obtain ⟨r1, hjp, hsz⟩ := applyJpMovesLoop_ok st.regs bm.jpMoves movesLen.toNat movesOff.toNat (hRegs ▸ h2)
      have hco : bm.code[targetPc.toNat]? = some bm.code[targetPc.toNat] := getElem?_pos ..
      refine ⟨{ st with pc := targetPc.toNat, regs := r1 }, ?_, hsz, rfl, fun _ => ⟨htg.1, htg.2.1⟩⟩
      simp [stepChecked, hh, hFn, hNR, hCode, hjp, hco, bind, Except.bind]
    | guardBranch condReg failPc =>
      simp only [verifyOpBounds] at hOp; obtain ⟨_, hr, h1⟩ := bind_ok hOp; obtain ⟨_, hj, h2⟩ := bind_ok h1
      have hf1 := checkJump_ok hj; by_cases hf : st.pc + 1 < fn.entryPc.toNat + fn.codeLen.toNat <;> simp [hf] at h2
      have hcond : condReg.toNat < st.regs.size := hRegs ▸ checkReg_ok hr
      have hrs : readReg st.regs condReg = .ok st.regs[condReg.toNat] := by simp [readReg, hcond]
      by_cases hnz : st.regs[condReg.toNat] != 0
      · have hco : bm.code[st.pc + 1]? = some bm.code[st.pc + 1] := getElem?_pos bm.code (st.pc + 1) (Nat.lt_of_lt_of_le hf hEnd)
        refine ⟨{ st with pc := st.pc + 1 }, ?_, rfl, rfl, fun _ => ⟨by dsimp; omega, by dsimp; exact hf⟩⟩
        simp [stepChecked, hh, hFn, hNR, hCode, hrs, hnz, hco, bind, Except.bind]
      · have hco : bm.code[failPc.toNat]? = some bm.code[failPc.toNat] := getElem?_pos ..
        refine ⟨{ st with pc := failPc.toNat }, ?_, rfl, rfl, fun _ => ⟨hf1.1, hf1.2.1⟩⟩
        simp [stepChecked, hh, hFn, hNR, hCode, hrs, hnz, hco, bind, Except.bind]
    | ret src =>
      simp only [verifyOpBounds] at hOp; have hsrc : src.toNat < st.regs.size := hRegs ▸ checkReg_ok hOp
      have hrs : readReg st.regs src = .ok st.regs[src.toNat] := by simp [readReg, hsrc]
      refine ⟨{ st with halted := true }, ?_, rfl, rfl, fun h => by simp at h⟩; simp [stepChecked, hh, hFn, hNR, hCode, hrs, bind, Except.bind]
    | unreachable => refine ⟨{ st with halted := true }, ?_, rfl, rfl, fun h => by simp at h⟩; simp [stepChecked, hh, hFn, hNR, hCode]

theorem verifyModuleBounds_implies_run_no_oob (bm : BytecodeModule) (fn : BytecodeFn) (st : StepState)
    (fuel : Nat) (hVer : verifyModuleBounds bm = .ok ()) (hIdx : st.fnIdx < bm.fns.size)
    (hFn : bm.fns[st.fnIdx]? = some fn) (hRegs : st.regs.size = fn.numRegs.toNat)
    (hIn : st.halted = false → fn.entryPc.toNat ≤ st.pc ∧ st.pc < fn.entryPc.toNat + fn.codeLen.toNat) :
    (runChecked bm fuel st).isOk = true := by
  induction fuel generalizing st with
  | zero => simp [runChecked, Except.isOk, Except.toBool]
  | succ f ih =>
    obtain ⟨fn0, hFn0, _, _, hEnd, hLoop⟩ := verifyFnsLoop_at bm 0 bm.fns.size st.fnIdx hVer (Nat.zero_le _) (by omega)
    rw [hFn] at hFn0; cases hFn0
    by_cases hh : st.halted
    · have hStep : stepChecked bm st = .ok st := by simp [stepChecked, hh]
      simp only [runChecked, hStep, bind, Except.bind]; exact ih st hIdx hFn hRegs (fun h => by simp [hh] at h)
    · obtain ⟨hGe, hLt⟩ := hIn (Bool.eq_false_iff.mpr hh)
      obtain ⟨op, hCode, hOp⟩ := verifyFnCodeLoop_at bm fn.numRegs.toNat fn.entryPc.toNat (fn.entryPc.toNat + fn.codeLen.toNat) fn.entryPc.toNat fn.codeLen.toNat st.pc hLoop hGe hLt
      obtain ⟨st', hStep, hSz, hFId, hRange⟩ := verifyOpBounds_sound_step bm fn st op hFn hRegs hGe hLt hEnd hCode hOp
      simp only [runChecked, hStep, bind, Except.bind]; exact ih st' (hFId ▸ hIdx) (hFId ▸ hFn) (hSz.trans hRegs) hRange

def witnessValidModule : BytecodeModule :=
  { fns := #[{ name := "main", arity := 1, numRegs := 2, entryPc := 0, codeLen := 4 }]
    code := #[.loadConst 1 0, .guardBranch 0 3, .primOp 0 1 #[0, 1], .ret 0]
    constPool := #[42] }

theorem verifyModuleBounds_valid_and_rejects_oob_mutants :
    (verifyModuleBounds witnessValidModule).isOk = true ∧
    (runChecked witnessValidModule 8 { fnIdx := 0, pc := 0, regs := #[1, 0] }).isOk = true ∧
    (verifyModuleBounds { witnessValidModule with code := #[.loadConst 2 0, .ret 0] }).isOk = false ∧
    (verifyModuleBounds { witnessValidModule with code := #[.loadConst 1 9, .ret 0] }).isOk = false ∧
    (verifyModuleBounds { witnessValidModule with code := #[.guardBranch 0 4, .ret 0, .ret 0, .ret 0] }).isOk = false ∧
    (verifyModuleBounds { witnessValidModule with code := #[.callFn 0 3 #[0], .ret 0, .ret 0, .ret 0] }).isOk = false := by
  decide
end LeanNative.GPU.Meta.BytecodeBoundsVerify
