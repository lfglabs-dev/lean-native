import LeanNative.Proofs.Lowering.LowerDiv
import LeanNative.Proofs.Ingest.SignedAgree

/-!
# Signed division in a wider type

`emitWideDivRem` divides 8, 16 and 32 bit signed words in a wider type, as C and `lean.h` do. `minimum / -1`
does not overflow there, so the zero test is the only guard. `wide_exec` runs the seven instructions in the
LLVM model: they are defined for every pair of inputs and give Lean's `BitVec.sdiv` / `BitVec.srem`.
`sdiv_wide_step` and `srem_wide_step` state that as the `OpStep` contract of the lowered `letOp`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Proofs.Ingest.PrimAgree (lo ok_sdiv ok_srem shape_sdiv shape_srem sdivW sremW wBin)

/-! ## The model's signed operations are Lean's -/

theorem bvSigned_eq (w : IntWidth) (hw : 0 < w.bits) (v : BitVec w.bits) : bvSigned w v = v.toInt := by
  have hp : (2 : Int) ^ w.bits = 2 * 2 ^ (w.bits - 1) := by
    conv => lhs; rw [show w.bits = (w.bits - 1) + 1 by omega, Int.pow_succ, Int.mul_comm]
  have hc : ((2 ^ w.bits : Nat) : Int) = (2 : Int) ^ w.bits := by simp
  simp only [bvSigned, BitVec.toInt_eq_toNat_cond, hc, Int.ofNat_eq_natCast]
  split <;> split <;> omega

theorem ofInt_model (n : Nat) (q : Int) :
    (if 0 ≤ q then BitVec.ofNat n q.toNat else BitVec.ofNat n (2 ^ n - (-q).toNat % 2 ^ n)) = BitVec.ofInt n q := by
  apply BitVec.eq_of_toInt_eq
  have hpos : (0 : Int) < ((2 ^ n : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos n
  split
  · rename_i h
    rw [BitVec.toInt_ofNat', BitVec.toInt_ofInt, Int.toNat_of_nonneg h]
  · rename_i h
    rw [BitVec.toInt_ofNat', BitVec.toInt_ofInt]
    have hlt := Nat.mod_lt (-q).toNat (Nat.two_pow_pos n)
    have hdm := Nat.div_add_mod (-q).toNat (2 ^ n)
    have e : (((2 ^ n - (-q).toNat % 2 ^ n : Nat)) : Int)
        = q + ((2 ^ n : Nat) : Int) * (1 + (((-q).toNat / 2 ^ n : Nat) : Int)) := by
      have h1 : (((-q).toNat : Nat) : Int) = -q := Int.toNat_of_nonneg (by omega)
      have h2 : ((2 ^ n : Nat) : Int) * (((-q).toNat / 2 ^ n : Nat) : Int) + (((-q).toNat % 2 ^ n : Nat) : Int) = -q := by
        rw [← h1]; exact_mod_cast hdm
      rw [Int.mul_add, Int.mul_one, Int.ofNat_sub (Nat.le_of_lt hlt)]
      omega
    rw [e, Int.add_mul_bmod_self_left]

theorem bvSDiv_eq (w : IntWidth) (hw : 0 < w.bits) (a b : BitVec w.bits) : bvSDiv w a b = a.sdiv b := by
  simp only [bvSDiv, ofInt_model, bvSigned_eq w hw]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

theorem bvSRem_eq (w : IntWidth) (hw : 0 < w.bits) (a b : BitVec w.bits) : bvSRem w a b = a.srem b := by
  simp only [bvSRem, ofInt_model, bvSigned_eq w hw]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, ← BitVec.toInt_srem, BitVec.toInt_bmod_cancel]

/-! ## Dividing wide and truncating -/

section Wide
variable {n m : Nat}

theorem trunc_sdiv (h : n ≤ m) (a b : BitVec n) :
    ((a.signExtend m).sdiv (b.signExtend m)).setWidth n = a.sdiv b := by
  apply BitVec.eq_of_toInt_eq
  rw [← BitVec.signExtend_eq_setWidth_of_le _ h, BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ h,
    BitVec.toInt_sdiv, BitVec.toInt_sdiv, BitVec.toInt_signExtend_of_le h, BitVec.toInt_signExtend_of_le h,
    Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 h)]

theorem trunc_srem (h : n ≤ m) (a b : BitVec n) :
    ((a.signExtend m).srem (b.signExtend m)).setWidth n = a.srem b := by
  apply BitVec.eq_of_toInt_eq
  rw [← BitVec.signExtend_eq_setWidth_of_le _ h, BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ h,
    BitVec.toInt_srem, BitVec.toInt_signExtend_of_le h, BitVec.toInt_signExtend_of_le h,
    ← BitVec.toInt_srem, BitVec.toInt_bmod_cancel]

theorem sext_ne_zero (h : n ≤ m) {b : BitVec n} (hb : b ≠ 0#n) : b.signExtend m ≠ 0#m := by
  intro e; apply hb; apply BitVec.eq_of_toInt_eq
  have := congrArg BitVec.toInt e
  rwa [BitVec.toInt_signExtend_of_le h, BitVec.toInt_zero, ← BitVec.toInt_zero (w := n)] at this
end Wide

/-- A sign extended word is never the minimum of a strictly wider type. -/
theorem no_overflow {w ww : IntWidth} (hw : 0 < w.bits) (hlt : w.bits < ww.bits) (a b : BitVec w.bits) :
    sdivOverflow ww (a.signExtend ww.bits) (b.signExtend ww.bits) = false := by
  have hne : bvSigned ww (a.signExtend ww.bits) ≠ -((2 : Int) ^ (ww.bits - 1)) := by
    rw [bvSigned_eq ww (by omega), BitVec.toInt_signExtend_of_le (Nat.le_of_lt hlt)]
    have h1 := BitVec.le_toInt a
    have h2 : (2 : Int) ^ (w.bits - 1) < 2 ^ (ww.bits - 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : w.bits - 1 < ww.bits - 1)
    omega
  simp [sdivOverflow, hne]

/-! ## Single steps -/

section Steps
variable (R : RunCall) (σ : ExecState) (dst : RegName)

theorem select_step (c : Bool) (ty : LLVMType) (oc x y : Operand) (hc : evalOperand σ oc = .bits .i1 (if c then 1#1 else 0#1)) :
    stepInstrBy R σ (.select dst oc ty x y) =
      .inr (bindReg σ dst (if c then evalTypedOperand σ ty x else evalTypedOperand σ ty y)) := by
  simp only [stepInstrBy, hc]; cases c <;> rfl

theorem sext_step {w ww : IntWidth} (h : w.bits ≤ ww.bits) (o : Operand) (v : BitVec w.bits)
    (hv : evalOperand σ o = .bits w v) :
    stepInstrBy R σ (.sext dst w o ww) = .inr (bindReg σ dst (.bits ww (v.signExtend ww.bits))) := by
  simp only [stepInstrBy, hv, dite_true, ite_eq_left h]

theorem trunc_step {w ww : IntWidth} (h : w.bits ≤ ww.bits) (o : Operand) (v : BitVec ww.bits)
    (hv : evalOperand σ o = .bits ww v) :
    stepInstrBy R σ (.trunc dst ww o w) = .inr (bindReg σ dst (.bits w (v.setWidth w.bits))) := by
  simp only [stepInstrBy, hv, dite_true, ite_eq_left h]

theorem divrem_step {w : IntWidth} (hw : 0 < w.bits) (isRem : Bool) (x y : Operand) (a b : BitVec w.bits)
    (hx : evalOperand σ x = .bits w a) (hy : evalOperand σ y = .bits w b)
    (hb : b ≠ 0#w.bits) (hov : sdivOverflow w a b = false) :
    stepInstrBy R σ (if isRem then .srem dst w x y else .sdiv dst false w x y) =
      .inr (bindReg σ dst (.bits w (if isRem then a.srem b else a.sdiv b))) := by
  have hb' : (b == 0#w.bits) = false := beq_eq_false_iff_ne.2 hb
  cases isRem <;>
    simp [stepInstrBy, divOrRem, hx, hy, hb', hov, bvSDiv_eq w hw, bvSRem_eq w hw]
end Steps

/-! ## The seven instructions -/

theorem wide_exec {R : RunCall} {σ : ExecState} {st : LowerState} {w ww : IntWidth} {oa ob : Operand} {a b : BitVec w.bits}
    (isRem : Bool) (hw : 1 < w.bits) (hlt : w.bits < ww.bits)
    (hoa : OpOld st.nextTmp oa) (hob : OpOld st.nextTmp ob)
    (hA : evalOperand σ oa = .bits w a) (hB : evalOperand σ ob = .bits w b) :
    ∃ σ', execInstrsBy R σ (emitWideDivRem st isRem w ww oa ob).2.1 = .inr σ' ∧
      evalOperand σ' (.reg (tmpReg (st.nextTmp + 6))) = .bits w (if isRem then a.srem b else a.sdiv b) ∧
      ∀ op, OpOld st.nextTmp op → evalOperand σ' op = evalOperand σ op := by
  have hle := Nat.le_of_lt hlt
  generalize hn : st.nextTmp = n at hoa hob ⊢
  -- the divisor that is used
  let c : Bool := decide (b = 0#w.bits)
  let b' : BitVec w.bits := if c then 1#w.bits else b
  have hb' : b' ≠ 0#w.bits := by
    simp only [b', c]
    split
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
      omega
    · rename_i h; simpa using h
  let q : BitVec ww.bits := if isRem then (a.signExtend ww.bits).srem (b'.signExtend ww.bits)
    else (a.signExtend ww.bits).sdiv (b'.signExtend ww.bits)
  let fin : LLVMVal := .bits w (if isRem then a.srem b else a.sdiv b)
  let σ1 := bindReg σ (tmpReg n) (.bits .i1 (if c then 1#1 else 0#1))
  let σ2 := bindReg σ1 (tmpReg (n + 1)) (.bits w b')
  let σ3 := bindReg σ2 (tmpReg (n + 2)) (.bits ww (a.signExtend ww.bits))
  let σ4 := bindReg σ3 (tmpReg (n + 3)) (.bits ww (b'.signExtend ww.bits))
  let σ5 := bindReg σ4 (tmpReg (n + 4)) (.bits ww q)
  let σ6 := bindReg σ5 (tmpReg (n + 5)) (.bits w (q.setWidth w.bits))
  let σ7 := bindReg σ6 (tmpReg (n + 6)) fin
  have f1 : ∀ op, OpOld n op → evalOperand σ1 op = evalOperand σ op := fun op h => ev_frame h _ _ _ (by omega)
  have f2 : ∀ op, OpOld n op → evalOperand σ2 op = evalOperand σ op := fun op h => (ev_frame h _ _ _ (by omega)).trans (f1 op h)
  have f3 : ∀ op, OpOld n op → evalOperand σ3 op = evalOperand σ op := fun op h => (ev_frame h _ _ _ (by omega)).trans (f2 op h)
  have f4 : ∀ op, OpOld n op → evalOperand σ4 op = evalOperand σ op := fun op h => (ev_frame h _ _ _ (by omega)).trans (f3 op h)
  have f5 : ∀ op, OpOld n op → evalOperand σ5 op = evalOperand σ op := fun op h => (ev_frame h _ _ _ (by omega)).trans (f4 op h)
  have f6 : ∀ op, OpOld n op → evalOperand σ6 op = evalOperand σ op := fun op h => (ev_frame h _ _ _ (by omega)).trans (f5 op h)
  have f7 : ∀ op, OpOld n op → evalOperand σ7 op = evalOperand σ op := fun op h => (ev_frame h _ _ _ (by omega)).trans (f6 op h)
  have s1 : stepInstrBy R σ (.icmp (tmpReg n) .eq (.int w) ob (.constInt w 0)) = .inr σ1 := by
    rw [icmp_bits R σ _ .eq w ob (.constInt w 0) b 0#_ hB rfl]
    simp [σ1, c, icmpEval]
  have s2 : stepInstrBy R σ1 (.select (tmpReg (n + 1)) (.reg (tmpReg n)) (.int w) (.constInt w 1) ob) = .inr σ2 := by
    rw [select_step R σ1 _ c _ _ _ _ (ev_self _ _ _), evT_old hob, f1 ob hob, hB]
    simp only [σ2, b']; cases c <;> rfl
  have s3 : stepInstrBy R σ2 (.sext (tmpReg (n + 2)) w oa ww) = .inr σ3 :=
    sext_step R σ2 _ hle oa a ((f2 oa hoa).trans hA)
  have s4 : stepInstrBy R σ3 (.sext (tmpReg (n + 3)) w (.reg (tmpReg (n + 1))) ww) = .inr σ4 :=
    sext_step R σ3 _ hle _ b' ((ev_tmp_ne _ _ _ _ (by omega)).trans (ev_self _ _ _))
  have s5 : stepInstrBy R σ4 (if isRem then .srem (tmpReg (n + 4)) ww (.reg (tmpReg (n + 2))) (.reg (tmpReg (n + 3)))
      else .sdiv (tmpReg (n + 4)) false ww (.reg (tmpReg (n + 2))) (.reg (tmpReg (n + 3)))) = .inr σ5 :=
    divrem_step R σ4 _ (by omega) isRem _ _ _ _ ((ev_tmp_ne _ _ _ _ (by omega)).trans (ev_self _ _ _)) (ev_self _ _ _)
      (sext_ne_zero hle hb') (no_overflow (by omega) hlt a b')
  have s6 : stepInstrBy R σ5 (.trunc (tmpReg (n + 5)) ww (.reg (tmpReg (n + 4))) w) = .inr σ6 :=
    trunc_step R σ5 _ hle _ q (ev_self _ _ _)
  have z6 : evalOperand σ6 (.reg (tmpReg n)) = .bits .i1 (if c then 1#1 else 0#1) :=
    (ev_tmp_ne _ _ _ _ (by omega)).trans <| (ev_tmp_ne _ _ _ _ (by omega)).trans <| (ev_tmp_ne _ _ _ _ (by omega)).trans <|
      (ev_tmp_ne _ _ _ _ (by omega)).trans <| (ev_tmp_ne _ _ _ _ (by omega)).trans (ev_self _ _ _)
  have hq : q.setWidth w.bits = if isRem then a.srem b' else a.sdiv b' := by
    simp only [q]; cases isRem
    · exact trunc_sdiv hle a b'
    · exact trunc_srem hle a b'
  have s7 : stepInstrBy R σ6 (.select (tmpReg (n + 6)) (.reg (tmpReg n)) (.int w)
      (if isRem then oa else .constInt w 0) (.reg (tmpReg (n + 5)))) = .inr σ7 := by
    rw [select_step R σ6 _ c _ _ _ _ z6]
    have hr : evalTypedOperand σ6 (.int w) (.reg (tmpReg (n + 5))) = .bits w (q.setWidth w.bits) := ev_self _ _ _
    have hl : evalTypedOperand σ6 (.int w) (if isRem then oa else .constInt w 0) = .bits w (if isRem then a else 0#_) := by
      cases isRem
      · rfl
      · simp only [ite_true]; rw [evT_old hoa, f6 oa hoa, hA]
    rw [hr, hl, hq]
    simp only [σ7, fin, b', c]
    by_cases hz : b = 0#w.bits
    · subst hz; cases isRem <;> simp
    · simp [hz]
  refine ⟨σ7, ?_, ev_self _ _ _, f7⟩
  simp only [emitWideDivRem, LowerState.freshTmp, hn, execInstrsBy]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  simp only [s1, s2, s3, s4, s5, s6, s7]

/-! ## The contract of the lowered operation -/

/-- The scalar types whose signed division is lowered in a wider type. -/
def wideDiv (s : ScalarTy) : Bool := s matches .i8 | .i16 | .i32

/-- The common part: seven temporaries, and the destination holds the quotient or remainder. -/
theorem wide_core {st d s a b oa ob} {ww : IntWidth} (isRem : Bool) (hs : wideDiv s = true)
    (hlt : (intWidthOfScalar s).bits < ww.bits)
    (ha : st.lookupVar? a = some (.scalar s, oa)) (hb : st.lookupVar? b = some (.scalar s, ob)) :
    OpStep st (({ st with nextTmp := st.nextTmp + 7 } : LowerState).bindVar d (.scalar s) (.reg (tmpReg (st.nextTmp + 6))))
      d (if isRem then .srem s else .sdiv s) [a, b] (emitWideDivRem st isRem (intWidthOfScalar s) ww oa ob).2.1 := by
  have hw : 1 < (intWidthOfScalar s).bits := by cases s <;> first | decide | simp [wideDiv] at hs
  refine ⟨Nat.le_add_right _ 7, rfl, rfl, rfl, rfl, ?_⟩
  intro R env σ h vals v hE hargs hev
  obtain ⟨a', hea, hA⟩ := envWord hE ha
  obtain ⟨b', heb, hB⟩ := envWord hE hb
  obtain ⟨-, -, -, -, hoa⟩ := hE a _ _ ha
  obtain ⟨-, -, -, -, hob⟩ := hE b _ _ hb
  simp [hea, heb] at hargs; subst hargs
  have hv : v = .word s ((if isRem then (lo s a').srem (lo s b') else (lo s a').sdiv (lo s b')).setWidth 64) := by
    cases isRem
    · simp only [Bool.false_eq_true, ite_false, shape_sdiv] at hev ⊢
      simpa [wBin, ok_sdiv] using hev.symm
    · simp only [ite_true, shape_srem] at hev ⊢
      simpa [wBin, ok_srem] using hev.symm
  subst hv
  obtain ⟨σ', hx, hr, hf⟩ := wide_exec (R := R) (st := st) isRem hw hlt hoa hob hA hB
  refine ⟨σ', hx, EnvLL.bindNew (n := st.nextTmp + 7) hE (by omega) (Or.inr ⟨st.nextTmp + 6, by omega, rfl⟩) hf ?_ ?_⟩
  · refine valLL_word.2 (hr.trans ?_)
    congr 1
    have key : ∀ x : BitVec s.bits, x = lo s (x.setWidth 64) := fun x => (LeanNative.Proofs.Ingest.PrimAgree.lo_sw64 s x).symm
    cases s <;> cases isRem <;> exact key _
  · show _ = _
    rw [LeanNative.Proofs.Ingest.PrimAgree.clamp_sw]
    exact congrArg _ (LeanNative.Proofs.Ingest.PrimAgree.lo_sw64 _ _)

/-- Lowered 8, 16 and 32 bit `sdiv` runs without undefined behaviour for all inputs and gives the `LNIR0` value. -/
theorem sdiv_wide_step {st d ty s a b ins st1} (hs : wideDiv s = true)
    (hl : lowerPrimOp st d ty (.sdiv s) [a, b] = some (ins, st1)) : OpStep st st1 d (.sdiv s) [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      cases s <;> try (simp [wideDiv] at hs; done)
      all_goals
        simp [lowerPrimOp, ha, hb, emitSafeDivRem, intWidthOfScalar, divWideOf?] at hl
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
      · exact wide_core (ww := .i32) false hs (by decide) ha hb
      · exact wide_core (ww := .i32) false hs (by decide) ha hb
      · exact wide_core (ww := .i64) false hs (by decide) ha hb

/-- The same for `srem`. -/
theorem srem_wide_step {st d ty s a b ins st1} (hs : wideDiv s = true)
    (hl : lowerPrimOp st d ty (.srem s) [a, b] = some (ins, st1)) : OpStep st st1 d (.srem s) [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      cases s <;> try (simp [wideDiv] at hs; done)
      all_goals
        simp [lowerPrimOp, ha, hb, emitSafeDivRem, intWidthOfScalar, divWideOf?] at hl
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
      · exact wide_core (ww := .i32) true hs (by decide) ha hb
      · exact wide_core (ww := .i32) true hs (by decide) ha hb
      · exact wide_core (ww := .i64) true hs (by decide) ha hb

end LeanNative.Proofs.Lowering.LowerSim
