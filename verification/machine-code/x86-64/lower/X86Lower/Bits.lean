import X86Lower.Emit

/-! # Facts about bits

What the model computes for flags, shifts and constants, in the terms of `Code`. -/

namespace X86Lower

open X86 X86.User X86.Insn Kernels LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

theorem msb_eq {n : Nat} (x : BitVec (n + 1)) : Bits.msb x = x.msb := (BitVec.msb_eq_getLsbD_last x).symm

theorem flags_z (a b : BitVec 64) (f : Flags) : (compareFlags a b f).zf = (a == b) := by
  show (a - b == 0#64) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

theorem flags_c (a b : BitVec 64) (f : Flags) : (compareFlags a b f).cf = a.ult b := Kernels.borrow (n := 63) a b

theorem flags_so (a b : BitVec 64) (f : Flags) :
    ((compareFlags a b f).sf != (compareFlags a b f).of) = a.slt b := by
  show (Bits.msb (a - b) != Bits.msb ((a ^^^ b) &&& (a ^^^ (a - b)))) = _
  rw [msb_eq (n := 63) (a - b), msb_eq (n := 63) ((a ^^^ b) &&& (a ^^^ (a - b))), BitVec.msb_and, BitVec.msb_xor,
    BitVec.msb_xor, BitVec.slt_eq_ult]
  have ha := a.isLt; have hb := b.isLt
  have e2 : a.msb = b.msb → (a - b).msb = a.ult b := by
    simp only [BitVec.msb_eq_decide, BitVec.ult, BitVec.toNat_sub]
    intro h
    rw [decide_eq_decide] at h ⊢
    omega
  have e3 : a.msb ≠ b.msb → a.ult b = b.msb := by
    simp only [BitVec.msb_eq_decide, BitVec.ult, ne_eq]
    intro h
    rw [decide_eq_decide] at h ⊢
    omega
  cases h1 : a.msb <;> cases h2 : b.msb <;> cases h3 : (a - b).msb <;> cases h4 : a.ult b <;> simp_all

theorem code_holds (op : CmpOp) (a b : BitVec 64) (f : Flags) :
    (code op).1.holds (compareFlags a b f) = op.eval a b ∧
      (code op).2.holds (compareFlags a b f) = !op.eval a b := by
  have hz := flags_z a b f
  have hc := flags_c a b f
  have hs := flags_so a b f
  have hle : a.ule b = (a.ult b || (a == b)) := by
    rw [Bool.eq_iff_iff]
    simp only [BitVec.ule, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    omega
  have hsle : a.sle b = ((a == b) || a.slt b) := by
    rw [Bool.eq_iff_iff]
    simp only [BitVec.sle, BitVec.slt, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toInt_inj]
    omega
  have hv : ((compareFlags a b f).sf == (compareFlags a b f).of) = !a.slt b := by rw [← hs]; simp [bne]
  cases op <;>
    simp only [code, Cond.holds, CmpOp.eval, hz, hc, hv, hle, hsle, bne, Bool.not_not, Bool.not_or, and_self]

theorem small_eq {v : U64} (h : small v = true) : (v.setWidth 32).signExtend 64 = v := (beq_iff_eq.1 h).symm

theorem ones_eq (x : BitVec 64) : (Bits.onePositions x).length = ones x := by
  rw [Bits.onePositions, ones, List.countP_eq_length_filter]; rfl

theorem ext_shift (sg : Bool) (a : BitVec 64) (n : Nat) (h0 : 0 < n) (hn : n ≤ 64) :
    (if sg then ShiftOp.sar else ShiftOp.shr).apply (n := 64) (a <<< (64 - n)) (64 - n) = extend sg n a := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  cases sg
  · show ((a <<< (64 - n)) >>> (64 - n)).getLsbD j = ((a.setWidth n).setWidth 64).getLsbD j
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h : j < n
    · simp [h, hj, show 64 - n + j < 64 by omega, show 64 - n + j - (64 - n) = j by omega]
    · simp [h, show ¬ 64 - n + j < 64 by omega]
  · show ((a <<< (64 - n)).sshiftRight (64 - n)).getLsbD j = ((a.setWidth n).signExtend 64).getLsbD j
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h : j < n
    · simp [h, hj, show 64 - n + j < 64 by omega, show 64 - n + j - (64 - n) = j by omega, show ¬ 64 ≤ j by omega]
    · simp [h, hj, show n - 1 < n by omega, show ¬ 64 - n + j < 64 by omega, show 64 - 1 - (64 - n) = n - 1 by omega, show ¬ 64 ≤ j by omega, show ¬ 63 < 64 - n by omega]

theorem shl_min (a : BitVec 64) (k : Nat) (h : k < 64) : ShiftOp.shl.apply (n := 64) a k = a <<< k := by
  show a <<< min k 64 = _
  rw [Nat.min_eq_left (by omega)]

end X86Lower
