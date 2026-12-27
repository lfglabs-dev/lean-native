import LeanNative.IR.SignedPrim
import LeanNative.Semantics.LCNFSigned
import LeanNative.Proofs.Ingest.PrimShape

/-!
# Signed `fap` agreement (`LeanNative.Proofs.Ingest.SignedAgree`)

`matchSignedPrimOp?` (what ingest emits) and `lcnfSignedFap` (Lean's own `Int8` .. `Int64` functions)
name the same primitives and compute the same values, for every argument list and heap.

The word lemmas (`ok_*`) hold for every width. `signedTables` pairs the two tables entry by entry;
everything the ingest proofs need about a signed name follows from `signed_lookup`.
-/

namespace LeanNative.Proofs.Ingest.PrimAgree

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-! ## Word instructions and `BitVec` operations of the same width -/

/-- The low `s.bits` bits of a word: the value a signed type of that width holds. -/
abbrev lo (s : ScalarTy) (a : BitVec 64) : BitVec s.bits := a.setWidth s.bits

theorem bits_pos (s : ScalarTy) : 0 < s.bits := by cases s <;> decide

theorem ok_add (s : ScalarTy) (a b : BitVec 64) : s.clamp (a + b) = (lo s a + lo s b).setWidth 64 := by
  rw [clamp_sw, BitVec.setWidth_add _ _ (ScalarTy.bits_le_64 s)]
theorem ok_mul (s : ScalarTy) (a b : BitVec 64) : s.clamp (a * b) = (lo s a * lo s b).setWidth 64 := by
  rw [clamp_sw, BitVec.setWidth_mul _ _ (ScalarTy.bits_le_64 s)]
theorem ok_neg (s : ScalarTy) (a : BitVec 64) : s.clamp (-a) = (-lo s a).setWidth 64 := by
  rw [clamp_sw, BitVec.setWidth_neg_of_le (ScalarTy.bits_le_64 s)]
theorem ok_sub (s : ScalarTy) (a b : BitVec 64) : s.clamp (a - b) = (lo s a - lo s b).setWidth 64 := by
  rw [BitVec.sub_eq_add_neg, ok_add, BitVec.sub_eq_add_neg, lo, lo, lo, BitVec.setWidth_neg_of_le (ScalarTy.bits_le_64 s)]
theorem ok_and (s : ScalarTy) (a b : BitVec 64) : s.clamp (a &&& b) = (lo s a &&& lo s b).setWidth 64 := by
  rw [clamp_sw, BitVec.setWidth_and]
theorem ok_or (s : ScalarTy) (a b : BitVec 64) : s.clamp (a ||| b) = (lo s a ||| lo s b).setWidth 64 := by
  rw [clamp_sw, BitVec.setWidth_or]
theorem ok_xor (s : ScalarTy) (a b : BitVec 64) : s.clamp (a ^^^ b) = (lo s a ^^^ lo s b).setWidth 64 := by
  rw [clamp_sw, BitVec.setWidth_xor]
theorem ok_not (s : ScalarTy) (a : BitVec 64) : s.clamp (~~~a) = (~~~lo s a).setWidth 64 := by
  rw [clamp_sw, BitVec.setWidth_not (ScalarTy.bits_le_64 s)]

theorem lo_sw64 (s : ScalarTy) (x : BitVec s.bits) : lo s (x.setWidth 64) = x := by
  have := ScalarTy.bits_le_64 s
  apply BitVec.eq_of_toNat_eq
  simp only [lo, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) this)),
    Nat.mod_eq_of_lt x.isLt]

theorem lo_clamp (s : ScalarTy) (a : BitVec 64) : lo s (s.clamp a) = lo s a := by
  rw [clamp_sw]; exact lo_sw64 s _

/-- `signExtendTo64` is `BitVec.signExtend` of the low bits. -/
theorem sext_eq (s : ScalarTy) (a : BitVec 64) : s.signExtendTo64 a = (lo s a).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : (((s.clamp a >>> BitVec.ofNat 64 (s.bits - 1)) &&& 1#64) == 0#64) = !(lo s a).msb := by
    rw [← lo_clamp, BitVec.msb_eq_getLsbD_last, lo, BitVec.getLsbD_setWidth,
      decide_eq_true (by have := bits_pos s; omega), Bool.true_and, Bool.eq_iff_iff, beq_iff_eq]
    have hs : (BitVec.ofNat 64 (s.bits - 1)).toNat = s.bits - 1 := by cases s <;> rfl
    rw [BitVec.ushiftRight_eq', hs]
    constructor
    · intro h; have := congrArg (·.getLsbD 0) h; simpa using this
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases h0 : j = 0
      · subst h0; simpa using h
      · simp [h0]
  have hc : ∀ j, (s.clamp a).getLsbD j = (decide (j < s.bits) && a.getLsbD j) := by
    intro j; rw [clamp_sw]; simp [BitVec.getLsbD_setWidth]; have := ScalarTy.bits_le_64 s; intro hj; omega
  unfold ScalarTy.signExtendTo64
  have hsz : (BitVec.ofNat 64 s.bits).toNat = s.bits := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (ScalarTy.bits_le_64 s) (by decide))
  simp only [h, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hb : s.bits = 64
  · simp only [hb, beq_self_eq_true, Bool.true_or, ite_true, hc, lo, hi]
    simp [hb, hi]
  · have hlt : s.bits < 64 := Nat.lt_of_le_of_ne (ScalarTy.bits_le_64 s) hb
    cases hm : (lo s a).msb
    · simp only [Bool.not_false, Bool.or_true, ite_true, hc]
      by_cases hj : i < s.bits <;> simp [hj, lo]
    · simp only [beq_false_of_ne hb, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false,
        BitVec.getLsbD_or, hc, BitVec.shiftLeft_eq', hsz, BitVec.getLsbD_shiftLeft, hi]
      have : (0xFFFFFFFFFFFFFFFF#64) = BitVec.allOnes 64 := rfl
      rw [this, BitVec.getLsbD_allOnes]
      by_cases hj : i < s.bits <;> simp [hj, lo] <;> omega

theorem toInt_sext (s : ScalarTy) (a : BitVec 64) : (s.signExtendTo64 a).toInt = (lo s a).toInt := by
  rw [sext_eq, BitVec.toInt_signExtend_of_le (ScalarTy.bits_le_64 s)]

theorem ok_slt (s : ScalarTy) (a b : BitVec 64) :
    (s.signExtendTo64 a).slt (s.signExtendTo64 b) = (lo s a).slt (lo s b) := by
  simp only [BitVec.slt_eq_decide, toInt_sext]
theorem ok_sle (s : ScalarTy) (a b : BitVec 64) :
    (s.signExtendTo64 a).sle (s.signExtendTo64 b) = (lo s a).sle (lo s b) := by
  simp only [BitVec.sle_eq_decide, toInt_sext]
theorem ok_eq (s : ScalarTy) (a b : BitVec 64) : (s.clamp a == s.clamp b) = decide (lo s a = lo s b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h; rw [← lo_clamp s a, h, lo_clamp]
  · intro h; rw [clamp_sw, clamp_sw]; exact congrArg _ h

theorem ok_sext (s r : ScalarTy) (a : BitVec 64) :
    r.clamp (s.signExtendTo64 a) = ((lo s a).signExtend r.bits).setWidth 64 := by
  have hr := ScalarTy.bits_le_64 r
  rw [sext_eq, clamp_sw]
  apply congrArg
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 64 := Nat.lt_of_lt_of_le hi hr
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, hi', decide_true, Bool.true_and]

theorem ok_trunc (s r : ScalarTy) (hrs : r.bits ≤ s.bits) (a : BitVec 64) :
    r.clamp a = ((lo s a).signExtend r.bits).setWidth 64 := by
  rw [BitVec.signExtend_eq_setWidth_of_le _ hrs, clamp_sw]
  apply congrArg
  exact (BitVec.setWidth_setWidth_of_le _ hrs).symm

/-- Value of a clamped word whose signed value is known modulo `2^64`. -/
theorem clamp_of_toInt (s : ScalarTy) (X : BitVec 64) (x : BitVec s.bits) (h : X.toInt.bmod (2 ^ s.bits) = x.toInt) :
    s.clamp X = x.setWidth 64 := by
  rw [clamp_sw]; apply congrArg
  apply BitVec.eq_of_toInt_eq
  rw [← BitVec.signExtend_eq_setWidth_of_le _ (ScalarTy.bits_le_64 s),
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (ScalarTy.bits_le_64 s), h]

theorem sdiv64 (s : ScalarTy) (a b : BitVec 64) :
    s.clamp ((s.signExtendTo64 a).sdiv (s.signExtendTo64 b)) = ((lo s a).sdiv (lo s b)).setWidth 64 := by
  apply clamp_of_toInt
  rw [BitVec.toInt_sdiv, BitVec.toInt_sdiv, toInt_sext, toInt_sext,
    Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 (ScalarTy.bits_le_64 s))]
theorem srem64 (s : ScalarTy) (a b : BitVec 64) :
    s.clamp ((s.signExtendTo64 a).srem (s.signExtendTo64 b)) = ((lo s a).srem (lo s b)).setWidth 64 := by
  apply clamp_of_toInt
  rw [BitVec.toInt_srem, toInt_sext, toInt_sext, ← BitVec.toInt_srem, BitVec.toInt_bmod_cancel]

theorem clamp_clamp (s : ScalarTy) (a : BitVec 64) : s.clamp (s.clamp a) = s.clamp a := by
  rw [clamp_sw s (s.clamp a), clamp_sw s a]; exact congrArg _ (lo_sw64 s _)
theorem sext_clamp (s : ScalarTy) (a : BitVec 64) : s.signExtendTo64 (s.clamp a) = s.signExtendTo64 a := by
  rw [sext_eq, sext_eq, lo_clamp]
theorem lo_mask (s : ScalarTy) : lo s s.mask64 = -1#s.bits := by cases s <;> decide
theorem lo_intMin (s : ScalarTy) : lo s s.intMin64 = BitVec.intMin s.bits := by cases s <;> decide
theorem intMin_sw (s : ScalarTy) : s.intMin64 = (BitVec.intMin s.bits).setWidth 64 := by cases s <;> decide

/-- The value `evalPrimOp (.sdiv s)` gives. -/
def sdivW (s : ScalarTy) (a b : BitVec 64) : BitVec 64 :=
  if s.clamp b == 0#64 then 0#64
  else if s.clamp a == s.intMin64 && s.clamp b == s.mask64 then s.intMin64
  else s.clamp (BitVec.sdiv (s.signExtendTo64 (s.clamp a)) (s.signExtendTo64 (s.clamp b)))
/-- The value `evalPrimOp (.srem s)` gives. -/
def sremW (s : ScalarTy) (a b : BitVec 64) : BitVec 64 :=
  if s.clamp b == 0#64 then s.clamp a
  else if s.clamp a == s.intMin64 && s.clamp b == s.mask64 then 0#64
  else s.clamp (BitVec.srem (s.signExtendTo64 (s.clamp a)) (s.signExtendTo64 (s.clamp b)))

/-- Signed division is `BitVec.sdiv`, also by zero and for `minimum / -1`. -/
theorem ok_sdiv (s : ScalarTy) (a b : BitVec 64) :
    sdivW s a b = ((lo s a).sdiv (lo s b)).setWidth 64 := by
  unfold sdivW
  split
  · rename_i h
    have hb : lo s b = 0#s.bits := by rw [← lo_clamp, eq_of_beq h]; simp [lo]
    rw [hb, BitVec.sdiv_zero]; simp
  · split
    · rename_i h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      have ha : lo s a = BitVec.intMin s.bits := by rw [← lo_clamp, h.1, lo_intMin]
      have hb : lo s b = -1#s.bits := by rw [← lo_clamp, h.2, lo_mask]
      rw [ha, hb, BitVec.intMin_sdiv_neg_one, intMin_sw]
    · rw [sext_clamp, sext_clamp, sdiv64]
/-- Signed remainder is `BitVec.srem`, also by zero and for `minimum % -1`. -/
theorem ok_srem (s : ScalarTy) (a b : BitVec 64) :
    sremW s a b = ((lo s a).srem (lo s b)).setWidth 64 := by
  unfold sremW
  split
  · rename_i h
    have hb : lo s b = 0#s.bits := by rw [← lo_clamp, eq_of_beq h]; simp [lo]
    rw [hb, BitVec.srem_zero, clamp_sw]
  · split
    · rename_i h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      have hb : lo s b = -1#s.bits := by rw [← lo_clamp, h.2, lo_mask]
      have h0 : (lo s a).srem (-1#s.bits) = 0#s.bits := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_srem, show (-1#s.bits).toInt = -1 by cases s <;> decide, Int.tmod_neg, Int.tmod_one,
          BitVec.toInt_zero]
      rw [hb, h0]; simp
    · rw [sext_clamp, sext_clamp, srem64]

/-- Lean reduces a signed count with `smod`; for every width used this is the masked count, also for
    a negative count, because the width divides `2 ^ s.bits`. -/
theorem smod_count (s : ScalarTy) (hs : s ≠ .i1) (b : BitVec 64) :
    ((lo s b).smod (BitVec.ofNat s.bits s.bits)).toNat = (b &&& s.shiftMask64).toNat := by
  rw [shiftMask_toNat]
  have hx : (lo s b).toNat = b.toNat % 2 ^ s.bits := BitVec.toNat_setWidth ..
  have h := BitVec.toInt_smod (x := lo s b) (y := BitVec.ofNat s.bits s.bits)
  have hn : (BitVec.ofNat s.bits s.bits).toInt = s.bits := by cases s <;> first | exact absurd rfl hs | decide
  rw [hn, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _), BitVec.toInt_eq_toNat_cond,
    BitVec.toInt_eq_toNat_cond] at h
  have h1 := (lo s b).isLt
  have h2 := ((lo s b).smod (BitVec.ofNat s.bits s.bits)).isLt
  generalize ((lo s b).smod (BitVec.ofNat s.bits s.bits)).toNat = y at *
  generalize (lo s b).toNat = x at *
  cases s <;> first | exact absurd rfl hs | skip
  all_goals
    simp only [ScalarTy.bits, Nat.reducePow] at hx h h1 h2 ⊢
    omega

theorem ok_shl (s : ScalarTy) (hs : s ≠ .i1) (a b : BitVec 64) :
    s.clamp (s.clamp a <<< (b &&& s.shiftMask64))
      = (lo s a <<< ((lo s b).smod (BitVec.ofNat s.bits s.bits))).setWidth 64 := by
  rw [clamp_sw s (_ <<< _)]; apply congrArg
  rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq', smod_count s hs]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h64 := ScalarTy.bits_le_64 s
  rw [clamp_sw]
  generalize (b &&& s.shiftMask64).toNat = k
  simp only [lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, Nat.lt_of_lt_of_le hi h64,
    show i - k < 64 by omega, show i - k < s.bits by omega, decide_true, Bool.true_and]

theorem ok_ashr (s : ScalarTy) (hs : s ≠ .i1) (a b : BitVec 64) :
    s.clamp ((s.signExtendTo64 a).sshiftRight' (b &&& s.shiftMask64))
      = ((lo s a).sshiftRight' ((lo s b).smod (BitVec.ofNat s.bits s.bits))).setWidth 64 := by
  apply clamp_of_toInt
  rw [BitVec.toInt_sshiftRight', BitVec.toInt_sshiftRight', smod_count s hs, toInt_sext, ← BitVec.toInt_sshiftRight,
    BitVec.toInt_bmod_cancel]

/-! ## Entries of the two tables -/

theorem shape_sdiv (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.sdiv s) args h = wBin s s (sdivW s) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> try rfl
  simp only [evalPrimOp, wBin, sdivW]
  repeat' split
  all_goals simp_all

theorem shape_srem (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.srem s) args h = wBin s s (sremW s) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> try rfl
  simp only [evalPrimOp, wBin, sremW]
  repeat' split
  all_goals simp_all

theorem shape_ashr (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.ashr s) args h
      = wBin s s (fun a b => s.clamp ((s.signExtendTo64 a).sshiftRight' (b &&& s.shiftMask64))) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_neg (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.neg s) args h = wUn s s (fun a => s.clamp (-a)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, rest⟩⟩ <;> (try cases v1) <;> rfl

theorem shape_sext (s r : ScalarTy) (hsr : s.bits ≤ r.bits) (args : List Val) (h : Heap) :
    evalPrimOp (.sext s r) args h = wUn s r (fun a => r.clamp (s.signExtendTo64 a)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, rest⟩⟩ <;> (try cases v1) <;> try rfl
  simp [evalPrimOp, wUn, hsr]

theorem shape_trunc (s r : ScalarTy) (hrs : r.bits ≤ s.bits) (args : List Val) (h : Heap) :
    evalPrimOp (.trunc s r) args h = wUn s r (fun a => r.clamp a) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, rest⟩⟩ <;> (try cases v1) <;> try rfl
  simp [evalPrimOp, wUn, hrs]

theorem shape_slt (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.slt s) args h = wBin s .i1
      (fun a b => if (s.signExtendTo64 a).slt (s.signExtendTo64 b) = true then 1#64 else 0#64) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_sle (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.sle s) args h = wBin s .i1
      (fun a b => if (s.signExtendTo64 a).sle (s.signExtendTo64 b) = true then 1#64 else 0#64) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_eq_raw (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.eq s) args h = wBin s .i1
      (fun a b => if (s.clamp a == s.clamp b) = true then 1#64 else 0#64) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

/-- What ingest emits for `p` computes `g`: directly, or through `zext i1 i8` for a comparison. -/
def Image (p : PrimOp × LNIRType) (g : List Val → Option Val) : Prop :=
  ∀ args h, (if p.2 = .scalar .i1 then (evalPrimOp p.1 args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
    else evalPrimOp p.1 args h) = g args

/-- The words `g` takes and gives, for the result type `ty` of its instruction. -/
structure Typed (ty : LNIRType) (g : List Val → Option Val) : Prop where
  words : ∀ args v, g args = some v → ∀ x ∈ args, ∃ s b, x = Val.word s b
  defined : ∃ ws, (g ws).isSome = true
  result : ∀ args v, g args = some v → ∃ s b, v = .word s b ∧ s.clamp b = b ∧
    ((ty = .scalar .i1 ∧ s = .i8) ∨ (ty = .scalar s ∧ s ≠ .i1))

/-- A table entry is right: the values agree and the types are as ingest declares them. -/
structure EntryOK (p : PrimOp × LNIRType) (g : List Val → Option Val) : Prop where
  image : Image p g
  typed : Typed p.2 g

theorem clamp_wr (s : ScalarTy) (x : BitVec s.bits) : s.clamp (x.setWidth 64) = x.setWidth 64 := by
  rw [clamp_sw]; exact congrArg _ (lo_sw64 s x)

theorem sBin_typed {α β : Type} {s : ScalarTy} {mk : BitVec s.bits → α} {wr : β → Val} {g : α → α → β}
    {ty : LNIRType} (hwr : ∀ y, ∃ r b, wr y = .word r b ∧ r.clamp b = b ∧
      ((ty = .scalar .i1 ∧ r = .i8) ∨ (ty = .scalar r ∧ r ≠ .i1))) :
    Typed ty (sBin (rdS s mk) wr g) where
  words := by
    rintro (_ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩) v h <;>
      simp [sBin, rdS] at h ⊢
  defined := ⟨[.word s 0#64, .word s 0#64], by simp [sBin, rdS]⟩
  result := by
    rintro (_ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩) v h <;> simp only [sBin, reduceCtorEq] at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, -, y, -, rfl⟩ := h
    exact hwr _

theorem sUn_typed {α β : Type} {s : ScalarTy} {mk : BitVec s.bits → α} {wr : β → Val} {g : α → β}
    {ty : LNIRType} (hwr : ∀ y, ∃ r b, wr y = .word r b ∧ r.clamp b = b ∧
      ((ty = .scalar .i1 ∧ r = .i8) ∨ (ty = .scalar r ∧ r ≠ .i1))) :
    Typed ty (sUn (rdS s mk) wr g) where
  words := by
    rintro (_ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩) v h <;> simp [sUn, rdS] at h ⊢
  defined := ⟨[.word s 0#64], by simp [sUn, rdS]⟩
  result := by
    rintro (_ | ⟨v1, _ | ⟨v2, rest⟩⟩) v h <;> simp only [sUn, reduceCtorEq] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h
    exact hwr _

theorem beq_scalar (s r : ScalarTy) : (s == r) = decide (s = r) := by cases s <;> cases r <;> rfl

theorem wBin_eq_sBin {α β : Type} {s r : ScalarTy} {mk : BitVec s.bits → α} {wr : β → Val} {g : α → α → β}
    {G : BitVec 64 → BitVec 64 → BitVec 64} (hG : ∀ a b, Val.word r (G a b) = wr (g (mk (lo s a)) (mk (lo s b))))
    (args : List Val) : wBin s r G args = sBin (rdS s mk) wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩ <;>
    simp only [wBin, sBin, rdS, Option.bind_none, Option.map_none, Option.bind_fun_none] <;> try rfl
  by_cases h1 : s = s1
  · simp [beq_scalar, h1, hG]
  · simp [beq_scalar, h1]

theorem wUn_eq_sUn {α β : Type} {s r : ScalarTy} {mk : BitVec s.bits → α} {wr : β → Val} {g : α → β}
    {G : BitVec 64 → BitVec 64} (hG : ∀ a, Val.word r (G a) = wr (g (mk (lo s a))))
    (args : List Val) : wUn s r G args = sUn (rdS s mk) wr g args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;>
    simp only [wUn, sUn, rdS, Option.map_none] <;> try rfl
  by_cases h1 : s = s1 <;> simp [beq_scalar, h1, hG]

theorem EntryOK.bin {α : Type} {op : PrimOp} {s : ScalarTy} (hs : s ≠ .i1) {G : BitVec 64 → BitVec 64 → BitVec 64}
    (shape : ∀ args h, evalPrimOp op args h = wBin s s G args)
    {mk : BitVec s.bits → α} {bits : α → BitVec s.bits} {g : α → α → α}
    (hG : ∀ a b, G a b = (bits (g (mk (lo s a)) (mk (lo s b)))).setWidth 64) :
    EntryOK (op, .scalar s) (sBin (rdS s mk) (wrS s bits) g) where
  image args h := by
    rw [ite_eq_right (fun h => hs (by injection h)), shape]
    exact wBin_eq_sBin (fun a b => by rw [hG]; rfl) args
  typed := sBin_typed fun y => ⟨s, _, rfl, clamp_wr s _, .inr ⟨rfl, hs⟩⟩

theorem EntryOK.un {α β : Type} {op : PrimOp} {s r : ScalarTy} (hr : r ≠ .i1) {G : BitVec 64 → BitVec 64}
    (shape : ∀ args h, evalPrimOp op args h = wUn s r G args)
    {mk : BitVec s.bits → α} {bits : β → BitVec r.bits} {g : α → β}
    (hG : ∀ a, G a = (bits (g (mk (lo s a)))).setWidth 64) :
    EntryOK (op, .scalar r) (sUn (rdS s mk) (wrS r bits) g) where
  image args h := by
    rw [ite_eq_right (fun h => hr (by injection h)), shape]
    exact wUn_eq_sUn (fun a => by rw [hG]; rfl) args
  typed := sUn_typed fun y => ⟨r, _, rfl, clamp_wr r _, .inr ⟨rfl, hr⟩⟩

theorem EntryOK.cmp {α : Type} {op : PrimOp} {s : ScalarTy} {c : BitVec 64 → BitVec 64 → Bool}
    (shape : ∀ args h, evalPrimOp op args h = wBin s .i1 (fun a b => if c a b = true then 1#64 else 0#64) args)
    {mk : BitVec s.bits → α} {g : α → α → Bool} (hc : ∀ a b, c a b = g (mk (lo s a)) (mk (lo s b))) :
    EntryOK (op, .scalar .i1) (sBin (rdS s mk) wrB g) where
  image args h := by
    rw [ite_eq_left rfl, shape, wBin_zext]
    exact wBin_eq_sBin (fun a b => by rw [hc, wrB, toUInt8_toBitVec]) args
  typed := sBin_typed fun y => ⟨.i8, _, rfl, by cases y <;> decide, .inl ⟨rfl, rfl⟩⟩

/-- The two tables name the same primitives in the same order, and each entry is right. -/
def Tables : List (Lean.Name × PrimOp × LNIRType) → List SignedFap → Prop
  | [], [] => True
  | (n, p) :: l, (m, g) :: r => n = m ∧ EntryOK p g ∧ Tables l r
  | _, _ => False

theorem Tables.nil : Tables [] [] := trivial

theorem Tables.cons {n p g l r} (hp : EntryOK p g) (h : Tables l r) : Tables ((n, p) :: l) ((n, g) :: r) :=
  ⟨rfl, hp, h⟩

theorem Tables.append : ∀ {l r l' r'}, Tables l r → Tables l' r' → Tables (l ++ l') (r ++ r')
  | [], [], _, _, _, h' => h'
  | _ :: _, _ :: _, _, _, ⟨hn, hp, h⟩, h' => ⟨hn, hp, Tables.append h h'⟩

theorem Tables.lookup (f : Lean.Name) : ∀ {l r}, Tables l r →
    (l.lookup f = none ∧ r.lookup f = none) ∨ ∃ p g, l.lookup f = some p ∧ r.lookup f = some g ∧ EntryOK p g
  | [], [], _ => .inl ⟨rfl, rfl⟩
  | (n, p) :: _, (_, g) :: _, ⟨rfl, hp, h⟩ => by
    simp only [List.lookup_cons]
    cases f == n with
    | true => exact .inr ⟨p, g, rfl, rfl, hp⟩
    | false => exact Tables.lookup f h

/-- The fifteen operations of one signed type. -/
macro "signed_table" t:ident s:term : tactic => do
  let mk := Lean.mkIdent (t.getId ++ `ofBitVec)
  let bv := Lean.mkIdent (t.getId ++ `toBitVec)
  `(tactic| exact
  .cons (.bin (by decide) (shape_add $s) (ok_add $s)) <|
  .cons (.bin (by decide) (shape_sub $s) (ok_sub $s)) <|
  .cons (.bin (by decide) (shape_mul $s) (ok_mul $s)) <|
  .cons (.bin (by decide) (shape_sdiv $s) (ok_sdiv $s)) <|
  .cons (.bin (by decide) (shape_srem $s) (ok_srem $s)) <|
  .cons (.bin (by decide) (shape_band $s) (ok_and $s)) <|
  .cons (.bin (by decide) (shape_bor $s) (ok_or $s)) <|
  .cons (.bin (by decide) (shape_bxor $s) (ok_xor $s)) <|
  .cons (.bin (by decide) (shape_shl $s) (ok_shl $s (by decide))) <|
  .cons (.bin (by decide) (shape_ashr $s) (ok_ashr $s (by decide))) <|
  .cons (.un (by decide) (shape_neg $s) (ok_neg $s)) <|
  .cons (.un (by decide) (shape_not $s) (ok_not $s)) <|
  .cons (.cmp (shape_eq_raw $s) (fun a b => (ok_eq $s a b).trans (decide_eq_decide.mpr ⟨congrArg $mk, congrArg $bv⟩))) <|
  .cons (.cmp (shape_slt $s) (fun a b => (ok_slt $s a b).trans Bool.decide_eq_true.symm)) <|
  .cons (.cmp (shape_sle $s) (fun a b => (ok_sle $s a b).trans Bool.decide_eq_true.symm)) .nil)

theorem int8Tables : Tables (signedOps ``Int8 .i8) int8Faps := by signed_table Int8 .i8
theorem int16Tables : Tables (signedOps ``Int16 .i16) int16Faps := by signed_table Int16 .i16
theorem int32Tables : Tables (signedOps ``Int32 .i32) int32Faps := by signed_table Int32 .i32
theorem int64Tables : Tables (signedOps ``Int64 .i64) int64Faps := by signed_table Int64 .i64
theorem isizeTables : Tables (signedOps ``ISize .usize) isizeFaps := by signed_table Int64 .usize

/-- Between `Int64` and `ISize` the word does not change. -/
theorem ok_same64 (a : BitVec 64) : ScalarTy.i64.clamp (ScalarTy.i64.signExtendTo64 a) = (a.setWidth 64).setWidth 64 := by
  rw [ok_sext]; simp [lo, ScalarTy.bits]

theorem convTables : Tables signedConvs signedConvFaps := by
  exact
  .cons (.un (by decide) (shape_sext .i8 .i16 (by decide)) (ok_sext .i8 .i16)) <|
  .cons (.un (by decide) (shape_sext .i8 .i32 (by decide)) (ok_sext .i8 .i32)) <|
  .cons (.un (by decide) (shape_sext .i8 .i64 (by decide)) (ok_sext .i8 .i64)) <|
  .cons (.un (by decide) (shape_sext .i8 .usize (by decide)) (ok_sext .i8 .usize)) <|
  .cons (.un (by decide) (shape_trunc .i16 .i8 (by decide)) (ok_trunc .i16 .i8 (by decide))) <|
  .cons (.un (by decide) (shape_sext .i16 .i32 (by decide)) (ok_sext .i16 .i32)) <|
  .cons (.un (by decide) (shape_sext .i16 .i64 (by decide)) (ok_sext .i16 .i64)) <|
  .cons (.un (by decide) (shape_sext .i16 .usize (by decide)) (ok_sext .i16 .usize)) <|
  .cons (.un (by decide) (shape_trunc .i32 .i8 (by decide)) (ok_trunc .i32 .i8 (by decide))) <|
  .cons (.un (by decide) (shape_trunc .i32 .i16 (by decide)) (ok_trunc .i32 .i16 (by decide))) <|
  .cons (.un (by decide) (shape_sext .i32 .i64 (by decide)) (ok_sext .i32 .i64)) <|
  .cons (.un (by decide) (shape_sext .i32 .usize (by decide)) (ok_sext .i32 .usize)) <|
  .cons (.un (by decide) (shape_trunc .i64 .i8 (by decide)) (ok_trunc .i64 .i8 (by decide))) <|
  .cons (.un (by decide) (shape_trunc .i64 .i16 (by decide)) (ok_trunc .i64 .i16 (by decide))) <|
  .cons (.un (by decide) (shape_trunc .i64 .i32 (by decide)) (ok_trunc .i64 .i32 (by decide))) <|
  .cons (.un (by decide) (shape_sext .i64 .usize (by decide)) ok_same64) <|
  .cons (.un (by decide) (shape_trunc .usize .i8 (by decide)) (ok_trunc .usize .i8 (by decide))) <|
  .cons (.un (by decide) (shape_trunc .usize .i16 (by decide)) (ok_trunc .usize .i16 (by decide))) <|
  .cons (.un (by decide) (shape_trunc .usize .i32 (by decide)) (ok_trunc .usize .i32 (by decide))) <|
  .cons (.un (by decide) (shape_sext .usize .i64 (by decide)) ok_same64) <|
  .nil

theorem signedTables : Tables signedPrims signedFaps :=
  ((((int8Tables.append int16Tables).append int32Tables).append int64Tables).append isizeTables).append convTables

/-- **Signed agreement.** A name is signed for ingest exactly when it is for the LCNF semantics, and then
    the instruction computes what Lean's function of that name gives. -/
theorem signed_lookup (f : Lean.Name) :
    (matchSignedPrimOp? f = none ∧ ∀ args, lcnfSignedFap f args = none) ∨
    ∃ p, matchSignedPrimOp? f = some p ∧ EntryOK p (lcnfSignedFap f) := by
  rcases Tables.lookup f signedTables with ⟨h1, h2⟩ | ⟨p, g, h1, h2, h⟩
  · exact .inl ⟨h1, fun args => by rw [lcnfSignedFap, h2]; rfl⟩
  · exact .inr ⟨p, h1, by rw [show lcnfSignedFap f = g from funext fun args => by rw [lcnfSignedFap, h2]; rfl]; exact h⟩

/-- Mutant: the unsigned comparison gives another answer than `Int32.decLt` at `-1 < 0`. -/
theorem signed_not_ult :
    (evalPrimOp (.ult .i32) [.word .i32 0xFFFFFFFF#64, .word .i32 0#64] {}).bind
        (fun c => evalPrimOp (.zext .i1 .i8) [c] {})
      ≠ lcnfSignedFap ``Int32.decLt [.word .i32 0xFFFFFFFF#64, .word .i32 0#64] := by
  decide

/-- Mutant: the logical shift gives another answer than `Int8.shiftRight` on a negative value. -/
theorem signed_not_lshr :
    evalPrimOp (.lshr .i8) [.word .i8 0x80#64, .word .i8 1#64] {}
      ≠ lcnfSignedFap ``Int8.shiftRight [.word .i8 0x80#64, .word .i8 1#64] := by
  decide

/-- Mutant: zero extension gives another answer than `Int32.toInt64` on a negative value. -/
theorem signed_not_zext :
    evalPrimOp (.zext .i32 .i64) [.word .i32 0xFFFFFFFF#64] {}
      ≠ lcnfSignedFap ``Int32.toInt64 [.word .i32 0xFFFFFFFF#64] := by
  decide

end LeanNative.Proofs.Ingest.PrimAgree
