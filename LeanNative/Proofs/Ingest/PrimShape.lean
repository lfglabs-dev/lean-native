import LeanNative.Semantics.HeapAndPrim

/-!
# Shapes of the word cases of `evalPrimOp` (`LeanNative.Proofs.Ingest.PrimShape`)

What `evalPrimOp` computes for each word instruction ingest emits, as one function of the argument
list. Shared by the unsigned (`PrimAgree`) and the signed (`SignedAgree`) agreement proofs.
-/

namespace LeanNative.Proofs.Ingest.PrimAgree

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-- Shape of a binary `evalPrimOp` case: two words of type `s`, result of type `r`. -/
def wBin (s r : ScalarTy) (g : BitVec 64 → BitVec 64 → BitVec 64) : List Val → Option Val
  | [.word s1 a, .word s2 b] => if s == s1 && s == s2 then some (.word r (g a b)) else none
  | _ => none

/-- Shape of a unary `evalPrimOp` case: one word of type `s`, result of type `r`. -/
def wUn (s r : ScalarTy) (g : BitVec 64 → BitVec 64) : List Val → Option Val
  | [.word s1 a] => if s == s1 then some (.word r (g a)) else none
  | _ => none

theorem clamp_toNat (s : ScalarTy) (x : BitVec 64) : (s.clamp x).toNat = x.toNat % 2 ^ s.bits := by
  cases s <;> simp only [ScalarTy.clamp, ScalarTy.mask64, ScalarTy.bits, BitVec.toNat_and]
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 16
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 64
  · exact Nat.and_two_pow_sub_one_eq_mod x.toNat 64

theorem shiftMask_toNat (s : ScalarTy) (b : BitVec 64) :
    (b &&& s.shiftMask64).toNat = b.toNat % s.bits := by
  cases s <;> simp only [ScalarTy.shiftMask64, ScalarTy.bits, BitVec.toNat_and]
  · simp [Nat.mod_one]
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 3
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 4
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  · exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

theorem toUInt8_toBitVec (c : Bool) :
    (Bool.toUInt8 c).toBitVec.setWidth 64 = (if c = true then 1#64 else 0#64) := by
  cases c <;> rfl

/-- `zext i1 i8` of a comparison bit is the same `0`/`1` byte. -/
theorem zext_cmpBit (c : Bool) (h : Heap) :
    evalPrimOp (.zext .i1 .i8) [.word .i1 (if c = true then 1#64 else 0#64)] h
      = some (.word .i8 (if c = true then 1#64 else 0#64)) := by
  cases c <;> rfl

/-! ## Shapes of the `evalPrimOp` cases used by ingest -/

theorem shape_add (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.add s) args h = wBin s s (fun a b => s.clamp (a + b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_sub (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.sub s) args h = wBin s s (fun a b => s.clamp (a - b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_mul (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.mul s) args h = wBin s s (fun a b => s.clamp (a * b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_band (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.band s) args h = wBin s s (fun a b => s.clamp (a &&& b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_bor (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.bor s) args h = wBin s s (fun a b => s.clamp (a ||| b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_bxor (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.bxor s) args h = wBin s s (fun a b => s.clamp (a ^^^ b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_udiv (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.udiv s) args h = wBin s s (fun a b => if s.clamp b == 0#64 then 0#64 else s.clamp (s.clamp a / s.clamp b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_urem (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.urem s) args h = wBin s s (fun a b => if s.clamp b == 0#64 then s.clamp a else s.clamp (s.clamp a % s.clamp b)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_shl (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.shl s) args h = wBin s s (fun a b => s.clamp ((s.clamp a) <<< (b &&& s.shiftMask64))) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_lshr (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.lshr s) args h = wBin s s (fun a b => s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64))) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl

theorem shape_not (s : ScalarTy) (args : List Val) (h : Heap) :
    evalPrimOp (.not s) args h = wUn s s (fun a => s.clamp (~~~a)) args := by
  rcases args with _ | ⟨v1, _ | ⟨v2, rest⟩⟩ <;> (try cases v1) <;> rfl

theorem wBin_zext (s : ScalarTy) (c : BitVec 64 → BitVec 64 → Bool) (args : List Val) (h : Heap) :
    (wBin s .i1 (fun a b => if c a b = true then 1#64 else 0#64) args).bind
        (fun v => evalPrimOp (.zext .i1 .i8) [v] h)
      = wBin s .i8 (fun a b => if c a b = true then 1#64 else 0#64) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨⟨s2, b⟩ | n2 | p2 | _, _ | ⟨v3, rest⟩⟩⟩ <;> try rfl
  simp only [wBin]
  split
  · exact zext_cmpBit (c a b) h
  · rfl

theorem shape_eq (s : ScalarTy) (args : List Val) (h : Heap) :
    (evalPrimOp (.eq s) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = wBin s .i8 (fun a b => if (s.clamp a == s.clamp b) = true then 1#64 else 0#64) args := by
  have hraw : evalPrimOp (.eq s) args h = wBin s .i1 (fun a b => if (s.clamp a == s.clamp b) = true then 1#64 else 0#64) args := by
    rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl
  rw [hraw]
  exact wBin_zext s _ args h

theorem shape_ult (s : ScalarTy) (args : List Val) (h : Heap) :
    (evalPrimOp (.ult s) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = wBin s .i8 (fun a b => if (s.clamp a).ult (s.clamp b) = true then 1#64 else 0#64) args := by
  have hraw : evalPrimOp (.ult s) args h = wBin s .i1 (fun a b => if (s.clamp a).ult (s.clamp b) = true then 1#64 else 0#64) args := by
    rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl
  rw [hraw]
  exact wBin_zext s _ args h

theorem shape_ule (s : ScalarTy) (args : List Val) (h : Heap) :
    (evalPrimOp (.ule s) args h).bind (fun c => evalPrimOp (.zext .i1 .i8) [c] h)
      = wBin s .i8 (fun a b => if (s.clamp a).ule (s.clamp b) = true then 1#64 else 0#64) args := by
  have hraw : evalPrimOp (.ule s) args h = wBin s .i1 (fun a b => if (s.clamp a).ule (s.clamp b) = true then 1#64 else 0#64) args := by
    rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> (try cases v1) <;> (try cases v2) <;> rfl
  rw [hraw]
  exact wBin_zext s _ args h

theorem shape_trunc_i32_i8 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i32 .i8) args h = wUn .i32 .i8 (fun a => ScalarTy.i8.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_trunc_i32_i16 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i32 .i16) args h = wUn .i32 .i16 (fun a => ScalarTy.i16.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_trunc_i64_i16 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i16) args h = wUn .i64 .i16 (fun a => ScalarTy.i16.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_trunc_i64_i32 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i32) args h = wUn .i64 .i32 (fun a => ScalarTy.i32.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_trunc_i64_i8 (args : List Val) (h : Heap) :
    evalPrimOp (.trunc .i64 .i8) args h = wUn .i64 .i8 (fun a => ScalarTy.i8.clamp a) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_i16_i64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i16 .i64) args h = wUn .i16 .i64 (fun a => ScalarTy.i64.clamp (ScalarTy.i16.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_i32_i64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i32 .i64) args h = wUn .i32 .i64 (fun a => ScalarTy.i64.clamp (ScalarTy.i32.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_i64_usize (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i64 .usize) args h = wUn .i64 .usize (fun a => ScalarTy.usize.clamp (ScalarTy.i64.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_i8_i64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .i8 .i64) args h = wUn .i8 .i64 (fun a => ScalarTy.i64.clamp (ScalarTy.i8.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem shape_zext_usize_i64 (args : List Val) (h : Heap) :
    evalPrimOp (.zext .usize .i64) args h = wUn .usize .i64 (fun a => ScalarTy.i64.clamp (ScalarTy.usize.clamp a)) args := by
  rcases args with _ | ⟨⟨s1, a⟩ | n1 | p1 | _, _ | ⟨v2, rest⟩⟩ <;> (try cases s1) <;> rfl

theorem clamp_sw (s : ScalarTy) (x : BitVec 64) : s.clamp x = (x.setWidth s.bits).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [clamp_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (ScalarTy.bits_le_64 s)))).symm

end LeanNative.Proofs.Ingest.PrimAgree
