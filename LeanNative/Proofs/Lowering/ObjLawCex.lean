import LeanNative.Proofs.Lowering.ObjWitness

/-!
# Track B: runtime laws that were too strong

`strictRt` is `rtOracleC` with the asserts of `<lean/lean.h>` (Lean 4.37.1) put back: a call that the C function
does not accept has no result (`none` is undefined behaviour). For each repaired law this file shows that
`strictRt` satisfies the law as it is stated now, and that it refutes the law as it was stated before.

* `lean_alloc_ctor` accepts tag ≤ 243, at most 255 fields and at most 1023 scalar bytes, and needs memory.
  `FreeAllocLaw` promised a cell for every count and every size.
* `lean_ctor_set` needs a constructor with more than `i` fields; the scalar setters need an offset past the
  fields, and store through a typed pointer, so the address is aligned. `FreeCSetLaw` and `FreeSSetLaw` promised a
  write for every pointer. The size of the block is not in the header, so `strictRt` does not check it.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.RcSplit

/-- The number of object fields of the constructor at `p`, if the bytes there are one. -/
def ctorAt (σ : ByteMem) (p : BitVec 64) : Option Nat :=
  match decode8 (σ.readBytesAt p.toNat 8) with
  | some w => if 0 < p.toNat ∧ p.toNat % 8 = 0 ∧ hdrTag w < 244 then some (hdrOther w) else none
  | none => none

/-- `rtOracleC` with the asserts of `<lean/lean.h>`. -/
def strictRt : Oracle := fun f args σ =>
  if f = "lean_native_rt_alloc_ctor" then
    match args with
    | [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] =>
      if tag.toNat < 244 ∧ k.toNat < 256 ∧ sz.toNat < 1024 ∧
          σ.nextAlloc + (16 + 8 * k.toNat + sz.toNat) < 2 ^ 63 then rtOracleC f args σ else none
    | _ => none
  else if f = "lean_native_rt_ctor_set" then
    match args with
    | [.ptr p, .bits .i32 i, .ptr _] =>
      match ctorAt σ p with
      | some k => if i.toNat < k then rtOracleC f args σ else none
      | none => none
    | _ => none
  else match scSet? f with
    | some (_, width) =>
      match args with
      | [.ptr p, .bits .i32 off, .bits _ _] =>
        match ctorAt σ p with
        | some k => if 8 * k ≤ off.toNat ∧ off.toNat % width = 0 then rtOracleC f args σ else none
        | none => none
      | _ => none
    | none => rtOracleC f args σ

theorem heapMemS_empty (φ : AddrMap) (σ : ByteMem) : HeapMemS φ {} σ := by
  have hn : ∀ a, ({} : Heap).lookup? a = none := fun a => rfl
  refine ⟨⟨fun a o h => ?_, fun a b oa ob h => ?_, fun a o h => ?_, fun a o h => ?_⟩, fun a o h => ?_,
    fun a b oa ob h => ?_⟩ <;> simp [hn] at h

/-! ## `alloc_ctor` -/

theorem strictRt_shimAllocS : ShimAllocS strictRt modelAlloc := by
  intro φ h σ tag k sz n H hroom ht hk hsz
  obtain ⟨σ', a, ho, rest⟩ := rtOracleC_all.2.2.1 φ h σ tag k sz n H hroom ht hk hsz
  have hr : σ.nextAlloc + (16 + 8 * k.toNat + sz.toNat) < 2 ^ 63 := by unfold modelAlloc at hroom; omega
  refine ⟨σ', a, ?_, rest⟩
  simp only [strictRt, ite_true]
  rw [if_pos ⟨ht, hk, hsz, hr⟩]
  exact ho

/-- The success part of `ShimAlloc` and `ShimAllocS` before the repair (both had these premises, or weaker ones). -/
def FreeAllocLaw (oracle : Oracle) : Prop :=
  ∀ φ h σ (tag k sz : BitVec 32), HeapMemS φ h σ → tag.toNat < 2 ^ 8 →
    σ.nextAlloc + 16 + 8 * k.toNat + sz.toNat < 2 ^ 63 →
    ∃ σ' a, oracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ =
        some { dst := some (.ptr (BitVec.ofNat 64 a)), mem := σ' }

/-- 256 fields: the header has 8 bits for the count, and `lean_alloc_ctor` asserts `num_objs ≤ 255`. -/
theorem strictRt_not_freeAlloc : ¬ FreeAllocLaw strictRt := by
  intro H
  obtain ⟨σ', a, h⟩ := H (fun _ => 0) {} .empty 0#32 256#32 0#32 (heapMemS_empty _ _) (by decide) (by decide)
  simp [strictRt] at h

/-! ## `ctor_set` and the scalar setters -/

theorem ctorAt_block {R : AllocState} {B : Blocks} {n k sz : Nat} {σ : ByteMem} {p : BitVec 64}
    (H : CtorBlock R B n p.toNat k sz σ) : ctorAt σ p = some k := by
  obtain ⟨-, -, hpos, h8, -, rc, tag, mid, ht, hk, hh⟩ := H
  have ht' : tag % 2 ^ 8 = tag := by omega
  have hk' : k % 2 ^ 8 = k := by omega
  simp only [ctorAt, hh, decode8_bytes8, hdrTag_hdrWord, hdrOther_hdrWord, ht', hk']
  rw [if_pos ⟨hpos, h8, ht⟩]

theorem strictRt_shimCSet : ShimCSet strictRt modelAlloc := by
  intro σ B n k sz p q i hb hi hsz
  obtain ⟨σ', ho, rest⟩ := rtOracleC_all.2.2.2.1 σ B n k sz p q i hb hi hsz
  refine ⟨σ', ?_, rest⟩
  have hk : k < 256 := by obtain ⟨-, -, -, -, -, _, _, _, -, hk, -⟩ := hb; exact hk
  have hit : @BitVec.toNat IntWidth.i32.bits (BitVec.ofNat 32 i) = i := by
    show (BitVec.ofNat 32 i).toNat = i
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [← ho]
  simp only [strictRt, ctorAt_block hb, hit, hi, ite_true]
  rfl

theorem strictRt_shimSSet : ShimSSet strictRt modelAlloc := by
  intro σ B n k sz p off s sym w v hsh hb hoff hk hal hsz
  obtain ⟨σ', ho, rest⟩ := rtOracleC_all.2.2.2.2.2.1 σ B n k sz p off s sym w v hsh hb hoff hk hal hsz
  refine ⟨σ', ?_, rest⟩
  have hot : @BitVec.toNat IntWidth.i32.bits (BitVec.ofNat 32 off) = off := by
    show (BitVec.ofNat 32 off).toNat = off
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have h1 : sym ≠ "lean_native_rt_alloc_ctor" ∧ sym ≠ "lean_native_rt_ctor_set" := by
    cases s <;> simp [ctorSetScalarShim?] at hsh <;> obtain ⟨rfl, -⟩ := hsh <;> decide
  rw [← ho]
  simp only [strictRt, if_neg h1.1, if_neg h1.2, (set_info hsh).1, ctorAt_block hb, hot]
  rw [if_pos ⟨hk, hal⟩]

/-- The success part of `ShimCSet` before the repair. -/
def FreeCSetLaw (oracle : Oracle) : Prop :=
  ∀ σ (p q : BitVec 64) (i : Nat), i < 2 ^ 31 →
    ∃ σ', oracle "lean_native_rt_ctor_set" [.ptr p, .bits .i32 (BitVec.ofNat 32 i), .ptr q] σ =
        some { dst := none, mem := σ' }

/-- The success part of `ShimSSet` before the repair. -/
def FreeSSetLaw (oracle : Oracle) : Prop :=
  ∀ σ (p : BitVec 64) off s sym w (v : BitVec w.bits), ctorSetScalarShim? s = some (sym, w) → off < 2 ^ 31 →
    ∃ σ', oracle sym [.ptr p, .bits .i32 (BitVec.ofNat 32 off), .bits w v] σ = some { dst := none, mem := σ' }

/-- A field write through the null pointer. -/
theorem strictRt_not_freeCSet : ¬ FreeCSetLaw strictRt := by
  intro H
  obtain ⟨σ', h⟩ := H .empty 0#64 0#64 0 (by decide)
  have hc : ctorAt .empty 0#64 = none := by decide
  simp [strictRt, hc] at h

/-- A scalar write through the null pointer. -/
theorem strictRt_not_freeSSet : ¬ FreeSSetLaw strictRt := by
  intro H
  obtain ⟨σ', h⟩ := H .empty 0#64 0 .i8 _ .i8 0#8 rfl (by decide)
  have hc : ctorAt .empty 0#64 = none := by decide
  simp [strictRt, scSet?, hc] at h

end LeanNative.Proofs.Lowering.ObjRel
