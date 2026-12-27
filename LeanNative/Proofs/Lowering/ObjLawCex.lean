import LeanNative.Proofs.Lowering.ObjWitness

/-!
# Track B: runtime laws that were too strong

`strictRt` is `rtOracleC` with the asserts of `<lean/lean.h>` (Lean 4.37.1) put back: a call that the C function
does not accept has no result (`none` is undefined behaviour). For each repaired law this file shows that
`strictRt` satisfies the law as it is stated now, and that it refutes the law as it was stated before.

* `lean_alloc_ctor` accepts tag ≤ 243, at most 255 fields and at most 1023 scalar bytes, and needs memory.
  `FreeAllocLaw` promised a cell for every count and every size.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.RcSplit

/-- `rtOracleC` with the asserts of `<lean/lean.h>`. -/
def strictRt : Oracle := fun f args σ =>
  if f = "lean_native_rt_alloc_ctor" then
    match args with
    | [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] =>
      if tag.toNat < 244 ∧ k.toNat < 256 ∧ sz.toNat < 1024 ∧
          σ.nextAlloc + (16 + 8 * k.toNat + sz.toNat) < 2 ^ 63 then rtOracleC f args σ else none
    | _ => none
  else rtOracleC f args σ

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

end LeanNative.Proofs.Lowering.ObjRel
