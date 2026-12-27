import LeanNative.Proofs.Lowering.ObjScalar

/-!
# Track B (object lowering 5/n): the `ctor_get` clause (`projObj`)

`LLVMLower` lowers `projObj idx` to `lean_native_rt_ctor_get(x, idx)` when `idx < 2^31`. The heap step is
`(h.lookup? a).bind (·.objs[idx]?)`: it reads the field and changes neither rc nor memory. `ShimProj`
states this up to `HeapMemS` / `ValRel`, for a cell that is live for the allocator. `rtOracle` reads the word at `φ a + 8 + 8·idx` and satisfies it
(`rtOracle_shimProj`).

`ShimProj` is kept separate from `ShimOwn`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Proofs.Lowering.RcSplit

/-- **`ShimProj oracle R`**: `lean_native_rt_ctor_get x i` returns field `i` of the cell `x` points to,
related by `ValRel`, and leaves memory unchanged. The cell is live for the allocator (`R`): the C getter
loads from it, and a load from an address the allocator never handed out may crash. -/
def ShimProj (oracle : Oracle) (R : AllocState) : Prop :=
  ∀ φ h σ n a o lv i v, HeapMemS φ h σ → R σ (blocksOf φ h) n → ValRel φ (.ptr a) lv →
    h.lookup? a = some o → o.objs[i]? = some v → i < 2 ^ 31 →
    ∃ lv', oracle "lean_native_rt_ctor_get" [lv, .bits .i32 (BitVec.ofNat 32 i)] σ =
        some { dst := some lv', mem := σ } ∧ ValRel φ v lv'

theorem rtOracle_ctor_get_eq (σ : ByteMem) (p : BitVec 64) (i : BitVec 32) :
    rtOracle "lean_native_rt_ctor_get" [.ptr p, .bits .i32 i] σ =
      (decode8 (σ.readBytesAt (p.toNat + 8 + 8 * i.toNat) 8)).map
        fun w => { dst := some (.ptr w), mem := σ } := by
  simp [rtOracle]; rfl

/-- **`rtOracle` satisfies `ShimProj`.** -/
theorem rtOracle_shimProj : ShimProj rtOracle modelAlloc := by
  intro φ h σ _ a o lv i v ⟨H, _⟩ _ hv hl hi hi31
  obtain ⟨p, rfl, rfl⟩ := hv
  obtain ⟨ht, -⟩ := toNat_ptr H hl
  have hit : (BitVec.ofNat 32 i).toNat = i := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  obtain ⟨q, hq, hr⟩ := heapMem_field H hl hi
  refine ⟨.ptr q, ?_, q, hq, rfl⟩
  rw [rtOracle_ctor_get_eq, ht, hit, hr, decode8_bytes8]
  rfl

/-- One `call void @lean_native_rt_inc(ptr x)`, where `x` names no function in the module. -/
abbrev incCall (op : Operand) (cc : CallingConv) : LLVMInstr :=
  .call none .void "lean_native_rt_inc" [(.ptr 0, op)] cc

end LeanNative.Proofs.Lowering.ObjRel
