import LeanNative.Proofs.Lowering.ObjDec

/-!
# Track B (object lowering 7/n): what `rcDec` keeps

`rcDec x n` on an obj variable lowers to `n` copies of `call void @lean_native_rt_dec(ptr x)`. The `dec` clause
of `ShimOwn` has side conditions (`RcBound h`, `h.cells.length ≤ decFuel`) that must hold again before every
copy. `heapRcDec_length_le` gives the length bound (decrements never add cells). The simulation of the copies is
`rcDecS_instrs_sim` (`ObjRcEnv.lean`).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Proofs.Lowering.RcSplit LeanNative.Proofs.Passes.HeapRename

/-- Decrement runs never add cells (given distinct keys, which they also preserve). -/
theorem heapRcDec_length_le (N f : Nat) :
    (∀ h v n r, heapRcDecAux f h v n = some r → KeysNodup h ∧ h.cells.length ≤ N →
      KeysNodup r ∧ r.cells.length ≤ N) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → KeysNodup h ∧ h.cells.length ≤ N →
      KeysNodup r ∧ r.cells.length ≤ N) :=
  heapRcDec_preserves (fun h => KeysNodup h ∧ h.cells.length ≤ N)
    (fun h b o o' hb ⟨hk, hN⟩ => by
      refine ⟨?_, by rw [length_writeCell_live hk hb]; exact hN⟩
      unfold KeysNodup at hk ⊢
      simp only [Heap.writeCell, List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp [List.mem_map, List.mem_filter]
      · exact (List.filter_sublist.map Prod.fst).nodup hk)
    (fun h b o _ ⟨hk, hN⟩ => by
      refine ⟨?_, Nat.le_trans (List.length_filter_le _ _) hN⟩
      unfold KeysNodup at hk ⊢
      exact (List.filter_sublist.map Prod.fst).nodup hk) f

/-- One `call void @lean_native_rt_dec(ptr x)`. -/
abbrev decCall (op : Operand) (cc : CallingConv) : LLVMInstr :=
  .call none .void "lean_native_rt_dec" [(.ptr 0, op)] cc

end LeanNative.Proofs.Lowering.ObjRel
