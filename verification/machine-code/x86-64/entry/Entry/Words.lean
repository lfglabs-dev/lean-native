import Rules.Words

/-! # Small vectors: what is left of the lanes that a mask keeps -/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop

/-! ## Lanes -/

theorem pack_lanes {n : Nat} (m : Vector (BitVec 1) n) (v : Vector (BitVec 32) n) :
    ∃ z, (pack m v).toList = keptLanes m v ++ List.replicate z 0 := by
  refine ⟨n - (keptLanes m v).length, ?_⟩
  have h : (keptLanes m v).length ≤ n := by
    simpa [keptLanes] using List.length_filterMap_le (fun i : Fin n => if m[i] == 1#1 then some v[i] else none) (List.finRange n)
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [pack, Vector.getElem_toList, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem_append]
    split
    · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
    · rename_i h; rw [List.getElem?_eq_none (by omega)]; simp

theorem keptLanes_filter {n : Nat} (p : BitVec 32 → Bool) (f : Fin n → BitVec 32) :
    keptLanes (Vector.ofFn fun i => BitVec.ofBool (p (f i))) (Vector.ofFn f) = ((List.finRange n).map f).filter p := by
  have e : ∀ b, (BitVec.ofBool b == 1#1) = b := by decide
  unfold keptLanes
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons, ih, List.map_cons, List.filter_cons]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, e]
    cases p (f i) <;> rfl

end Entry
