import Rules.Words

/-! # Small vectors: what is left of the lanes that a mask keeps -/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop

/-! ## Four lanes -/

theorem four {α : Type} (v : Vector α 4) : v = #v[v[0], v[1], v[2], v[3]] := by
  ext i h
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem pack_four (m : Vector (BitVec 1) 4) (v : Vector (BitVec 32) 4) :
    ∃ z, (pack m v).toList = keptLanes m v ++ List.replicate z 0 := by
  refine ⟨4 - (keptLanes m v).length, ?_⟩
  have h : (keptLanes m v).length ≤ 4 := by
    simpa [keptLanes] using List.length_filterMap_le (fun i : Fin 4 => if m[i] == 1#1 then some v[i] else none) (List.finRange 4)
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [pack, Vector.getElem_toList, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem_append]
    split
    · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
    · rename_i h; rw [List.getElem?_eq_none (by omega)]; simp

theorem keptLanes_four (p : BitVec 32 → Bool) (v : Vector (BitVec 32) 4) (m : Vector (BitVec 1) 4)
    (h : ∀ i (hi : i < 4), m[i] = BitVec.ofBool (p v[i])) :
    keptLanes m v = [v[0], v[1], v[2], v[3]].filter p := by
  have e : ∀ b, (BitVec.ofBool b == 1#1) = b := by decide
  have g : ∀ l : List (Fin 4), l.filterMap (fun i => if m[i] == 1#1 then some v[i] else none) =
      (l.map fun i => v[i]).filter p := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      have := h i i.2
      rw [List.filterMap_cons, ih, List.map_cons, List.filter_cons, show m[i] = BitVec.ofBool (p v[i]) from this, e]
      cases p v[i] <;> rfl
  exact g _

end Entry
