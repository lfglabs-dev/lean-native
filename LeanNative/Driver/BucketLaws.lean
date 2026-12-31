/-! # The theorems behind `Driver.BucketTable`

They need nothing but Lean's `Init`, so that `Driver.Carried` can take them into the environment of any program. No law is asked of
the step, and nothing of the state. -/

universe u v
namespace LeanNative.Driver.BucketLaws

/-- What a pass over `0 … n-1` that changes one entry per step leaves at place `b`. -/
theorem nat_get {σ : Type u} (n : Nat) (idx : (i : Nat) → i < n → Nat) (step : (i : Nat) → i < n → σ → σ) (t : Array σ) :
    ∃ hs : (n.fold (fun i hi t => t.modify (idx i hi) (step i hi)) t).size = t.size, ∀ b (hb : b < t.size),
      (n.fold (fun i hi t => t.modify (idx i hi) (step i hi)) t)[b]'(hs ▸ hb) =
        n.fold (fun i hi s => if idx i hi = b then step i hi s else s) t[b] := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    have ⟨hs, hg⟩ := ih (fun i hi => idx i (Nat.lt_succ_of_lt hi)) (fun i hi => step i (Nat.lt_succ_of_lt hi))
    refine ⟨by simp only [Nat.fold_succ, Array.size_modify, hs], fun b hb => ?_⟩
    simp only [Nat.fold_succ, Array.getElem_modify, hg b hb]

theorem list_get {α : Type v} {σ : Type u} (l : List α) (idx : α → Nat) (step : α → σ → σ) (t : Array σ) :
    ∃ hs : (l.foldl (fun t x => t.modify (idx x) (step x)) t).size = t.size, ∀ b (hb : b < t.size),
      (l.foldl (fun t x => t.modify (idx x) (step x)) t)[b]'(hs ▸ hb) =
        l.foldl (fun s x => if idx x = b then step x s else s) t[b] := by
  induction l generalizing t with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons x l ih =>
    have ⟨hs, hg⟩ := ih (t.modify (idx x) (step x))
    refine ⟨by simp only [List.foldl_cons, hs, Array.size_modify], fun b hb => ?_⟩
    simp only [List.foldl_cons, hg b (by simpa using hb), Array.getElem_modify]

/-- One table instead of one pass per bucket, over numbers. `test` is the test of the program. -/
theorem nat {σ : Type u} (n m : Nat) (test : (i : Nat) → i < n → Nat → Prop) [∀ i hi b, Decidable (test i hi b)]
    (idx : (i : Nat) → i < n → Nat) (step : (i : Nat) → i < n → σ → σ) (init : Nat → σ)
    (h : ∀ i hi b, b < m → (test i hi b ↔ idx i hi = b)) :
    (Array.range m).map (fun b => n.fold (fun i hi s => if test i hi b then step i hi s else s) (init b)) =
      n.fold (fun i hi t => t.modify (idx i hi) (step i hi)) ((Array.range m).map init) := by
  have ⟨hs, hg⟩ := nat_get n idx step ((Array.range m).map init)
  apply Array.ext
  · rw [hs]; simp
  · intro b h1 h2
    have hb : b < m := by simpa using h1
    rw [hg b (by simpa using hb)]
    simp only [Array.getElem_map, Array.getElem_range, h _ _ b hb]

theorem list {α : Type v} {σ : Type u} (m : Nat) (l : List α) (test : α → Nat → Prop) [∀ x b, Decidable (test x b)]
    (idx : α → Nat) (step : α → σ → σ) (init : Nat → σ) (h : ∀ x b, b < m → (test x b ↔ idx x = b)) :
    (Array.range m).map (fun b => l.foldl (fun s x => if test x b then step x s else s) (init b)) =
      l.foldl (fun t x => t.modify (idx x) (step x)) ((Array.range m).map init) := by
  have ⟨hs, hg⟩ := list_get l idx step ((Array.range m).map init)
  apply Array.ext
  · rw [hs]; simp
  · intro b h1 h2
    have hb : b < m := by simpa using h1
    rw [hg b (by simpa using hb)]
    simp only [Array.getElem_map, Array.getElem_range, h _ b hb]

theorem array {α : Type v} {σ : Type u} (m : Nat) (a : Array α) (test : α → Nat → Prop) [∀ x b, Decidable (test x b)]
    (idx : α → Nat) (step : α → σ → σ) (init : Nat → σ) (h : ∀ x b, b < m → (test x b ↔ idx x = b)) :
    (Array.range m).map (fun b => a.foldl (fun s x => if test x b then step x s else s) (init b)) =
      a.foldl (fun t x => t.modify (idx x) (step x)) ((Array.range m).map init) := by
  simp only [← Array.foldl_toList]
  exact list m a.toList test idx step init h

/-- The other ways to write the outer loop. -/
theorem ofFn {σ : Type u} (m : Nat) (f : Nat → σ) : Array.ofFn (n := m) (fun b => f b.val) = (Array.range m).map f := by
  apply Array.ext <;> simp
/-- The table before the first element. This and `listed` have names of their own because `Silent` does not count their loops: together they
stand for the loop over the buckets. -/
def started {σ : Type u} (m : Nat) (start : Nat → σ) : Array σ := (Array.range m).map start
/-- The list of a finished table, for a program that makes a list. -/
def listed {σ : Type u} (table : Array σ) : List σ := table.toList
theorem list_range {σ : Type u} (m : Nat) (f : Nat → σ) : (List.range m).map f = listed ((Array.range m).map f) := by simp [listed]

/-- A key that is equal to the number of the bucket, as a number of `w` bits. -/
theorem uint8 (x : UInt8) (b m : Nat) (hm : m ≤ 256) (h : b < m) : x = b.toUInt8 ↔ x.toNat = b := by
  rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem uint16 (x : UInt16) (b m : Nat) (hm : m ≤ 65536) (h : b < m) : x = b.toUInt16 ↔ x.toNat = b := by
  rw [← UInt16.toNat_inj, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem uint32 (x : UInt32) (b m : Nat) (hm : m ≤ 4294967296) (h : b < m) : x = b.toUInt32 ↔ x.toNat = b := by
  rw [← UInt32.toNat_inj, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem uint64 (x : UInt64) (b m : Nat) (hm : m ≤ 18446744073709551616) (h : b < m) : x = b.toUInt64 ↔ x.toNat = b := by
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
end LeanNative.Driver.BucketLaws
