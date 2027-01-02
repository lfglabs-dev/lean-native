/-! # The theorems behind `Driver.SortedSearch`

Pure-kernel `Init`-only laws turning `O(n)` monotone threshold linear scans (`firstGE` / `lowerBound` / `upperBound`)
into `O(log n)` non-recursive `Nat.fold` binary search whenever an in-scope proof witnesses adjacent sortedness
(`∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]`).
Every runtime function uses only `Nat.fold` and dependent in-bounds indexing, with zero recursion and zero custom
runtime inductive types. -/

universe u
namespace LeanNative.Driver.SortedSearchLaws

/-- Linear `Nat.fold` reference specification of the first index `i < n` where `P (elem i hi) = true`, or `n` if none exists. -/
def slowFirst {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool) : Nat :=
  n.fold (fun i hi best => if best == n && P (elem i hi) then i else best) n

/-- Relational specification uniquely characterizing the first index `< n` satisfying `P`. -/
def IsFirst {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool) (r : Nat) : Prop :=
  r ≤ n ∧
  (∀ k, k < r → (hkn : k < n) → P (elem k hkn) = false) ∧
  (∀ (hr : r < n), P (elem r hr) = true)

theorem isFirst_unique {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool)
    {r1 r2 : Nat} (h1 : IsFirst n elem P r1) (h2 : IsFirst n elem P r2) : r1 = r2 := by
  by_cases hlt1 : r1 < r2
  · have hr1 : r1 < n := Nat.lt_of_lt_of_le hlt1 h2.1
    have ht := h1.2.2 hr1
    have hf := h2.2.1 r1 hlt1 hr1
    rw [ht] at hf; cases hf
  · by_cases hlt2 : r2 < r1
    · have hr2 : r2 < n := Nat.lt_of_lt_of_le hlt2 h1.1
      have ht := h2.2.2 hr2
      have hf := h1.2.1 r2 hlt2 hr2
      rw [ht] at hf; cases hf
    · omega

theorem slowFirst_isFirst {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool) :
    IsFirst n elem P (slowFirst n elem P) := by
  unfold slowFirst
  have hpre : ∀ (m : Nat) (hm : m ≤ n),
      let bm := m.fold (fun i hi best =>
        if best == n && P (elem i (Nat.lt_of_lt_of_le hi hm)) then i else best) n
      (bm = n ∧ ∀ k (hkm : k < m), P (elem k (Nat.lt_of_lt_of_le hkm hm)) = false) ∨
      (∃ (hbm : bm < m), P (elem bm (Nat.lt_of_lt_of_le hbm hm)) = true ∧
        ∀ k, k < bm → (hkn : k < n) → P (elem k hkn) = false) := by
    intro m hm
    induction m with
    | zero =>
      left
      refine ⟨rfl, ?_⟩
      intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ m ih =>
      rw [Nat.fold_succ]
      rcases ih (Nat.le_of_succ_le hm) with ⟨hbn, hallF⟩ | ⟨hbmLt, hbmT, hallF⟩
      · dsimp only
        rw [hbn]
        simp only [beq_self_eq_true, Bool.true_and]
        cases hp : P (elem m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          left
          refine ⟨trivial, ?_⟩
          intro k hkm1
          rcases Nat.lt_succ_iff_lt_or_eq.mp hkm1 with hlt | rfl
          · exact hallF k hlt
          · exact hp
        · simp only [↓reduceIte]
          right
          refine ⟨Nat.lt_succ_self m, hp, ?_⟩
          intro k hkm _
          exact hallF k hkm
      · have hne : (m.fold (fun i hi best =>
            if (best == n && P (elem i (Nat.lt_of_lt_of_le hi (Nat.le_of_succ_le hm)))) = true then i else best) n == n) = false :=
          beq_false_of_ne (by omega)
        simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        right
        exact ⟨Nat.lt_succ_of_lt hbmLt, hbmT, hallF⟩
  rcases hpre n (Nat.le_refl n) with ⟨hbn, hallF⟩ | ⟨hbmLt, hbmT, hallF⟩
  · refine ⟨by omega, ?_, ?_⟩
    · intro k _ hkn; exact hallF k hkn
    · intro hr; omega
  · refine ⟨Nat.le_of_lt hbmLt, hallF, ?_⟩
    intro _; exact hbmT

/-- Any recursive threshold scan `w` starting at `0` satisfies `IsFirst n elem P (w 0)`. -/
theorem worker_isFirst {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool)
    (w : Nat → Nat)
    (hw : ∀ i, w i = if h : i < n then (if P (elem i h) then i else w (i + 1)) else n) :
    IsFirst n elem P (w 0) := by
  have hsuff : ∀ (rem : Nat) (hrem : rem ≤ n),
      let i := n - rem
      i ≤ w i ∧ w i ≤ n ∧
      (∀ k, i ≤ k → k < w i → (hkn : k < n) → P (elem k hkn) = false) ∧
      (∀ (hwi : w i < n), P (elem (w i) hwi) = true) := by
    intro rem hrem
    induction rem with
    | zero =>
      dsimp only
      have h0 : n - 0 = n := Nat.sub_zero n
      rw [h0, hw n]
      have hnn : ¬ n < n := Nat.lt_irrefl n
      rw [dite_eq_right hnn]
      refine ⟨Nat.le_refl n, Nat.le_refl n, ?_, ?_⟩
      · intro k h1 h2 _; omega
      · intro hlt; exact absurd hlt hnn
    | succ rem ih =>
      dsimp only
      let i := n - (rem + 1)
      have hi : i < n := by omega
      have hip1 : i + 1 = n - rem := by omega
      have ⟨ihLo, ihHi, ihF, ihT⟩ := ih (Nat.le_of_succ_le hrem)
      change i ≤ w i ∧ w i ≤ n ∧ _ ∧ _
      rw [hw i, dite_eq_left hi]
      cases hp : P (elem i hi)
      · simp only [Bool.false_eq_true, ↓reduceIte, hip1]
        refine ⟨by omega, ihHi, ?_, ihT⟩
        intro k hik hkw hkn
        by_cases heq : k = i
        · subst heq; exact hp
        · exact ihF k (by omega) hkw hkn
      · simp only [↓reduceIte]
        refine ⟨Nat.le_refl i, Nat.le_of_lt hi, ?_, ?_⟩
        · intro k h1 h2 _; omega
        · intro _; exact hp
  have ⟨_, hHi, hF, hT⟩ := hsuff n (Nat.le_refl n)
  have hz : n - n = 0 := Nat.sub_self n
  rw [hz] at hHi hF hT
  refine ⟨hHi, ?_, hT⟩
  intro k hk hkn
  exact hF k (Nat.zero_le k) hk hkn

/-- Monotonicity of `i ↦ P (elem i hi)` across `[0, n)`. -/
def MonoElem {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool) : Prop :=
  ∀ i j (hi : i < n) (hj : j < n), i ≤ j → P (elem i hi) = true → P (elem j hj) = true

/-- One branch-clean binary search halving step on `[st.1, st.2)`. -/
def bsearchStep {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool)
    (st : Nat × Nat) : Nat × Nat :=
  let lo := st.1
  let hi := st.2
  if h : lo < hi ∧ hi ≤ n then
    let mid := lo + (hi - lo) / 2
    have hmid : mid < n := by have := h; omega
    if P (elem mid hmid) then (lo, mid) else (mid + 1, hi)
  else (lo, hi)

/-- `O(log n)` non-recursive binary search (`32` steps for `n < 2^32`, `62` steps up to `2^62`, exact `slowFirst` fallback beyond). -/
def fastFirst {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool) : Nat :=
  let steps := if n ≤ 4294967295 then 32 else 62
  let st := steps.fold (fun _ _ s => bsearchStep n elem P s) (0, n)
  if st.1 == st.2 then st.1 else slowFirst n elem P

def BSearchInv {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool) (st : Nat × Nat) : Prop :=
  st.1 ≤ st.2 ∧ st.2 ≤ n ∧
  (∀ k, k < st.1 → (hkn : k < n) → P (elem k hkn) = false) ∧
  (∀ (hhi : st.2 < n), P (elem st.2 hhi) = true)

theorem bsearchStep_preserves {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool)
    (hmono : MonoElem n elem P) (st : Nat × Nat) (hinv : BSearchInv n elem P st) :
    BSearchInv n elem P (bsearchStep n elem P st) := by
  unfold bsearchStep
  dsimp only
  by_cases hc : st.1 < st.2 ∧ st.2 ≤ n
  · rw [dite_eq_left hc]
    let mid := st.1 + (st.2 - st.1) / 2
    have hmid : mid < n := by omega
    cases hp : P (elem mid hmid)
    · change BSearchInv n elem P (if false = true then (st.1, mid) else (mid + 1, st.2))
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, hinv.2.1, ?_, hinv.2.2.2⟩
      intro k hk hkn
      cases hpk : P (elem k hkn)
      · rfl
      · have hkm : k ≤ mid := by omega
        have hmTrue := hmono k mid hkn hmid hkm hpk
        rw [hp] at hmTrue; cases hmTrue
    · change BSearchInv n elem P (if true = true then (st.1, mid) else (mid + 1, st.2))
      simp only [↓reduceIte]
      refine ⟨by omega, by omega, hinv.2.2.1, ?_⟩
      intro _; exact hp
  · rw [dite_eq_right hc]
    exact hinv

theorem bsearch_converges_32 {α : Type u} (n : Nat) (hn : n ≤ 4294967295)
    (elem : (i : Nat) → i < n → α) (P : α → Bool) :
    let st := (32 : Nat).fold (fun _ _ s => bsearchStep n elem P s) (0, n)
    st.1 = st.2 := by
  have hstepWidth : ∀ (s : Nat × Nat), s.1 ≤ s.2 → s.2 ≤ n →
      let s' := bsearchStep n elem P s
      s'.1 ≤ s'.2 ∧ s'.2 ≤ n ∧ s'.2 - s'.1 ≤ (s.2 - s.1) / 2 := by
    intro s hle hhi
    unfold bsearchStep
    dsimp only
    by_cases hc : s.1 < s.2 ∧ s.2 ≤ n
    · rw [dite_eq_left hc]
      cases P (elem (s.1 + (s.2 - s.1) / 2) (by omega))
      · simp only [Bool.false_eq_true, ↓reduceIte]; refine ⟨by omega, hhi, by omega⟩
      · simp only [↓reduceIte]; refine ⟨by omega, by omega, by omega⟩
    · rw [dite_eq_right hc]; refine ⟨hle, hhi, by omega⟩
  have hiter : ∀ (m : Nat),
      let sm := m.fold (fun _ _ s => bsearchStep n elem P s) (0, n)
      sm.1 ≤ sm.2 ∧ sm.2 ≤ n ∧ sm.2 - sm.1 ≤ n / 2 ^ m := by
    intro m; induction m with
    | zero => refine ⟨Nat.zero_le n, Nat.le_refl n, by simp⟩
    | succ m ih =>
      rw [Nat.fold_succ]
      have ⟨h1, h2, h3⟩ := ih
      have ⟨g1, g2, g3⟩ := hstepWidth _ h1 h2
      refine ⟨g1, g2, ?_⟩
      have hdiv : (n / 2 ^ m) / 2 = n / 2 ^ (m + 1) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hmonoDiv : (m.fold (fun _ _ s => bsearchStep n elem P s) (0, n)).2 -
          (m.fold (fun _ _ s => bsearchStep n elem P s) (0, n)).1 ≤ n / 2 ^ m := h3
      have hd2 : ((m.fold (fun _ _ s => bsearchStep n elem P s) (0, n)).2 -
          (m.fold (fun _ _ s => bsearchStep n elem P s) (0, n)).1) / 2 ≤ (n / 2 ^ m) / 2 :=
        Nat.div_le_div_right hmonoDiv
      omega
  have ⟨h1, _, h3⟩ := hiter 32
  have hz : n / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by omega)
  omega

theorem fastFirst_isFirst {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool)
    (hmono : MonoElem n elem P) :
    IsFirst n elem P (fastFirst n elem P) := by
  unfold fastFirst
  let steps := if n ≤ 4294967295 then 32 else 62
  have hinvSteps : ∀ (m : Nat), BSearchInv n elem P (m.fold (fun _ _ s => bsearchStep n elem P s) (0, n)) := by
    intro m; induction m with
    | zero =>
      refine ⟨Nat.zero_le n, Nat.le_refl n, ?_, ?_⟩
      · intro k hk _; exact absurd hk (Nat.not_lt_zero k)
      · intro hlt; exact absurd hlt (Nat.lt_irrefl n)
    | succ m ih =>
      rw [Nat.fold_succ]
      exact bsearchStep_preserves n elem P hmono _ ih
  have hinv := hinvSteps steps
  change IsFirst n elem P
    (if ((steps.fold (fun _ _ s => bsearchStep n elem P s) (0, n)).1 ==
         (steps.fold (fun _ _ s => bsearchStep n elem P s) (0, n)).2) = true then
      (steps.fold (fun _ _ s => bsearchStep n elem P s) (0, n)).1
    else slowFirst n elem P)
  rcases hst : steps.fold (fun _ _ s => bsearchStep n elem P s) (0, n) with ⟨lo, hi⟩
  unfold BSearchInv at hinv
  rw [hst] at hinv
  have ⟨hloHi, hhiN, hF, hT⟩ := hinv
  dsimp only at hloHi hhiN hF hT ⊢
  by_cases heq : (lo == hi) = true
  · rw [ite_eq_left heq]
    have h12 : lo = hi := beq_iff_eq.mp heq
    subst h12
    exact ⟨hhiN, hF, hT⟩
  · rw [ite_eq_right heq]
    exact slowFirst_isFirst n elem P

theorem slowFirst_eq_fastFirst {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool)
    (hmono : MonoElem n elem P) :
    slowFirst n elem P = fastFirst n elem P :=
  isFirst_unique n elem P (slowFirst_isFirst n elem P) (fastFirst_isFirst n elem P hmono)

theorem worker_eq_fastFirst {α : Type u} (n : Nat) (elem : (i : Nat) → i < n → α) (P : α → Bool)
    (hmono : MonoElem n elem P) (w : Nat → Nat)
    (hw : ∀ i, w i = if h : i < n then (if P (elem i h) then i else w (i + 1)) else n) :
    w 0 = fastFirst n elem P :=
  isFirst_unique n elem P (worker_isFirst n elem P w hw) (fastFirst_isFirst n elem P hmono)

/-! ## Adjacent-sortedness lifting to `MonoElem` across ordered scalar types -/

theorem adj_to_le {α : Type u} (le : α → α → Prop)
    (hrefl : ∀ x, le x x) (htrans : ∀ x y z, le x y → le y z → le x z)
    (n : Nat) (elem : (i : Nat) → i < n → α)
    (hadj : ∀ i (h : i + 1 < n), le (elem i (Nat.lt_of_succ_lt h)) (elem (i + 1) h)) :
    ∀ i j (hi : i < n) (hj : j < n), i ≤ j → le (elem i hi) (elem j hj) := by
  have hstep : ∀ (d i j : Nat) (heq : i + d = j) (hi : i < n) (hj : j < n),
      le (elem i hi) (elem j hj) := by
    intro d; induction d with
    | zero =>
      intro i j heq hi _
      have hij : i = j := by omega
      subst hij
      exact hrefl (elem i hi)
    | succ d ih =>
      intro i j heq hi hj
      have hmid : i + d < n := by omega
      have h1 := ih i (i + d) rfl hi hmid
      have hjEq : (i + d) + 1 = j := by omega
      subst hjEq
      exact htrans _ _ _ h1 (hadj (i + d) hj)
  intro i j hi hj hij
  exact hstep (j - i) i j (Nat.add_sub_of_le hij) hi hj

theorem mono_of_adj_pred {α : Type u} (le : α → α → Prop)
    (hrefl : ∀ x, le x x) (htrans : ∀ x y z, le x y → le y z → le x z)
    (P : α → Bool) (hP : ∀ x y, le x y → P x = true → P y = true)
    (a : Array α) (hadj : ∀ i (h : i + 1 < a.size), le (a[i]'(Nat.lt_of_succ_lt h)) (a[i + 1]'h)) :
    MonoElem a.size (fun i hi => a[i]'hi) P := by
  intro i j hi hj hij hpi
  have hle := adj_to_le le hrefl htrans a.size (fun k hk => a[k]'hk) hadj i j hi hj hij
  exact hP (a[i]'hi) (a[j]'hj) hle hpi

theorem mono_lower_u32 (a : Array UInt32)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : UInt32) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q ≤ x)) := by
  refine mono_of_adj_pred (· ≤ ·) UInt32.le_refl (fun _ _ _ => UInt32.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (UInt32.le_trans (of_decide_eq_true hqx) hxy)

theorem mono_upper_u32 (a : Array UInt32)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : UInt32) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q < x)) := by
  refine mono_of_adj_pred (· ≤ ·) UInt32.le_refl (fun _ _ _ => UInt32.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (UInt32.lt_of_lt_of_le (of_decide_eq_true hqx) hxy)

theorem mono_lower_u64 (a : Array UInt64)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : UInt64) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q ≤ x)) := by
  refine mono_of_adj_pred (· ≤ ·) UInt64.le_refl (fun _ _ _ => UInt64.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (UInt64.le_trans (of_decide_eq_true hqx) hxy)

theorem mono_upper_u64 (a : Array UInt64)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : UInt64) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q < x)) := by
  refine mono_of_adj_pred (· ≤ ·) UInt64.le_refl (fun _ _ _ => UInt64.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (UInt64.lt_of_lt_of_le (of_decide_eq_true hqx) hxy)

theorem mono_lower_i32 (a : Array Int32)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : Int32) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q ≤ x)) := by
  refine mono_of_adj_pred (· ≤ ·) Int32.le_refl (fun _ _ _ => Int32.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (Int32.le_trans (of_decide_eq_true hqx) hxy)

theorem mono_upper_i32 (a : Array Int32)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : Int32) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q < x)) := by
  refine mono_of_adj_pred (· ≤ ·) Int32.le_refl (fun _ _ _ => Int32.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (Int32.lt_of_lt_of_le (of_decide_eq_true hqx) hxy)

theorem mono_lower_i64 (a : Array Int64)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : Int64) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q ≤ x)) := by
  refine mono_of_adj_pred (· ≤ ·) Int64.le_refl (fun _ _ _ => Int64.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (Int64.le_trans (of_decide_eq_true hqx) hxy)

theorem mono_upper_i64 (a : Array Int64)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : Int64) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q < x)) := by
  refine mono_of_adj_pred (· ≤ ·) Int64.le_refl (fun _ _ _ => Int64.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (Int64.lt_of_lt_of_le (of_decide_eq_true hqx) hxy)

theorem mono_lower_nat (a : Array Nat)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : Nat) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q ≤ x)) := by
  refine mono_of_adj_pred (· ≤ ·) Nat.le_refl (fun _ _ _ => Nat.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true hqx) hxy)

theorem mono_upper_nat (a : Array Nat)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : Nat) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q < x)) := by
  refine mono_of_adj_pred (· ≤ ·) Nat.le_refl (fun _ _ _ => Nat.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hqx) hxy)

theorem mono_lower_int (a : Array Int)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : Int) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q ≤ x)) := by
  refine mono_of_adj_pred (· ≤ ·) Int.le_refl (fun _ _ _ => Int.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (Int.le_trans (of_decide_eq_true hqx) hxy)

theorem mono_upper_int (a : Array Int)
    (hadj : ∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]) (q : Int) :
    MonoElem a.size (fun i hi => a[i]'hi) (fun x => decide (q < x)) := by
  refine mono_of_adj_pred (· ≤ ·) Int.le_refl (fun _ _ _ => Int.le_trans) _ ?_ a hadj
  intro x y hxy hqx
  exact decide_eq_true (Int.lt_of_lt_of_le (of_decide_eq_true hqx) hxy)

theorem ite_eq_ite_decide {α : Type u} (P Q : Prop) (hpq : P = Q)
    (d1 : Decidable P) (d2 : Decidable Q) (t f : α) :
    @ite α P d1 t f = @ite α (@decide Q d2 = true) (instDecidableEqBool (@decide Q d2) true) t f := by
  subst hpq
  by_cases h : P
  · simp [h]
  · simp [h]

end LeanNative.Driver.SortedSearchLaws
