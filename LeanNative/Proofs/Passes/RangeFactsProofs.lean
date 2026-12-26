import LeanNative.Analysis.RangeFacts
import LeanNative.Semantics.HeapAndPrim

/-!
# The rules of `Analysis.RangeFacts` are sound (`LeanNative.Proofs.Passes.RangeFactsProofs`)

`Holds M e o f` gives a fact its meaning in the reference environment `e` and the optimized environment
`o`. Every query answers with a true statement and every derived fact holds.
-/

namespace LeanNative.Proofs.Passes.RangeFactsProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Analysis.RangeFacts

/-- The number a value stands for. -/
def num : Val → Option Nat
  | .imm n => some n
  | .word s b => some (s.clamp b).toNat
  | _ => none

def at? (e : VarEnv) (x : VarId) : Option Nat := (e.lookup? x).bind num

def word64 (n : Nat) : Val := .word .i64 (BitVec.ofNat 64 n)

def Holds (M : Nat) (e o : VarEnv) : Fact → Prop
  | .nat x => x < M ∧ ∃ n, n < 2 ^ 63 ∧ e.lookup? x = some (.imm n) ∧ o.lookup? (M + x) = some (word64 n)
  | .rng x lo hi => ∃ n, at? e x = some n ∧ lo ≤ n ∧ n ≤ hi
  | .le x y k => ∃ a b, at? e x = some a ∧ at? e y = some b ∧ a + k ≤ b
  | .cmp c op x y => ∃ p a b, at? e c = some p ∧ at? e x = some a ∧ at? e y = some b ∧
      decide (p ≠ 0) = op.eval a b

def All (M : Nat) (e o : VarEnv) (Γ : Facts) : Prop := ∀ f ∈ Γ, Holds M e o f

variable {M : Nat} {e o : VarEnv} {Γ Δ : Facts} {x y z b : VarId} {k : Nat}

theorem all_cons {f : Fact} : All M e o (f :: Γ) ↔ Holds M e o f ∧ All M e o Γ := by simp [All]
theorem all_append : All M e o (Γ ++ Δ) ↔ All M e o Γ ∧ All M e o Δ := by
  simp [All, or_imp, forall_and]
theorem all_nil : All M e o [] := by simp [All]

theorem isNat_sound (H : All M e o Γ) (h : isNat Γ x = true) : Holds M e o (.nat x) :=
  H _ (of_decide_eq_true h)

theorem rngOf_sound (H : All M e o Γ) {l u : Nat} (h : rngOf Γ x = some (l, u)) :
    ∃ n, at? e x = some n ∧ l ≤ n ∧ n ≤ u := by
  induction Γ generalizing l u with
  | nil => cases h
  | cons f Γ ih =>
    obtain ⟨hf, Ht⟩ := all_cons.mp H
    clear H
    cases f with
    | rng y lo hi =>
      simp only [rngOf] at h
      split at h
      · subst y
        obtain ⟨n, hn, h1, h2⟩ := hf
        split at h
        · rename_i l' u' hr
          obtain ⟨m, hm, h3, h4⟩ := ih Ht hr
          rw [hn] at hm; cases hm; cases h
          exact ⟨n, hn, by omega, by omega⟩
        · cases h; exact ⟨n, hn, h1, h2⟩
      · exact ih Ht h
    | _ => exact ih Ht (by simpa only [rngOf] using h)

/-- `a + k ≤ b` for the numbers of `x` and `y`. -/
def Gap (e : VarEnv) (x y : VarId) (k : Nat) : Prop := ∃ a b, at? e x = some a ∧ at? e y = some b ∧ a + k ≤ b

theorem best_sound {p q : Option Nat} (hp : ∀ k, p = some k → Gap e x y k) (hq : ∀ k, q = some k → Gap e x y k)
    (h : best p q = some k) : Gap e x y k := by
  cases p <;> cases q <;> simp only [best, Option.some.injEq, reduceCtorEq] at h
  · exact hq _ (by rw [h])
  · exact hp _ (by rw [h])
  · subst h
    rcases Nat.le_total (‹Nat›) (‹Nat›) with hl | hl <;> simp only [Nat.max_def] <;> split <;>
      first | exact hp _ rfl | exact hq _ rfl

theorem direct_sound (H : All M e o Γ) : ∀ k, direct Γ x y = some k → Gap e x y k := by
  induction Γ with
  | nil => intro k h; cases h
  | cons f Γ ih =>
    obtain ⟨hf, Ht⟩ := all_cons.mp H
    clear H
    cases f with
    | le a b j =>
      intro k h
      simp only [direct] at h
      split at h
      · rename_i eq; obtain ⟨rfl, rfl⟩ := eq
        exact best_sound (fun k hk => by cases hk; exact hf) (ih Ht) h
      · exact ih Ht _ h
    | _ => intro k h; exact ih Ht _ (by simpa only [direct] using h)

theorem through_sound (A : All M e o Δ) (H : All M e o Γ) : ∀ k, through Δ Γ x y = some k → Gap e x y k := by
  induction Γ with
  | nil => intro k h; cases h
  | cons f Γ ih =>
    obtain ⟨hf, Ht⟩ := all_cons.mp H
    clear H
    cases f with
    | le a b j =>
      intro k h
      simp only [through] at h
      split at h
      · rename_i eq; subst a
        refine best_sound (fun k hk => ?_) (ih Ht) h
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hk
        obtain ⟨p, q, hp, hq, h1⟩ := hf
        obtain ⟨q', r, hq', hr, h2⟩ := direct_sound A _ hi
        rw [hq] at hq'; cases hq'
        exact ⟨p, r, hp, hr, by omega⟩
      · exact ih Ht _ h
    | _ => intro k h; exact ih Ht _ (by simpa only [through] using h)

theorem apart_sound (H : All M e o Γ) : ∀ k, apart Γ x y = some k → Gap e x y k := by
  intro k h
  unfold apart at h
  split at h <;> try contradiction
  rename_i hx hy
  split at h <;> cases h
  obtain ⟨n, hn, _, h2⟩ := rngOf_sound H hx
  obtain ⟨m, hm, h3, _⟩ := rngOf_sound H hy
  exact ⟨n, m, hn, hm, by omega⟩

theorem gap_sound (H : All M e o Γ) : ∀ k, gap Γ x y = some k → Gap e x y k := by
  intro k h
  exact best_sound (direct_sound H) (fun k h => best_sound (through_sound H H) (apart_sound H) h) h

theorem atLeast_sound {g : Option Nat} (hg : ∀ k, g = some k → Gap e x y k) (h : atLeast k g = true) :
    Gap e x y k := by
  cases g with
  | none => cases h
  | some j =>
    obtain ⟨a, b, ha, hb, h1⟩ := hg j rfl
    exact ⟨a, b, ha, hb, by have := of_decide_eq_true h; omega⟩

theorem Gap.le {a b : Nat} (g : Gap e x y k) (ha : at? e x = some a) (hb : at? e y = some b) : a + k ≤ b := by
  obtain ⟨a', b', ha', hb', h⟩ := g
  rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; exact h

theorem decided_sound (H : All M e o Γ) {op : Cmp} {t : Bool} {a b : Nat}
    (ha : at? e x = some a) (hb : at? e y = some b) (h : decided Γ op x y = some t) : op.eval a b = t := by
  have gxy := fun k (h : atLeast k (gap Γ x y) = true) => (atLeast_sound (gap_sound H) h).le ha hb
  have gyx := fun k (h : atLeast k (gap Γ y x) = true) => (atLeast_sound (gap_sound H) h).le hb ha
  cases op <;> simp only [decided] at h <;> split at h
  · cases h; have := gxy _ ‹_›; simp only [Cmp.eval, decide_eq_true_eq]; omega
  · split at h <;> cases h; have := gyx _ ‹_›; simp only [Cmp.eval, decide_eq_false_iff_not]; omega
  · cases h; have := gxy _ ‹_›; simp only [Cmp.eval, decide_eq_true_eq]; omega
  · split at h <;> cases h; have := gyx _ ‹_›; simp only [Cmp.eval, decide_eq_false_iff_not]; omega
  · cases h
    rename_i c
    simp only [Cmp.eval, decide_eq_false_iff_not]
    rcases Bool.or_eq_true_iff.mp c with c | c
    · have := gxy _ c; omega
    · have := gyx _ c; omega
  · split at h <;> cases h
    rename_i c
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp c
    have := gxy _ c1; have := gyx _ c2; simp only [Cmp.eval, decide_eq_true_eq]; omega

theorem close_sound (H : All M e o Γ) (g : Gap e x y k) : All M e o (close Γ x y k) := by
  unfold close
  refine all_cons.mpr ⟨g, ?_⟩
  split
  · rename_i hx hy
    obtain ⟨n, hn, h1, h2⟩ := rngOf_sound H hx
    obtain ⟨m, hm, h3, h4⟩ := rngOf_sound H hy
    have := g.le hn hm
    exact all_cons.mpr ⟨⟨n, hn, h1, by omega⟩, all_cons.mpr ⟨⟨m, hm, by omega, h4⟩, all_nil⟩⟩
  · exact all_nil

theorem learn_sound (H : All M e o Γ) {op : Cmp} {t : Bool} {a b : Nat}
    (ha : at? e x = some a) (hb : at? e y = some b) (h : op.eval a b = t) : All M e o (learn Γ op x y t) := by
  cases op <;> cases t <;>
    simp only [Cmp.eval, decide_eq_true_eq, decide_eq_false_iff_not] at h <;> simp only [learn]
  · exact close_sound H ⟨b, a, hb, ha, by omega⟩
  · exact close_sound H ⟨a, b, ha, hb, by omega⟩
  · exact close_sound H ⟨b, a, hb, ha, by omega⟩
  · exact close_sound H ⟨a, b, ha, hb, by omega⟩
  · split
    · have := (atLeast_sound (apart_sound H) ‹_›).le hb ha
      exact close_sound H ⟨b, a, hb, ha, by omega⟩
    · split
      · have := (atLeast_sound (apart_sound H) ‹_›).le ha hb
        exact close_sound H ⟨a, b, ha, hb, by omega⟩
      · exact all_nil
  · exact all_append.mpr ⟨close_sound H ⟨a, b, ha, hb, by omega⟩, close_sound H ⟨b, a, hb, ha, by omega⟩⟩

theorem refine_sound (A : All M e o Δ) (H : All M e o Γ) {l : Lit}
    (hl : ∀ s w, l = .word s w → at? e b = some (s.clamp w).toNat) : All M e o (refine Δ b l Γ) := by
  induction Γ with
  | nil => exact all_nil
  | cons f Γ ih =>
    obtain ⟨hf, Ht⟩ := all_cons.mp H
    clear H
    cases f with
    | cmp c op x y =>
      simp only [refine]
      split
      · subst c
        split
        · rename_i s w
          obtain ⟨p, a, b', hp, ha, hb, h⟩ := hf
          rw [hl s w rfl] at hp; cases hp
          refine all_append.mpr ⟨learn_sound A ha hb ?_, ih Ht⟩
          rw [← h]
        · exact ih Ht
      · exact ih Ht
    | _ => simpa only [refine] using ih Ht

theorem carry_sound {a d : VarId} (hd : at? e d = at? e a) (H : All M e o Γ) : All M e o (carry a d Γ) := by
  induction Γ with
  | nil => exact all_nil
  | cons f Γ ih =>
    obtain ⟨hf, Ht⟩ := all_cons.mp H
    clear H
    cases f with
    | rng x lo hi =>
      simp only [carry]
      split
      · subst x; exact all_cons.mpr ⟨by simpa only [Holds, hd] using hf, ih Ht⟩
      · exact ih Ht
    | cmp c op x y =>
      simp only [carry]
      split
      · subst c; exact all_cons.mpr ⟨by simpa only [Holds, hd] using hf, ih Ht⟩
      · exact ih Ht
    | _ => simpa only [carry] using ih Ht

theorem entails1_sound (H : All M e o Γ) {f : Fact} (h : entails1 Γ f = true) : Holds M e o f := by
  cases f with
  | nat x => exact isNat_sound H h
  | rng x lo hi =>
    simp only [entails1] at h
    split at h
    · rename_i hr
      obtain ⟨n, hn, h1, h2⟩ := rngOf_sound H hr
      have := of_decide_eq_true h
      exact ⟨n, hn, by omega, by omega⟩
    · cases h
  | le x y k => exact atLeast_sound (gap_sound H) h
  | cmp => cases h

theorem missing_sound (H : All M e o Γ) {ρ : VarId → VarId} (h : missing Γ Δ ρ = []) :
    ∀ f ∈ Δ, Holds M e o (f.rename ρ) := by
  intro f hf
  have := List.filter_eq_nil_iff.mp h f hf
  exact entails1_sound H (by simpa using this)

theorem mem_kill {f : Fact} : f ∈ kill Γ z ↔ f ∈ Γ ∧ f.uses z = false := by simp [kill]

end LeanNative.Proofs.Passes.RangeFactsProofs
