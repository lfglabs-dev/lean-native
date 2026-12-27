import LeanNative.Analysis.RangeFacts
import LeanNative.Semantics.HeapAndPrim

/-!
# The rules of `Analysis.RangeFacts` are sound (`LeanNative.Proofs.Passes.RangeFactsProofs`)

`Holds M e o σ f` gives a fact its meaning in the reference environment `e`, the optimized environment
`o` and the heap `σ`. Every query answers with a true statement and every derived fact holds.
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

def Holds (M : Nat) (e o : VarEnv) (σ : Heap) : Fact → Prop
  | .nat x => x < M ∧ ∃ n, n < 2 ^ 63 ∧ e.lookup? x = some (.imm n) ∧ o.lookup? (M + x) = some (word64 n)
  | .rng x lo hi => ∃ n, at? e x = some n ∧ lo ≤ n ∧ n ≤ hi
  | .le x y k => ∃ a b, at? e x = some a ∧ at? e y = some b ∧ a + k ≤ b
  | .cmp c r x y => ∃ p a b, at? e c = some p ∧ at? e x = some a ∧ at? e y = some b ∧
      decide (p ≠ 0) = r.eval a b
  | .fld x i hi => ∃ u n, e.lookup? x = some u ∧ evalPrimOp (.projObj i) [u] σ = some (.imm n) ∧ n < 2 ^ 63 ∧ n ≤ hi

def All (M : Nat) (e o : VarEnv) (σ : Heap) (Γ : Facts) : Prop := ∀ f ∈ Γ, Holds M e o σ f

variable {M : Nat} {e o : VarEnv} {σ σ' : Heap} {Γ Δ : Facts} {x y z b : VarId} {k : Nat}

theorem all_cons {f : Fact} : All M e o σ (f :: Γ) ↔ Holds M e o σ f ∧ All M e o σ Γ := by simp [All]
theorem all_append : All M e o σ (Γ ++ Δ) ↔ All M e o σ Γ ∧ All M e o σ Δ := by
  simp [All, or_imp, forall_and]
theorem all_nil : All M e o σ [] := by simp [All]

theorem isNat_sound (H : All M e o σ Γ) (h : isNat Γ x = true) : Holds M e o σ (.nat x) :=
  H _ (of_decide_eq_true h)

theorem rngOf_sound (H : All M e o σ Γ) {l u : Nat} (h : rngOf Γ x = some (l, u)) :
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

theorem direct_sound (H : All M e o σ Γ) : ∀ k, direct Γ x y = some k → Gap e x y k := by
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

theorem through_sound (A : All M e o σ Δ) (H : All M e o σ Γ) : ∀ k, through Δ Γ x y = some k → Gap e x y k := by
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

theorem apart_sound (H : All M e o σ Γ) : ∀ k, apart Γ x y = some k → Gap e x y k := by
  intro k h
  unfold apart at h
  split at h <;> try contradiction
  rename_i hx hy
  split at h <;> cases h
  obtain ⟨n, hn, _, h2⟩ := rngOf_sound H hx
  obtain ⟨m, hm, h3, _⟩ := rngOf_sound H hy
  exact ⟨n, m, hn, hm, by omega⟩

theorem gap_sound (H : All M e o σ Γ) : ∀ k, gap Γ x y = some k → Gap e x y k := by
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

theorem rel_eval (op : Cmp) (a b : Nat) : op.rel.eval a b = op.eval a b := by
  cases op <;> simp only [Cmp.rel, Rel.eval, Cmp.eval] <;> split <;> simp <;> omega

theorem eval_not (r : Rel) (a b : Nat) : r.not.eval a b = !r.eval a b := by
  simp only [Rel.eval, Rel.not]; split <;> try split
  all_goals rfl

theorem eval_inter (r s : Rel) (a b : Nat) : (r.inter s).eval a b = (r.eval a b && s.eval a b) := by
  simp only [Rel.eval, Rel.inter]; split <;> try split
  all_goals rfl

theorem eval_none {r : Rel} (h : r.none = true) (a b : Nat) : r.eval a b = false := by
  obtain ⟨l, e, g⟩ := r
  cases l <;> cases e <;> cases g <;> first | (cases h; done) | simp [Rel.eval]

/-- The actual order is among the outcomes left open. -/
theorem known_sound (H : All M e o σ Γ) {a b : Nat} (ha : at? e x = some a) (hb : at? e y = some b) :
    (known Γ x y).eval a b = true := by
  have up := fun k (h : atLeast k (gap Γ x y) = true) => (atLeast_sound (gap_sound H) h).le ha hb
  have down := fun k (h : atLeast k (gap Γ y x) = true) => (atLeast_sound (gap_sound H) h).le hb ha
  simp only [known, Rel.eval]
  split
  · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro c; have := down _ c; omega
  · split
    · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro c
      rcases Bool.or_eq_true_iff.mp c with c | c
      · have := up _ c; omega
      · have := down _ c; omega
    · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro c; have := up _ c; omega

theorem decided_sound (H : All M e o σ Γ) {r : Rel} {t : Bool} {a b : Nat}
    (ha : at? e x = some a) (hb : at? e y = some b) (h : decided Γ r x y = some t) : r.eval a b = t := by
  have k := known_sound H ha hb
  simp only [decided] at h
  split at h
  · cases h
    have := eval_none ‹_› a b
    rwa [eval_inter, k, eval_not, Bool.true_and, Bool.not_eq_false'] at this
  · split at h <;> cases h
    have := eval_none ‹_› a b
    rwa [eval_inter, k, Bool.true_and] at this

theorem close_sound (H : All M e o σ Γ) (g : Gap e x y k) : All M e o σ (close Γ x y k) := by
  unfold close
  refine all_cons.mpr ⟨g, ?_⟩
  split
  · rename_i hx hy
    obtain ⟨n, hn, h1, h2⟩ := rngOf_sound H hx
    obtain ⟨m, hm, h3, h4⟩ := rngOf_sound H hy
    have := g.le hn hm
    exact all_cons.mpr ⟨⟨n, hn, h1, by omega⟩, all_cons.mpr ⟨⟨m, hm, by omega, h4⟩, all_nil⟩⟩
  · exact all_nil

theorem learn_sound (H : All M e o σ Γ) {r : Rel} {a b : Nat}
    (ha : at? e x = some a) (hb : at? e y = some b) (h : r.eval a b = true) : All M e o σ (learn Γ r x y) := by
  have h : (r.inter (known Γ x y)).eval a b = true := by rw [eval_inter, h, known_sound H ha hb]; rfl
  simp only [learn]
  generalize r.inter (known Γ x y) = r at h ⊢
  obtain ⟨l, q, g⟩ := r
  simp only [Rel.eval] at h
  refine all_append.mpr ⟨?_, ?_⟩
  · cases g
    · refine close_sound H ⟨a, b, ha, hb, ?_⟩
      by_cases h1 : a < b <;> by_cases h2 : a = b <;> cases q <;> simp [h1, h2] at h ⊢ <;> omega
    · exact all_nil
  · cases l
    · refine close_sound H ⟨b, a, hb, ha, ?_⟩
      by_cases h1 : a < b <;> by_cases h2 : a = b <;> cases q <;> simp [h1, h2] at h ⊢ <;> omega
    · exact all_nil

theorem refine_sound (A : All M e o σ Δ) (H : All M e o σ Γ) {l : Lit}
    (hl : ∀ s w, l = .word s w → at? e b = some (s.clamp w).toNat) : All M e o σ (refine Δ b l Γ) := by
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
          split
          · rename_i z; rw [eval_not, ← h, z]; rfl
          · rename_i z; rw [← h]; exact decide_eq_true z
        · exact ih Ht
      · exact ih Ht
    | _ => simpa only [refine] using ih Ht

theorem carry_sound {a d : VarId} (hd : at? e d = at? e a) (H : All M e o σ Γ) : All M e o σ (carry a d Γ) := by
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

theorem entails1_sound (H : All M e o σ Γ) {f : Fact} (h : entails1 Γ f = true) : Holds M e o σ f := by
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
  | fld x i hi => exact H _ (of_decide_eq_true h)

theorem fieldOf_sound {i hi : Nat} (H : All M e o σ Γ) (h : fieldOf Γ x i = some hi) : Holds M e o σ (.fld x i hi) := by
  induction Γ with
  | nil => cases h
  | cons f Γ ih =>
    obtain ⟨hf, Ht⟩ := all_cons.mp H
    clear H
    cases f with
    | fld y j u =>
      simp only [fieldOf] at h
      split at h
      · rename_i eq; obtain ⟨rfl, rfl⟩ := eq; cases h; exact hf
      · exact ih Ht h
    | _ => exact ih Ht (by simpa only [fieldOf] using h)

/-- What stays of the facts when the heap changes. -/
theorem calm_sound (H : All M e o σ Γ) : All M e o σ' (calm Γ) := by
  intro f hf
  obtain ⟨hf, hc⟩ := List.mem_filter.mp hf
  cases f with
  | fld => cases hc
  | _ => exact H _ hf

theorem missing_sound (H : All M e o σ Γ) {ρ : VarId → VarId} (h : missing Γ Δ ρ = []) :
    ∀ f ∈ Δ, Holds M e o σ (f.rename ρ) := by
  intro f hf
  have := List.filter_eq_nil_iff.mp h f hf
  exact entails1_sound H (by simpa using this)

theorem mem_kill {f : Fact} : f ∈ kill Γ z ↔ f ∈ Γ ∧ f.uses z = false := by simp [kill]

end LeanNative.Proofs.Passes.RangeFactsProofs
