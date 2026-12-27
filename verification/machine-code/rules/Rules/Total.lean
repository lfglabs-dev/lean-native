import Rules.Term

/-!
# Sums: what a loop that only adds may say

`total g i xs` adds `g` of each element to `i`. The sum has `m` bits and the element `n ≤ m`: in `g` the element is `x` with zeros above.
`widen` gives a term on `n` bits a form on `m` bits. `Gate.lean` proves with the lemmas below that a `foldl` or a `for` loop is a `total`.
This module imports nothing else, as `Term.lean`.
-/

namespace Entry

open Word

/-! ## Terms in wider words -/

/-- The value `t` stands for `v`: it is `v` with zeros above, or, if not `exact`, only its low bits are those of `v`. -/
def Stands {n m : Nat} (exact : Bool) (t : BitVec m) (v : BitVec n) : Prop := if exact then t = v.setWidth m else t.setWidth n = v

namespace Term

variable {n : Nat} (m : Nat)

/-- Clears the bits from `n` on, if that is asked for. -/
def cut (n m : Nat) (exact : Bool) (t : Term m .word) : Term m .word := if exact ∧ n ≠ m then .bin .and t (.lit (2 ^ n - 1)) else t

/-- The distance of a shift of `n` bits. -/
def far (n m : Nat) (b : Term n .word) (b' : Term m .word) : Term m .word :=
  match b with
  | .lit v => .lit (v % 2 ^ n % n)
  | _ => .bin .mod b' (.lit n)

/-- The term on `m` bits. Only the operations that look at upper bits need exact arguments. -/
def widen : (exact : Bool) → {k : Kind} → Term n k → Term m k
  | _, _, .x => .x
  | _, _, .lit v => .lit (v % 2 ^ n)
  | e, _, .bin op a b => match op with
    | .add | .sub | .mul => cut n m e (.bin op (a.widen false) (b.widen false))
    | .and | .or | .xor => .bin op (a.widen e) (b.widen e)
    | .shl => cut n m e (.bin .shl (a.widen false) (far n m b (b.widen true)))
    | .shr => .bin .shr (a.widen true) (far n m b (b.widen true))
    | .div | .mod => .bin op (a.widen true) (b.widen true)
  | e, _, .ite c a b => .ite (c.widen true) (a.widen e) (b.widen e)
  | _, _, .bool b => .bool b
  | _, _, .cmp op a b => .cmp op (a.widen true) (b.widen true)
  | _, _, .and a b => .and (a.widen true) (b.widen true)
  | _, _, .or a b => .or (a.widen true) (b.widen true)
  | _, _, .not a => .not (a.widen true)

end Term

section
variable {n m : Nat} {s t : BitVec m} {u v : BitVec n}

theorem fits_toNat (h : n ≤ m) : Stands true t v ↔ t.toNat = v.toNat := by
  have : v.toNat % 2 ^ m = v.toNat := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) h))
  rw [Stands, ite_eq_left rfl, ← BitVec.toNat_inj, BitVec.toNat_setWidth, this]

theorem fits_low : Stands false t v ↔ t.toNat % 2 ^ n = v.toNat := by
  show t.setWidth n = v ↔ _
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth]

theorem Stands.low (h : n ≤ m) {e : Bool} (f : Stands e t v) : Stands false t v := by
  cases e with
  | false => exact f
  | true => rw [fits_low, (fits_toNat h).mp f, Nat.mod_eq_of_lt v.isLt]

theorem cut_den {e : Bool} {a : Term m .word} {x : BitVec m} (h : n ≤ m) (f : Stands false (a.den x) v) :
    Stands e ((Term.cut n m e a).den x) v := by
  unfold Term.cut
  split
  · rename_i c
    have lt : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    have := Nat.two_pow_pos n
    rw [c.1, fits_toNat h]
    show (a.den x &&& BitVec.ofNat m (2 ^ n - 1)).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
    exact fits_low.mp f
  · rename_i c
    cases e with
    | false => exact f
    | true =>
      have e : n = m := Decidable.byContradiction fun e => c ⟨rfl, e⟩
      subst e
      rw [fits_toNat h, ← fits_low.mp f, Nat.mod_eq_of_lt (a.den x).isLt]

theorem mod_pow (h : n ≤ m) (a : Nat) : a % 2 ^ m % 2 ^ n = a % 2 ^ n := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

theorem fits_ring (h : n ≤ m) (op : Op) (ho : op = .add ∨ op = .sub ∨ op = .mul) (f : Stands false s u) (g : Stands false t v) :
    Stands false (op.den s t) (op.den u v) := by
  have f : s.setWidth n = u := f
  have g : t.setWidth n = v := g
  show (op.den s t).setWidth n = op.den u v
  rcases ho with rfl | rfl | rfl
  · simp only [Op.den]; rw [BitVec.setWidth_add _ _ h, f, g]
  · simp only [Op.den]
    rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, BitVec.setWidth_neg_of_le h, f, g, ← BitVec.sub_eq_add_neg]
  · simp only [Op.den]; rw [BitVec.setWidth_mul _ _ h, f, g]

theorem fits_bits {e : Bool} (op : Op) (ho : op = .and ∨ op = .or ∨ op = .xor) (f : Stands e s u) (g : Stands e t v) :
    Stands e (op.den s t) (op.den u v) := by
  cases e with
  | false =>
    have f : s.setWidth n = u := f
    have g : t.setWidth n = v := g
    subst f g
    show (op.den s t).setWidth n = _
    rcases ho with rfl | rfl | rfl <;> (simp only [Op.den]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
  | true =>
    have f : s = u.setWidth m := f
    have g : t = v.setWidth m := g
    subst f g
    show _ = (op.den u v).setWidth m
    rcases ho with rfl | rfl | rfl <;> (simp only [Op.den]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])

theorem fits_quot (h : n ≤ m) (op : Op) (ho : op = .div ∨ op = .mod) (f : Stands true s u) (g : Stands true t v) {e : Bool} :
    Stands e (op.den s t) (op.den u v) := by
  have f := (fits_toNat h).mp f
  have g := (fits_toNat h).mp g
  have : Stands true (op.den s t) (op.den u v) := by
    rw [fits_toNat h]
    rcases ho with rfl | rfl <;> simp only [Op.den, BitVec.toNat_udiv, BitVec.toNat_umod, f, g]
  cases e with
  | true => exact this
  | false => exact this.low h

theorem fits_shl (h : n ≤ m) (f : Stands false s u) (d : t.toNat % m = v.toNat % n) : Stands false (Op.den .shl s t) (Op.den .shl u v) := by
  have f := fits_low.mp f
  rw [fits_low]
  simp only [Op.den, d, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [mod_pow h, Nat.mul_mod, f, ← Nat.mod_eq_of_lt u.isLt, ← Nat.mul_mod, Nat.mod_eq_of_lt u.isLt]

theorem fits_shr (h : n ≤ m) (f : Stands true s u) (d : t.toNat % m = v.toNat % n) {e : Bool} :
    Stands e (Op.den .shr s t) (Op.den .shr u v) := by
  have f := (fits_toNat h).mp f
  have : Stands true (Op.den .shr s t) (Op.den .shr u v) := by
    rw [fits_toNat h]; simp only [Op.den, d, BitVec.toNat_ushiftRight, f]
  cases e with
  | true => exact this
  | false => exact this.low h

theorem fits_cmp (h : n ≤ m) (op : Cmp) (f : Stands true s u) (g : Stands true t v) : op.den s t = op.den u v := by
  have f := (fits_toNat h).mp f
  have g := (fits_toNat h).mp g
  cases op <;> simp only [Cmp.den, BitVec.ult, BitVec.ule, f, g]
  · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, f, g]
  · rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, ← BitVec.toNat_inj, ← BitVec.toNat_inj, f, g]

theorem fits_lit (h : n ≤ m) (v : Nat) {e : Bool} : Stands e (BitVec.ofNat m (v % 2 ^ n)) (BitVec.ofNat n v) := by
  have : Stands true (BitVec.ofNat m (v % 2 ^ n)) (BitVec.ofNat n v) := by
    have := Nat.mod_lt v (Nat.two_pow_pos n)
    have := Nat.pow_le_pow_right (n := 2) (by omega) h
    rw [fits_toNat h, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases e with
  | true => exact this
  | false => exact this.low h

/-- What `widen` keeps. -/
def Keeps (e : Bool) : {k : Kind} → k.T m → k.T n → Prop
  | .word, a, b => Stands e a b
  | .cond, a, b => a = b

theorem far_den (h : n ≤ m) (h0 : 0 < n) {b : Term n .word} {b' : Term m .word} {x : BitVec n} {y : BitVec m}
    (f : Stands true (b'.den y) (b.den x)) : ((Term.far n m b b').den y).toNat % m = (b.den x).toNat % n := by
  have lt : m < 2 ^ m := Nat.lt_two_pow_self
  unfold Term.far
  split
  · rename_i v
    have := Nat.mod_lt (v % 2 ^ n) h0
    show (BitVec.ofNat m _).toNat % m = (BitVec.ofNat n v).toNat % n
    have big := Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le this h) lt)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, big, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this h)]
  · show (b'.den y % BitVec.ofNat m n).toNat % m = _
    have := Nat.mod_lt (b.den x).toNat h0
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ m by omega), (fits_toNat h).mp f, Nat.mod_eq_of_lt (by omega)]

/-- **A term on wider words has the same value**, or only the same low bits. -/
theorem widen_kept (h : n ≤ m) (h0 : 0 < n) (x : BitVec n) {k : Kind} (t : Term n k) :
    ∀ e, Keeps e ((t.widen m e).den (x.setWidth m)) (t.den x) := by
  induction t with
  | x =>
    have : Stands true (x.setWidth m) x := rfl
    intro e
    cases e with
    | true => exact this
    | false => exact this.low h
  | lit v => exact fun e => fits_lit h v
  | bool b => exact fun _ => rfl
  | bin op a b ha hb =>
    intro e
    cases op with
    | add => exact cut_den h (fits_ring h .add (by simp) (ha false) (hb false))
    | sub => exact cut_den h (fits_ring h .sub (by simp) (ha false) (hb false))
    | mul => exact cut_den h (fits_ring h .mul (by simp) (ha false) (hb false))
    | div => exact fits_quot h .div (by simp) (ha true) (hb true)
    | mod => exact fits_quot h .mod (by simp) (ha true) (hb true)
    | and => exact fits_bits .and (by simp) (ha e) (hb e)
    | or => exact fits_bits .or (by simp) (ha e) (hb e)
    | xor => exact fits_bits .xor (by simp) (ha e) (hb e)
    | shl => exact cut_den h (fits_shl h (ha false) (far_den h h0 (hb true)))
    | shr => exact fits_shr h (ha true) (far_den h h0 (hb true))
  | ite c a b hc ha hb =>
    intro e
    have hc : (c.widen m true).den (x.setWidth m) = c.den x := hc true
    show Stands e (bif _ then _ else _) (bif _ then _ else _)
    rw [hc]
    cases c.den x
    · exact hb e
    · exact ha e
  | cmp op a b ha hb => exact fun _ => fits_cmp h op (ha true) (hb true)
  | and a b ha hb =>
    intro _
    have ha : _ = _ := ha true
    have hb : _ = _ := hb true
    show (_ && _) = (_ && _); rw [ha, hb]
  | or a b ha hb =>
    intro _
    have ha : _ = _ := ha true
    have hb : _ = _ := hb true
    show (_ || _) = (_ || _); rw [ha, hb]
  | not a ha =>
    intro _
    have ha : _ = _ := ha true
    show (!_) = (!_); rw [ha]

end

theorem widen_word {n m : Nat} (h : n ≤ m) (h0 : 0 < n) (x : BitVec n) (t : Term n .word) :
    (t.widen m true).den (x.setWidth m) = (t.den x).setWidth m := widen_kept h h0 x t true
theorem widen_low {n m : Nat} (h : n ≤ m) (h0 : 0 < n) (x : BitVec n) (t : Term n .word) :
    ((t.widen m false).den (x.setWidth m)).setWidth n = t.den x := widen_kept h h0 x t false
theorem widen_cond {n m : Nat} (h : n ≤ m) (h0 : 0 < n) (x : BitVec n) (t : Term n .cond) :
    (t.widen m true).den (x.setWidth m) = t.den x := widen_kept h h0 x t true

/-! ## Loops that add -/

section
variable {α β : Type} {n m : Nat} [Word α n] [Word β m]

/-- **What a loop that adds computes**: `i` and the sum of `g` of all elements. -/
def total (g : Term m .word) (i : Nat) (xs : Array α) : β :=
  word (xs.foldl (fun a x => a + g.den ((bits x).setWidth m)) (BitVec.ofNat m i))

/-- One round: `s` is `a` and what `G` means for the element. -/
@[reducible] def Adds (v : BitVec m) (s a : β) (G : Term m .word) : Prop := bits s = bits a + G.den v
/-- One round of a `for` loop, which does not end it. -/
@[reducible] def Yields (v : BitVec m) (e : Id (ForInStep β)) (a : β) (G : Term m .word) : Prop := ∃ s, e = ForInStep.yield s ∧ Adds v s a G

theorem total_list {f : β → α → β} {g : Term m .word} (hf : ∀ a x, Adds ((bits x).setWidth m) (f a x) a g) (l : List α) (i : β) :
    l.foldl f i = word (l.foldl (fun a x => a + g.den ((bits x).setWidth m)) (bits i)) := by
  induction l generalizing i with
  | nil => exact (word_bits i).symm
  | cons x l ih => rw [List.foldl, List.foldl, ih, hf]

theorem total_foldl {f : β → α → β} {g : Term m .word} {xs : Array α} {i : β} {k : Nat} (hi : bits i = BitVec.ofNat m k)
    (hf : ∀ a x, Adds ((bits x).setWidth m) (f a x) a g) : xs.foldl f i = total g k xs := by
  rw [total, ← Array.foldl_toList, ← Array.foldl_toList, total_list hf, hi]

theorem total_forIn {f : α → β → Id (ForInStep β)} {g : Term m .word} {xs : Array α} {i : β} {k : Nat} (hi : bits i = BitVec.ofNat m k)
    (hf : ∀ x a, Yields ((bits x).setWidth m) (f x a) a g) : (forIn xs i f : Id β) = (total g k xs : β) := by
  have e : f = fun x a => pure (ForInStep.yield (word (bits a + g.den ((bits x).setWidth m)))) := by
    funext x a
    obtain ⟨s, h, h'⟩ := hf x a
    rw [h, ← h', word_bits]; rfl
  refine (congrArg (fun f => (forIn xs i f : Id β)) e).trans ?_
  refine (Array.idRun_forIn_yield_eq_foldl (xs := xs) (fun x (a : β) => (word (bits a + g.den ((bits x).setWidth m)) : β)) i).trans ?_
  exact total_foldl hi fun a x => bits_word (α := β) _

/-- After a filter and a map. -/
theorem total_emit {ys xs : Array α} {c : Term n .cond} {h : Term n .word} {g : Term m .word} {i : Nat} {t : β} (nm : n ≤ m) (h0 : 0 < n)
    (hy : ys = emit c h xs) (ht : t = total g i ys) :
    t = total (.ite (c.widen m true) (g.after (h.widen m true)) (.lit 0)) i xs := by
  subst ht hy
  rw [total, total, emit, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, Array.toList_filter]
  generalize BitVec.ofNat m i = a
  congr 1
  induction xs.toList generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl, ← ih, Term.den, widen_cond nm h0, Term.after_den, widen_word nm h0]
    cases hc : c.den (bits x)
    · rw [List.filter_cons_of_neg (by rw [hc]; decide)]
      show _ = List.foldl _ (a + BitVec.ofNat m 0) _
      rw [BitVec.add_zero]
    · rw [List.filter_cons_of_pos (by exact hc), List.map_cons, List.foldl, bits_word]
      rfl

/-! ## One round -/

variable {v : BitVec m} {s t a : β} {G E : Term m .word}

theorem adds_same : Adds v a a (.lit 0) := (BitVec.add_zero _).symm
theorem adds_ite {p : Prop} {i : Decidable p} {C : Term m .cond} (hp : Says v p C) (hs : Adds v s a G) (ht : Adds v t a E) :
    Adds v (@ite β p i s t) a (.ite C G E) := by
  unfold Adds Says at *
  rw [Term.den]
  cases h : C.den v <;> simp [h] at hp <;> simp [hp, hs, ht]
theorem adds_dite {p : Prop} {i : Decidable p} {C : Term m .cond} {s : p → β} {t : ¬p → β} (hp : Says v p C)
    (hs : ∀ h, Adds v (s h) a G) (ht : ∀ h, Adds v (t h) a E) : Adds v (@dite β p i s t) a (.ite C G E) := by
  unfold Adds Says at *
  by_cases h : p
  · rw [dite_eq_left h, hs h]; simp [Term.den, hp.mp h]
  · rw [dite_eq_right h, ht h]; simp [Term.den, Bool.eq_false_of_ne_true fun e => h (hp.mpr e)]
theorem adds_cond {c : Bool} {C : Term m .cond} (hc : Holds v c C) (hs : Adds v s a G) (ht : Adds v t a E) :
    Adds v (cond c s t) a (.ite C G E) := by
  unfold Adds Holds at *
  rw [Term.den, ← hc]; cases c <;> assumption
theorem adds_symm {γ : Type} {c x : γ} (h : x = c) (hs : Adds v s a G) : Adds v (@Eq.ndrec_symm γ c (fun _ => β) s x h) a G := by
  cases h; exact hs

theorem yields_yield (hs : Adds v s a G) : Yields v (ForInStep.yield s) a G := ⟨s, rfl, hs⟩
theorem yields_ite {p : Prop} {i : Decidable p} {C : Term m .cond} {s t : Id (ForInStep β)} (hp : Says v p C) (hs : Yields v s a G)
    (ht : Yields v t a E) : Yields v (@ite _ p i s t) a (.ite C G E) := by
  obtain ⟨s, rfl, hs⟩ := hs
  obtain ⟨t, rfl, ht⟩ := ht
  exact ⟨ite p s t, by split <;> rfl, adds_ite hp hs ht⟩
theorem yields_dite {p : Prop} {i : Decidable p} {C : Term m .cond} {s : p → Id (ForInStep β)} {t : ¬p → Id (ForInStep β)}
    (hp : Says v p C) (hs : ∀ h, Yields v (s h) a G) (ht : ∀ h, Yields v (t h) a E) : Yields v (@dite _ p i s t) a (.ite C G E) := by
  by_cases h : p
  · obtain ⟨s', e, hs⟩ := hs h
    refine ⟨s', by rw [dite_eq_left h, e], ?_⟩
    rw [Adds, hs, Term.den, hp.mp h]; rfl
  · obtain ⟨t', e, ht⟩ := ht h
    refine ⟨t', by rw [dite_eq_right h, e], ?_⟩
    rw [Adds, ht, Term.den, Bool.eq_false_of_ne_true fun e => h (hp.mpr e)]; rfl
theorem yields_cond {c : Bool} {C : Term m .cond} {s t : Id (ForInStep β)} (hc : Holds v c C) (hs : Yields v s a G)
    (ht : Yields v t a E) : Yields v (cond c s t) a (.ite C G E) := by
  obtain ⟨s, rfl, hs⟩ := hs
  obtain ⟨t, rfl, ht⟩ := ht
  exact ⟨cond c s t, by cases c <;> rfl, adds_cond hc hs ht⟩
theorem yields_symm {γ : Type} {c x : γ} {s : Id (ForInStep β)} (h : x = c) (hs : Yields v s a G) :
    Yields v (@Eq.ndrec_symm γ c (fun _ => Id (ForInStep β)) s x h) a G := by
  cases h; exact hs

/-! ## Words of several sizes in one term -/

variable {k : Nat} {w : BitVec n} {A : Term k .word} {C : Term k .cond}

theorem is_same (x : α) : Is ((bits x).setWidth n) x (.x : Term n .word) := (BitVec.setWidth_eq _).symm

theorem again (h : n ≤ k) : (w.setWidth k).setWidth m = w.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_setWidth]
  by_cases hi : i < k
  · simp [hi]
  · rw [BitVec.getLsbD_of_ge w i (by omega)]; simp
theorem holds_widen {b : Bool} (h : n ≤ k) (h' : k ≤ m) (h0 : 0 < k) (hb : Holds (w.setWidth k) b C) :
    Holds (w.setWidth m) b (C.widen m true) := by
  unfold Holds at *; rw [← again h, widen_cond h' h0]; exact hb

theorem says_widen {p : Prop} (h : n ≤ k) (h' : k ≤ m) (h0 : 0 < k) (hp : Says (w.setWidth k) p C) :
    Says (w.setWidth m) p (C.widen m true) := by
  unfold Says at *; rw [← again h, widen_cond h' h0]; exact hp
theorem nat_widen {a : Nat} (h : n ≤ k) (h' : k ≤ m) (h0 : 0 < k) (ha : IsNat (w.setWidth k) a A) :
    IsNat (w.setWidth m) a (A.widen m true) := by
  unfold IsNat at *; rw [← again h, widen_word h' h0, (fits_toNat h').mp rfl]; exact ha
theorem bits_widen {b : BitVec k} (h : n ≤ k) (h' : k ≤ m) (h0 : 0 < k) (ha : b = A.den (w.setWidth k)) :
    b.setWidth m = (A.widen m true).den (w.setWidth m) := by
  rw [← again h, widen_word h' h0, ha]
end

open Lean in
/-- The lemmas about adding, for one type. -/
macro "sum_lemmas" T:ident n:num : command => do
  let name (s : String) := mkIdent (T.getId ++ .mkSimple s)
  return ⟨mkNullNode #[
    ← `(theorem $(name "adds_right") {v : BitVec $n} {G E : Term $n .word} {s a e : $T} (hs : Adds v s a G) (he : Is v e E) :
      Adds v (s + e) a (.bin .add G E) := by
        unfold Is Adds at *; show s.toBitVec + e.toBitVec = a.toBitVec + _
        rw [show s.toBitVec = _ from hs, show e.toBitVec = _ from he]; exact BitVec.add_assoc _ _ _),
    ← `(theorem $(name "adds_left") {v : BitVec $n} {G E : Term $n .word} {s a e : $T} (he : Is v e E) (hs : Adds v s a G) :
      Adds v (e + s) a (.bin .add G E) := by
        unfold Is Adds at *; show e.toBitVec + s.toBitVec = a.toBitVec + _
        rw [show s.toBitVec = _ from hs, show e.toBitVec = _ from he, BitVec.add_comm]; exact BitVec.add_assoc _ _ _),
    ← `(theorem $(name "adds_sub") {v : BitVec $n} {G E : Term $n .word} {s a e : $T} (hs : Adds v s a G) (he : Is v e E) :
      Adds v (s - e) a (.bin .sub G E) := by
        unfold Is Adds at *
        show s.toBitVec - e.toBitVec = a.toBitVec + (_ - _)
        rw [show s.toBitVec = _ from hs, show e.toBitVec = _ from he, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl),
    ← `(theorem $(name "total_sum") {xs : Array $T} : xs.sum = total (β := $T) (.x : Term $n .word) 0 xs := by
        rw [Array.sum_eq_foldl]
        exact total_foldl rfl fun a x => congrArg (a.toBitVec + ·) (BitVec.setWidth_eq _).symm)]⟩

sum_lemmas UInt8 8
sum_lemmas UInt16 16
sum_lemmas UInt32 32
sum_lemmas UInt64 64

open Lean in
/-- The lemma about the change from one type to a wider one. -/
macro "wide_lemma" S:ident k:num T:ident m:num : command => do
  let f := mkIdent (S.getId ++ .mkSimple s!"to{T.getId}")
  `(theorem $(mkIdent (f.getId ++ `is_wide)) {n : Nat} {w : BitVec n} {A : Term $k .word} {a : $S} (h : n ≤ $k)
    (ha : Is (w.setWidth $k) a A) : Is (w.setWidth $m) ($f a) (A.widen $m true) :=
      ($(mkIdent (S.getId ++ .mkSimple s!"toBitVec_to{T.getId}")) a).trans (bits_widen h (by decide) (by decide) ha))

wide_lemma UInt8 8 UInt16 16
wide_lemma UInt8 8 UInt32 32
wide_lemma UInt8 8 UInt64 64
wide_lemma UInt16 16 UInt32 32
wide_lemma UInt16 16 UInt64 64
wide_lemma UInt32 32 UInt64 64

end Entry
