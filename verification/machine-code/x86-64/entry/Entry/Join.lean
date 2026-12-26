import Entry.Wide

/-!
# Loops that keep a minimum, a maximum, or the bits of words

`joined op g i xs` is `total` with another operation: `xor`, `and`, `or`, the smaller or the larger of two words. The operations have a word
that changes nothing (`Join.unit`), so a round that leaves the variable as it is, is a round too. `Gate.lean` proves with the lemmas
below that a loop of a program is `joined op g i`.
-/

namespace Entry

open Word

inductive Join where
  | xor | and | or | min | max
  deriving Repr, DecidableEq

def Join.den {n : Nat} : Join → BitVec n → BitVec n → BitVec n
  | .xor, a, b => a ^^^ b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .min, a, b => if a.ult b then a else b
  | .max, a, b => if a.ult b then b else a

/-- The word that changes nothing. -/
def Join.unit (n : Nat) : Join → Nat
  | .and | .min => 2 ^ n - 1
  | _ => 0

/-- The operation in a term. -/
def Join.term {n : Nat} : Join → Term n .word → Term n .word → Term n .word
  | .xor, a, b => .bin .xor a b
  | .and, a, b => .bin .and a b
  | .or, a, b => .bin .or a b
  | .min, a, b => .ite (.cmp .lt a b) a b
  | .max, a, b => .ite (.cmp .lt a b) b a

section
variable {n m : Nat} (op : Join)

theorem Join.min_nat (a b : BitVec n) : (Join.den .min a b).toNat = Nat.min a.toNat b.toNat := by
  simp only [Join.den, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, ite_true]; exact (Nat.min_eq_left (Nat.le_of_lt h)).symm
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact (Nat.min_eq_right (Nat.le_of_not_lt h)).symm
theorem Join.max_nat (a b : BitVec n) : (Join.den .max a b).toNat = Nat.max a.toNat b.toNat := by
  simp only [Join.den, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, ite_true]; exact (Nat.max_eq_right (Nat.le_of_lt h)).symm
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact (Nat.max_eq_left (Nat.le_of_not_lt h)).symm

theorem Join.comm (a b : BitVec n) : op.den a b = op.den b a := by
  cases op with
  | xor => exact BitVec.xor_comm _ _
  | and => exact BitVec.and_comm _ _
  | or => exact BitVec.or_comm _ _
  | min => apply BitVec.eq_of_toNat_eq; rw [Join.min_nat, Join.min_nat]; exact Nat.min_comm _ _
  | max => apply BitVec.eq_of_toNat_eq; rw [Join.max_nat, Join.max_nat]; exact Nat.max_comm _ _

theorem Join.assoc (a b c : BitVec n) : op.den (op.den a b) c = op.den a (op.den b c) := by
  cases op with
  | xor => exact BitVec.xor_assoc _ _ _
  | and => exact BitVec.and_assoc _ _ _
  | or => exact BitVec.or_assoc _ _ _
  | min => apply BitVec.eq_of_toNat_eq; simp only [Join.min_nat]; exact Nat.min_assoc _ _ _
  | max => apply BitVec.eq_of_toNat_eq; simp only [Join.max_nat]; exact Nat.max_assoc _ _ _

instance : Std.Commutative (op.den (n := n)) := ⟨op.comm⟩
instance : Std.Associative (op.den (n := n)) := ⟨op.assoc⟩

theorem Join.unit_right (a : BitVec n) : op.den a (BitVec.ofNat n (op.unit n)) = a := by
  have ones : BitVec.ofNat n (2 ^ n - 1) = BitVec.allOnes n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos n; omega)]
  have top : (BitVec.allOnes n).toNat = 2 ^ n - 1 := BitVec.toNat_allOnes
  have := a.isLt
  cases op with
  | xor => exact BitVec.xor_zero
  | and => exact ones ▸ BitVec.and_allOnes
  | or => exact BitVec.or_zero
  | min => apply BitVec.eq_of_toNat_eq; rw [Join.min_nat, unit, ones, top]; exact Nat.min_eq_left (by omega)
  | max => apply BitVec.eq_of_toNat_eq; rw [Join.max_nat, show unit n .max = 0 from rfl, BitVec.toNat_ofNat, Nat.zero_mod]; exact Nat.max_eq_left (Nat.zero_le _)

/-- With zeros above, all of them are the same on wider words. -/
theorem Join.den_wide (h : n ≤ m) (a b : BitVec n) : op.den (a.setWidth m) (b.setWidth m) = (op.den a b).setWidth m := by
  have e : (a.setWidth m).ult (b.setWidth m) = a.ult b := by simp only [BitVec.ult, BitVec.toNat_setWidth_of_le h]
  cases op with
  | xor => exact BitVec.setWidth_xor.symm
  | and => exact BitVec.setWidth_and.symm
  | or => exact BitVec.setWidth_or.symm
  | min | max => simp only [den, e]; cases a.ult b <;> rfl

theorem Join.term_den (a b : Term n .word) (x : BitVec n) : (op.term a b).den x = op.den (a.den x) (b.den x) := by
  cases op with
  | xor | and | or => rfl
  | min | max => simp only [term, Term.den, Cmp.den, den]; cases BitVec.ult _ _ <;> rfl
end

section
variable {α β : Type} {n m : Nat} [Word α n] [Word β m] {op : Join}

/-- **What a loop with `op` computes**: `op` of `i` and `g` of all elements. -/
def joined (op : Join) (g : Term m .word) (i : Nat) (xs : Array α) : β :=
  word (xs.foldl (fun a x => op.den a (g.den ((bits x).setWidth m))) (BitVec.ofNat m i))

/-- One round: `s` is `a` and what `G` means for the element. -/
@[reducible] def Joins (op : Join) (v : BitVec m) (s a : β) (G : Term m .word) : Prop := bits s = op.den (bits a) (G.den v)
/-- One round of a `for` loop, which does not end it. -/
@[reducible] def Goes_on (op : Join) (v : BitVec m) (e : Id (ForInStep β)) (a : β) (G : Term m .word) : Prop := ∃ s, e = ForInStep.yield s ∧ Joins op v s a G

theorem joined_list {f : β → α → β} {g : Term m .word} (hf : ∀ a x, Joins op ((bits x).setWidth m) (f a x) a g) (l : List α) (i : β) :
    l.foldl f i = word (l.foldl (fun a x => op.den a (g.den ((bits x).setWidth m))) (bits i)) := by
  induction l generalizing i with
  | nil => exact (word_bits i).symm
  | cons x l ih => rw [List.foldl, List.foldl, ih, hf]

theorem joined_foldl {f : β → α → β} {g : Term m .word} {xs : Array α} {i : β} {k : Nat} (hi : bits i = BitVec.ofNat m k)
    (hf : ∀ a x, Joins op ((bits x).setWidth m) (f a x) a g) : xs.foldl f i = joined op g k xs := by
  rw [joined, ← Array.foldl_toList, ← Array.foldl_toList, joined_list hf, hi]

theorem joined_forIn {f : α → β → Id (ForInStep β)} {g : Term m .word} {xs : Array α} {i : β} {k : Nat} (hi : bits i = BitVec.ofNat m k)
    (hf : ∀ x a, Goes_on op ((bits x).setWidth m) (f x a) a g) : (forIn xs i f : Id β) = (joined op g k xs : β) := by
  have e : f = fun x a => pure (ForInStep.yield (word (op.den (bits a) (g.den ((bits x).setWidth m))))) := by
    funext x a
    obtain ⟨s, h, h'⟩ := hf x a
    rw [h, ← h', word_bits]; rfl
  refine (congrArg (fun f => (forIn xs i f : Id β)) e).trans ?_
  refine (Array.idRun_forIn_yield_eq_foldl (xs := xs) (fun x (a : β) => (word (op.den (bits a) (g.den ((bits x).setWidth m))) : β)) i).trans ?_
  exact joined_foldl hi fun a x => bits_word (α := β) _

/-- After a filter and a map. -/
theorem joined_emit {ys xs : Array α} {c : Term n .cond} {h : Term n .word} {g : Term m .word} {i : Nat} {t : β} (nm : n ≤ m) (h0 : 0 < n)
    (hy : ys = emit c h xs) (ht : t = joined op g i ys) :
    t = joined op (.ite (c.widen m true) (g.after (h.widen m true)) (.lit (op.unit m))) i xs := by
  subst ht hy
  rw [joined, joined, emit, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, Array.toList_filter]
  generalize BitVec.ofNat m i = a
  congr 1
  induction xs.toList generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl, ← ih, Term.den, widen_cond nm h0, Term.after_den, widen_word nm h0]
    cases hc : c.den (bits x)
    · rw [List.filter_cons_of_neg (by rw [hc]; decide)]
      show _ = List.foldl _ (op.den a (BitVec.ofNat m (op.unit m))) _
      rw [op.unit_right]
    · rw [List.filter_cons_of_pos (by exact hc), List.map_cons, List.foldl, bits_word]
      rfl

/-! ## One round -/

variable {v : BitVec m} {s t a e : β} {G E : Term m .word}

theorem joins_same : Joins op v a a (.lit (op.unit m)) := (op.unit_right _).symm

theorem joins_ite {p : Prop} {i : Decidable p} {C : Term m .cond} (hp : Says v p C) (hs : Joins op v s a G) (ht : Joins op v t a E) :
    Joins op v (@ite β p i s t) a (.ite C G E) := by
  unfold Joins Says at *
  rw [Term.den]
  cases h : C.den v <;> simp [h] at hp <;> simp [hp, hs, ht]
theorem joins_dite {p : Prop} {i : Decidable p} {C : Term m .cond} {s : p → β} {t : ¬p → β} (hp : Says v p C)
    (hs : ∀ h, Joins op v (s h) a G) (ht : ∀ h, Joins op v (t h) a E) : Joins op v (@dite β p i s t) a (.ite C G E) := by
  unfold Joins Says at *
  by_cases h : p
  · rw [dite_eq_left h, hs h]; simp [Term.den, hp.mp h]
  · rw [dite_eq_right h, ht h]; simp [Term.den, Bool.eq_false_of_ne_true fun e => h (hp.mpr e)]
theorem joins_symm {γ : Type} {c x : γ} (h : x = c) (hs : Joins op v s a G) :
    Joins op v (@Eq.ndrec_symm γ c (fun _ => β) s x h) a G := by
  cases h; exact hs

/-! Tests that ask for the variable of the loop -/

theorem joins_cond {c : Bool} (h : Joins op v (if c = true then s else t) a G) : Joins op v (cond c s t) a G := by
  cases c <;> exact h
/-- `>` and `≥`, as `<` and `≤`. These are lemmas, for the kernel may else compare the two tests by the numbers in them, and a product with a
large constant has no end there. -/
theorem joins_gt {γ : Type} [LT γ] {x y : γ} {i : Decidable (x > y)} (h : Joins op v (@ite β (y < x) i s t) a G) :
    Joins op v (@ite β (x > y) i s t) a G := h
theorem joins_ge {γ : Type} [LE γ] {x y : γ} {i : Decidable (x ≥ y)} (h : Joins op v (@ite β (y ≤ x) i s t) a G) :
    Joins op v (@ite β (x ≥ y) i s t) a G := h
theorem joins_plain {p : Prop} {i : Decidable p} (h : Joins op v (if p then s else t) a G) :
    Joins op v (@dite β p i (fun _ => s) (fun _ => t)) a G := by
  by_cases q : p <;> simp only [q, ite_true, ite_false, dite_true, dite_false] at h ⊢ <;> exact h
theorem joins_decide {p : Prop} {i : Decidable p} {j : Decidable (decide p = true)} (h : Joins op v (if p then s else t) a G) :
    Joins op v (@ite β (decide p = true) j s t) a G := by
  by_cases q : p <;> simp only [q, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> exact h
theorem joins_not {p : Prop} {i : Decidable p} {j : Decidable (¬p)} (h : Joins op v (if p then t else s) a G) :
    Joins op v (@ite β (¬p) j s t) a G := by
  by_cases q : p <;> simp only [q, not_true, not_false_eq_true, ite_true, ite_false] at h ⊢ <;> exact h
theorem joins_bnot {b : Bool} {j : Decidable ((!b) = true)} (h : Joins op v (if b = true then t else s) a G) :
    Joins op v (@ite β ((!b) = true) j s t) a G := by
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> exact h
theorem joins_and {p q : Prop} {i : Decidable q} {j : Decidable (p ∧ q)} {C : Term m .cond} (hp : Says v p C)
    (h : Joins op v (if q then s else a) a G) : Joins op v (@ite β (p ∧ q) j s a) a (.ite C G (.lit (op.unit m))) := by
  unfold Joins Says at *
  rw [Term.den]
  cases e : C.den v
  · have : ¬p := fun h => by rw [hp.mp h] at e; cases e
    simp only [this, false_and, ite_false]; exact (op.unit_right _).symm
  · simp only [hp.mpr e, true_and]; exact h
theorem joins_and' {p q : Prop} {i : Decidable p} {j : Decidable (p ∧ q)} {C : Term m .cond} (hq : Says v q C)
    (h : Joins op v (if p then s else a) a G) : Joins op v (@ite β (p ∧ q) j s a) a (.ite C G (.lit (op.unit m))) := by
  have := @joins_and β m _ op v s a G q p i (@instDecidableAnd _ _ (Classical.propDecidable _) i) C hq h
  simp only [And.comm] at this ⊢; exact this
theorem joins_band {b d : Bool} {j : Decidable ((b && d) = true)} (h : Joins op v (if b = true ∧ d = true then s else t) a G) :
    Joins op v (@ite β ((b && d) = true) j s t) a G := by
  simp only [Bool.and_eq_true]; exact h

theorem term_right (hs : Joins op v s a G) (he : Is v e E) : op.den (bits s) (bits e) = op.den (bits a) ((op.term G E).den v) := by
  rw [show bits s = _ from hs, show bits e = _ from he, op.term_den, op.assoc]
theorem term_left (he : Is v e E) (hs : Joins op v s a G) : op.den (bits e) (bits s) = op.den (bits a) ((op.term G E).den v) := by
  rw [op.comm]; exact term_right hs he

/-! A round of a `for` loop that does not end it, as the value that it goes on with -/

variable {s' t' : Id (ForInStep β)}

theorem value_ite {p : Prop} {i : Decidable p} (hs : s' = ForInStep.yield s) (ht : t' = ForInStep.yield t) :
    @ite _ p i s' t' = ForInStep.yield (@ite β p i s t) := by rw [hs, ht]; split <;> rfl
theorem value_dite {p : Prop} {i : Decidable p} {s' : p → Id (ForInStep β)} {t' : ¬p → Id (ForInStep β)} {s : p → β} {t : ¬p → β}
    (hs : ∀ h, s' h = ForInStep.yield (s h)) (ht : ∀ h, t' h = ForInStep.yield (t h)) :
    @dite _ p i s' t' = ForInStep.yield (@dite β p i s t) := by
  by_cases h : p
  · rw [dite_eq_left h, dite_eq_left h, hs]
  · rw [dite_eq_right h, dite_eq_right h, ht]
theorem value_cond {c : Bool} (hs : s' = ForInStep.yield s) (ht : t' = ForInStep.yield t) :
    cond c s' t' = ForInStep.yield (cond c s t) := by rw [hs, ht]; cases c <;> rfl
theorem value_symm {γ : Type} {c x : γ} (h : x = c) (hs : s' = ForInStep.yield s) :
    @Eq.ndrec_symm γ c (fun _ => Id (ForInStep β)) s' x h = ForInStep.yield s := by cases h; exact hs
theorem goes_on {e : Id (ForInStep β)} (h : e = ForInStep.yield s) (hs : Joins op v s a G) : Goes_on op v e a G := ⟨s, h, hs⟩

/-- The number of elements, as a word. -/
theorem size_total {xs : Array α} {k : β} (h : bits k = BitVec.ofNat m xs.size) : k = total (.lit 1) 0 xs := by
  refine word_inj (h.trans ?_)
  rw [total, bits_word, ← Array.foldl_toList, ← Array.length_toList]
  have : ∀ (l : List α) (a : Nat), BitVec.ofNat m (a + l.length) = l.foldl (fun a _ => a + BitVec.ofNat m 1) (BitVec.ofNat m a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons x l ih =>
      intro a
      rw [List.foldl, ← BitVec.ofNat_add, ← ih, List.length_cons, Nat.add_comm l.length 1, Nat.add_assoc]
  exact (congrArg _ (Nat.zero_add _).symm).trans (this xs.toList 0)
theorem count_total {xs : Array α} {p : α → Bool} {k : β} (h : bits k = BitVec.ofNat m (xs.countP p)) :
    k = total (.lit 1) 0 (xs.filter p) := size_total (h.trans (by rw [Array.countP_eq_size_filter]))
end

section
variable {α β : Type} {n k : Nat} [Word α n] [Word β k] {xs : Array α} {ys : Array β} {c : Term 32 .cond} {op : Join}

theorem joined_wide {δ : Type} {m : Nat} [Word δ m] (h : k ≤ 32) (g : Term m .word) (i : Nat) (ys : Array β) :
    (joined op g i (wide ys) : δ) = joined op g i ys := by
  unfold joined wide
  rw [Array.foldl_map]
  simp only [bits_word, again h]

/-- After a chain. -/
theorem joined_sends {δ : Type} {m : Nat} [Word δ m] {t : δ} {g : Term m .word} {h : Term 32 .word} {i : Nat} (n32 : n ≤ 32) (k32 : k ≤ 32)
    (hm : 32 ≤ m) (hy : Sends xs ys c h) (ht : t = joined op g i ys) :
    t = joined op (.ite (c.widen m true) (g.after (h.widen m true)) (.lit (op.unit m))) i xs := by
  rw [← joined_wide k32] at ht
  rw [← joined_wide n32]
  exact joined_emit hm (by decide) hy ht
end

open Lean in
/-- The lemmas of one type. -/
macro "join_lemmas" T:ident n:num : command => do
  let mut out := #[]
  let name (s : String) := mkIdent (T.getId ++ .mkSimple s)
  for (o, h) in [("xor", "HXor.hXor"), ("and", "HAnd.hAnd"), ("or", "HOr.hOr")] do
    let (op, f) := (mkIdent (`Entry.Join ++ .mkSimple o), mkIdent h.toName)
    out := out.push (← `(theorem $(name s!"{o}_right") {v : BitVec $n} {G E : Term $n .word} {s a e : $T} (hs : Joins $op v s a G)
      (he : Is v e E) : Joins $op v ($f s e : $T) a (($op).term G E) := term_right hs he))
    out := out.push (← `(theorem $(name s!"{o}_left") {v : BitVec $n} {G E : Term $n .word} {s a e : $T} (he : Is v e E)
      (hs : Joins $op v s a G) : Joins $op v ($f e s : $T) a (($op).term G E) := term_left he hs))
    out := out.push (← `(theorem $(name s!"{o}_alone_right") {v : BitVec $n} {E : Term $n .word} {a e : $T} (he : Is v e E) :
      Joins $op v ($f a e : $T) a E := congrArg (Join.den $op (bits a)) (show bits e = _ from he)))
    out := out.push (← `(theorem $(name s!"{o}_alone_left") {v : BitVec $n} {E : Term $n .word} {a e : $T} (he : Is v e E) :
      Joins $op v ($f e a : $T) a E := (Join.comm $op (bits e) (bits a)).trans (congrArg (Join.den $op (bits a)) (show bits e = _ from he))))
  -- `if a < e then e else a` and the seven others
  for (o, less) in [("min", true), ("max", false)] do
    let op := mkIdent (`Entry.Join ++ .mkSimple o)
    for (r, strict) in [("lt", true), ("le", false)] do
      for first in [true, false] do
        let (l, h) ← if first then pure (← `(a), ← `(e)) else pure (← `(e), ← `(a))
        let (x, y) := if less then (l, h) else (h, l)
        let p ← if strict then `($l < $h) else `($l ≤ $h)
        let nat := mkIdent (`Entry.Join ++ .mkSimple s!"{o}_nat")
        out := out.push (← `(theorem $(name s!"{o}_{r}_{if first then "right" else "left"}") {v : BitVec $n} {E : Term $n .word} {a e : $T}
          {i : Decidable $p} (he : Is v e E) : Joins $op v (@ite $T $p i $x $y) a E := by
            unfold Is Joins at *
            rw [← he]
            apply BitVec.eq_of_toNat_eq
            rw [$nat:ident]
            by_cases q : $p
            · have q' := q
              simp only [q, ite_true]
              rw [$(mkIdent (T.getId ++ (if strict then `lt_iff_toNat_lt else `le_iff_toNat_le))):ident] at q'
              show _ = _
              simp only [Nat.min_def, Nat.max_def, bits] at q' ⊢
              split <;> simp only [$(mkIdent (T.getId ++ `toNat_toBitVec)):ident] at * <;> omega
            · have q' := q
              simp only [q, ite_false]
              rw [$(mkIdent (T.getId ++ (if strict then `lt_iff_toNat_lt else `le_iff_toNat_le))):ident] at q'
              show _ = _
              simp only [Nat.min_def, Nat.max_def, bits] at q' ⊢
              split <;> simp only [$(mkIdent (T.getId ++ `toNat_toBitVec)):ident] at * <;> omega))
    let nat := mkIdent (`Entry.Join ++ .mkSimple s!"{o}_nat")
    let f := mkIdent (if less then `Min.min else `Max.max)
    out := out.push (← `(theorem $(name s!"{o}_call") (s e : $T) : bits ($f s e : $T) = Join.den $op (bits s) (bits e) := by
      apply BitVec.eq_of_toNat_eq
      rw [$nat:ident]
      show (@ite $T (s ≤ e) _ _ _).toBitVec.toNat = _
      by_cases q : s ≤ e
      · have q' := q
        simp only [q, ite_true]
        rw [$(mkIdent (T.getId ++ `le_iff_toNat_le)):ident] at q'
        simp only [Nat.min_def, Nat.max_def, bits] at q' ⊢
        split <;> simp only [$(mkIdent (T.getId ++ `toNat_toBitVec)):ident] at * <;> omega
      · have q' := q
        simp only [q, ite_false]
        rw [$(mkIdent (T.getId ++ `le_iff_toNat_le)):ident] at q'
        simp only [Nat.min_def, Nat.max_def, bits] at q' ⊢
        split <;> simp only [$(mkIdent (T.getId ++ `toNat_toBitVec)):ident] at * <;> omega))
    let call := name s!"{o}_call"
    out := out.push (← `(theorem $(name s!"{o}_right") {v : BitVec $n} {G E : Term $n .word} {s a e : $T} (hs : Joins $op v s a G)
      (he : Is v e E) : Joins $op v ($f s e : $T) a (($op).term G E) := ($call s e).trans (term_right hs he)))
    out := out.push (← `(theorem $(name s!"{o}_left") {v : BitVec $n} {G E : Term $n .word} {s a e : $T} (he : Is v e E)
      (hs : Joins $op v s a G) : Joins $op v ($f e s : $T) a (($op).term G E) := ($call e s).trans (term_left he hs)))
    out := out.push (← `(theorem $(name s!"{o}_alone_right") {v : BitVec $n} {E : Term $n .word} {a e : $T} (he : Is v e E) :
      Joins $op v ($f a e : $T) a E := ($call a e).trans (congrArg (Join.den $op (bits a)) (show bits e = _ from he))))
    out := out.push (← `(theorem $(name s!"{o}_alone_left") {v : BitVec $n} {E : Term $n .word} {a e : $T} (he : Is v e E) :
      Joins $op v ($f e a : $T) a E := ($call e a).trans ((Join.comm $op (bits e) (bits a)).trans
        (congrArg (Join.den $op (bits a)) (show bits e = _ from he)))))
  return ⟨mkNullNode out⟩

join_lemmas UInt8 8
join_lemmas UInt16 16
join_lemmas UInt32 32
join_lemmas UInt64 64

end Entry
