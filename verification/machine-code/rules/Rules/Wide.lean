import Rules.Total

/-!
# Smaller words inside wider ones

In a map from `UInt8` to `UInt32`, or in `(x.toUInt32 * 77 / 256).toUInt8`, words of several sizes follow each other. Here a term on `m` bits
stands for a word `a` of any type with at most `m` bits: its value is `a` with zeros above (`Wide`). An operation of the smaller type is the
wider one, and then the upper bits are cut off (`Op.wide`). `Sends` says of two arrays that the second is a chain over the first, as numbers.
This module imports nothing else, as `Term.lean`.
-/

namespace Entry

open Word

/-- `a` is the word that `A` means, with zeros above. -/
@[reducible] def Wide {α : Type} {k m : Nat} [Word α k] (v : BitVec m) (a : α) (A : Term m .word) : Prop := Stands true (A.den v) (bits a)

/-- The distance of a shift of `k` bits. -/
def Term.dist {m : Nat} (k : Nat) : Term m .word → Term m .word
  | .lit v => .lit (v % 2 ^ m % k)
  | b => if k = m then b else .bin .mod b (.lit k)

/-- The same low `k` bits, without a cut that they do not need. -/
def Term.loose {m : Nat} (k : Nat) : {j : Kind} → Term m j → Term m j
  | _, .bin op a b => match op, b with
    | .and, .lit v => if v = 2 ^ k - 1 then a else .bin .and a (.lit v)
    | op, b => .bin op a b
  | _, .ite c a b => .ite c (a.loose k) (b.loose k)
  | _, a => a

/-- The operation on words of `k` bits, on wider ones. -/
def Op.wide {m : Nat} (k : Nat) (op : Op) (a b : Term m .word) : Term m .word :=
  match op with
  | .add | .sub | .mul => Term.cut k m true (.bin op (a.loose k) (b.loose k))
  | .shl => Term.cut k m true (.bin .shl (a.loose k) (b.dist k))
  | .shr => .bin .shr a (b.dist k)
  | op => .bin op a b

section
variable {α β : Type} {k j m : Nat} [Word α k] [Word β j] {v : BitVec m} {a b : α} {A B : Term m .word} {C : Term m .cond}

theorem dist_den (h : k ≤ m) (h0 : 0 < k) (hb : Wide v b B) : ((B.dist k).den v).toNat % m = (bits b).toNat % k := by
  have lt : m < 2 ^ m := Nat.lt_two_pow_self
  have hb := (fits_toNat h).mp hb
  have := Nat.mod_lt (bits b).toNat h0
  unfold Term.dist
  split
  · rename_i n
    replace hb := (BitVec.toNat_ofNat ..).symm.trans hb
    refine (congrArg (· % m) (BitVec.toNat_ofNat ..)).trans ?_
    rw [hb, Nat.mod_eq_of_lt (show (bits b).toNat % k < 2 ^ m by omega), Nat.mod_eq_of_lt (by omega)]
  split
  · subst_vars; rw [hb]
  · show (B.den v % BitVec.ofNat m k).toNat % m = _
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ m by omega), hb, Nat.mod_eq_of_lt (by omega)]

theorem loose_den (h : k ≤ m) {w : BitVec k} : (A : Term m .word) → Stands false (A.den v) w → Stands false ((A.loose k).den v) w
  | .x, ha | .lit _, ha => ha
  | .bin op a b, ha => by
    unfold Term.loose
    split
    · split
      · rename_i u hu
        have pos := Nat.two_pow_pos k
        have le := Nat.pow_le_pow_right (show 0 < 2 by decide) h
        rw [fits_low] at ha ⊢
        rw [← ha, hu]
        show _ = (a.den v &&& BitVec.ofNat m (2 ^ k - 1)).toNat % _
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ m by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
      · exact ha
    · exact ha
  | .ite c a b, ha => by
    unfold Term.loose
    rw [Term.den] at ha ⊢
    cases hc : c.den v <;> simp only [hc, Bool.cond_true, Bool.cond_false] at ha ⊢
    · exact loose_den h b ha
    · exact loose_den h a ha

/-- **One operation.** -/
theorem wide_op (h : k ≤ m) (h0 : 0 < k) (op : Op) (ha : Wide v a A) (hb : Wide v b B) {c : α} (hc : bits c = op.den (bits a) (bits b)) :
    Wide v c (op.wide k A B) := by
  unfold Wide
  rw [hc]
  cases op with
  | add => exact cut_den h (fits_ring h .add (by simp) (loose_den h A (ha.low h)) (loose_den h B (hb.low h)))
  | sub => exact cut_den h (fits_ring h .sub (by simp) (loose_den h A (ha.low h)) (loose_den h B (hb.low h)))
  | mul => exact cut_den h (fits_ring h .mul (by simp) (loose_den h A (ha.low h)) (loose_den h B (hb.low h)))
  | div => exact fits_quot h .div (by simp) ha hb
  | mod => exact fits_quot h .mod (by simp) ha hb
  | and => exact fits_bits .and (by simp) ha hb
  | or => exact fits_bits .or (by simp) ha hb
  | xor => exact fits_bits .xor (by simp) ha hb
  | shl => exact cut_den h (fits_shl h (loose_den h A (ha.low h)) (dist_den h h0 hb))
  | shr => exact fits_shr h ha (dist_den h h0 hb)

theorem wide_x (x : α) : Wide ((bits x).setWidth m) x .x := rfl
theorem wide_is {a : β} {v : BitVec j} {A : Term j .word} (h : Is v a A) : Wide v a A :=
  (h.symm : A.den v = _).trans (BitVec.setWidth_eq _).symm
theorem is_wide {a : β} {v : BitVec j} {A : Term j .word} (h : Wide v a A) : Is v a A :=
  ((h : A.den v = _).trans (BitVec.setWidth_eq _)).symm
/-- What was read on words of the size of `a`. -/
theorem wide_widen {n : Nat} {w : BitVec n} {A : Term k .word} (h : n ≤ k) (h' : k ≤ m) (h0 : 0 < k) (ha : Is (w.setWidth k) a A) :
    Wide (w.setWidth m) a (A.widen m true) := (bits_widen h h' h0 ha).symm
theorem wide_lit (n : Nat) (h : k ≤ m) (hn : n % 2 ^ k = n) (ha : bits a = BitVec.ofNat k n) : Wide v a (.lit n) := by
  have := fits_lit h n (e := true)
  unfold Wide
  rw [ha]; rwa [hn] at this
theorem wide_not (h : k ≤ m) (ha : Wide v a A) {c : α} (hc : bits c = bits a ^^^ BitVec.ofNat k (2 ^ k - 1)) :
    Wide v c (.bin .xor A (.lit (2 ^ k - 1))) := by
  have pos := Nat.two_pow_pos k
  have := fits_lit h (2 ^ k - 1) (e := true)
  rw [Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ k by omega)] at this
  unfold Wide
  rw [hc]
  exact fits_bits .xor (by simp) ha this

/-- To more bits. -/
theorem wide_more {b : β} (h : k ≤ j) (hb : bits b = (bits a).setWidth j) (ha : Wide v a A) : Wide v b A := by
  show A.den v = (bits b).setWidth m
  rw [hb, again h]; exact ha
/-- To fewer bits. -/
theorem wide_less {b : β} (h : j ≤ k) (h' : k ≤ m) (hb : bits b = (bits a).setWidth j) (ha : Wide v a A) : Wide v b (A.cut j m true) := by
  refine cut_den (Nat.le_trans h h') (fits_low.mpr ?_)
  rw [(fits_toNat h').mp ha, hb, BitVec.toNat_setWidth]
theorem wide_nat {c : Nat} (h : k ≤ m) (hb : bits b = BitVec.ofNat k c) (hc : IsNat v c A) : Wide v b (A.cut k m true) := by
  refine cut_den h (fits_low.mpr ?_)
  rw [hb, BitVec.toNat_ofNat, ← show c = _ from hc]
theorem nat_wide (h : k ≤ m) (ha : Wide v a A) : IsNat v (bits a).toNat A := ((fits_toNat h).mp ha).symm

theorem wide_ite {p : Prop} {i : Decidable p} (hp : Says v p C) (ha : Wide v a A) (hb : Wide v b B) : Wide v (@ite α p i a b) (.ite C A B) := by
  unfold Wide Says at *
  rw [Term.den]
  cases h : C.den v <;> simp [h] at hp <;> simp [hp, ha, hb]
theorem wide_dite {p : Prop} {i : Decidable p} {a : p → α} {b : ¬p → α} (hp : Says v p C) (ha : ∀ h, Wide v (a h) A)
    (hb : ∀ h, Wide v (b h) B) : Wide v (@dite α p i a b) (.ite C A B) := by
  unfold Wide Says at *
  by_cases h : p
  · rw [dite_eq_left h]; simp [Term.den, hp.mp h, ha h]
  · rw [dite_eq_right h]; simp [Term.den, Bool.eq_false_of_ne_true fun e => h (hp.mpr e), hb h]
theorem wide_cond {c : Bool} (hc : Holds v c C) (ha : Wide v a A) (hb : Wide v b B) : Wide v (cond c a b) (.ite C A B) := by
  unfold Wide Holds at *
  rw [Term.den, ← hc]; cases c <;> assumption
theorem wide_symm {γ : Type} {c x : γ} (h : x = c) (ha : Wide v a A) : Wide v (@Eq.ndrec_symm γ c (fun _ => α) a x h) A := by
  cases h; exact ha

theorem says_wide (h : k ≤ m) (op : Cmp) {p : Prop} (hp : p ↔ op.den (bits a) (bits b) = true) (ha : Wide v a A) (hb : Wide v b B) :
    Says v p (.cmp op A B) := by
  unfold Says; rw [hp, Term.den, fits_cmp h op ha hb]
end

/-! ## The operations of each type of words -/

open Lean in
/-- The lemmas for one type. -/
macro "wide_lemmas" T:ident k:num : command => do
  let name (s : String) := mkIdent (T.getId ++ .mkSimple s)
  let mut out := #[]
  for (o, f) in [("add", "HAdd.hAdd"), ("sub", "HSub.hSub"), ("mul", "HMul.hMul"), ("div", "HDiv.hDiv"), ("mod", "HMod.hMod"),
      ("and", "HAnd.hAnd"), ("or", "HOr.hOr"), ("xor", "HXor.hXor"), ("shl", "HShiftLeft.hShiftLeft"), ("shr", "HShiftRight.hShiftRight")] do
    let (op, f) := (mkIdent (`Entry.Op ++ .mkSimple o), mkIdent f.toName)
    let proof ← if o == "shl" || o == "shr" then
        let f := mkIdent (T.getId ++ .mkSimple (if o == "shl" then "toBitVec_shiftLeft" else "toBitVec_shiftRight"))
        `(($f a b).trans (by simp [Op.den, bits]))
      else `(rfl)
    out := out.push (← `(theorem $(name s!"wide_{o}") {m : Nat} {v : BitVec m} {A B : Term m .word} {a b : $T} (h : $k ≤ m) (ha : Wide v a A)
      (hb : Wide v b B) : Wide v ($f a b : $T) (Op.wide $k $op A B) := wide_op h (by decide) $op ha hb $proof))
  out := out.push (← `(theorem $(name "wide_not") {m : Nat} {v : BitVec m} {A : Term m .word} {a : $T} (h : $k ≤ m) (ha : Wide v a A) :
    Wide v (~~~a : $T) (.bin .xor A (.lit (2 ^ $k - 1))) := Entry.wide_not h ha (BitVec.xor_allOnes (x := a.toBitVec)).symm))
  out := out.push (← `(theorem $(name "wide_of_nat") {m : Nat} {v : BitVec m} {A : Term m .word} {a : Nat} (h : $k ≤ m) (ha : IsNat v a A) :
    Wide v ($(mkIdent (T.getId ++ `ofNat)) a) (A.cut $k m true) := wide_nat h rfl ha))
  out := out.push (← `(theorem $(name "nat_wide") {m : Nat} {v : BitVec m} {A : Term m .word} {a : $T} (h : $k ≤ m) (ha : Wide v a A) :
    IsNat v a.toNat A := Entry.nat_wide h ha))
  out := out.push (← `(theorem $(name "wide_eq") {m : Nat} {v : BitVec m} {A B : Term m .word} {a b : $T} (h : $k ≤ m) (ha : Wide v a A)
    (hb : Wide v b B) : Says v (a = b) (.cmp .eq A B) :=
      says_wide h .eq (beq_iff_eq.trans ⟨word_inj, congrArg _⟩).symm ha hb))
  out := out.push (← `(theorem $(name "wide_lt") {m : Nat} {v : BitVec m} {A B : Term m .word} {a b : $T} (h : $k ≤ m) (ha : Wide v a A)
    (hb : Wide v b B) : Says v (a < b) (.cmp .lt A B) :=
      says_wide h .lt (p := a < b) (a := a) (b := b) (Iff.symm (decide_eq_true_iff (p := a.toBitVec.toNat < b.toBitVec.toNat))) ha hb))
  out := out.push (← `(theorem $(name "wide_le") {m : Nat} {v : BitVec m} {A B : Term m .word} {a b : $T} (h : $k ≤ m) (ha : Wide v a A)
    (hb : Wide v b B) : Says v (a ≤ b) (.cmp .le A B) :=
      says_wide h .le (p := a ≤ b) (a := a) (b := b) (Iff.symm (decide_eq_true_iff (p := a.toBitVec.toNat ≤ b.toBitVec.toNat))) ha hb))
  for (S, j) in [("UInt8", 8), ("UInt16", 16), ("UInt32", 32), ("UInt64", 64)] do
    if j != k.getNat then
      let to := mkIdent (T.getId ++ .mkSimple s!"to{S}")
      let e := mkIdent (T.getId ++ .mkSimple s!"toBitVec_to{S}")
      let j' := Syntax.mkNumLit (toString j)
      out := out.push (← if j < k.getNat then
          `(theorem $(name s!"wide_to{S}") {m : Nat} {v : BitVec m} {A : Term m .word} {a : $T} (h : $k ≤ m) (ha : Wide v a A) :
            Wide v ($to a) (A.cut $j' m true) := wide_less (by decide) h ($e a) ha)
        else `(theorem $(name s!"wide_to{S}") {m : Nat} {v : BitVec m} {A : Term m .word} {a : $T} (_ : $k ≤ m) (ha : Wide v a A) :
            Wide v ($to a) A := wide_more (by decide) ($e a) ha))
  return ⟨mkNullNode out⟩

wide_lemmas UInt8 8
wide_lemmas UInt16 16
wide_lemmas UInt32 32
wide_lemmas UInt64 64

/-! ## Chains -/

section
variable {α β γ : Type} {n k j : Nat} [Word α n] [Word β k] [Word γ j]

/-- The array of the same numbers. -/
def wide (xs : Array α) : Array UInt32 := xs.map fun x => word ((bits x).setWidth 32)

/-- **What a chain computes**: as numbers, `ys` is `emit c g` of `xs`. Different arrays of words of at most 32 bits are different as numbers. -/
@[reducible] def Sends (xs : Array α) (ys : Array β) (c : Term 32 .cond) (g : Term 32 .word) : Prop := wide ys = emit c g (wide xs)

theorem wide_inj (h : k ≤ 32) {xs ys : Array β} (e : wide xs = wide ys) : xs = ys := by
  refine Array.map_inj_right (fun x y e => ?_) |>.mp e
  have e := congrArg (fun u : UInt32 => (bits u).setWidth k) e
  simp only [bits_word] at e
  rw [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq, BitVec.setWidth_eq] at e
  exact word_inj e

variable {xs : Array α} {ys : Array β} {c d : Term 32 .cond} {g h : Term 32 .word}

theorem sends_self (xs : Array α) : Sends xs xs (.bool true) .x := emit_self (wide xs)

theorem sends_filter {p : β → Bool} (hy : Sends xs ys c g) (hp : ∀ y, Holds ((bits y).setWidth 32) (p y) d) :
    Sends xs (ys.filter p) (.and c (d.after g)) g := by
  refine Eq.trans ?_ (emit_filter (p := fun u : UInt32 => d.den (bits u)) hy fun _ => rfl)
  rw [wide, wide, Array.filter_map]
  congr 2
  funext y
  exact (hp y).trans (congrArg (Term.den · d) (bits_word (α := UInt32) _).symm)

theorem sends_map {f : β → γ} (hy : Sends xs ys c g) (hf : ∀ y, Wide ((bits y).setWidth 32) (f y) h) :
    Sends xs (ys.map f) c (h.after g) := by
  refine Eq.trans ?_ (emit_map (f := fun u : UInt32 => word (h.den (bits u))) hy fun _ => bits_word _)
  rw [wide, wide, Array.map_map, Array.map_map]
  congr 1
  funext y
  refine congrArg word ((hf y : h.den _ = _).symm.trans ?_)
  exact congrArg (Term.den · h) (bits_word (α := UInt32) _).symm

theorem total_wide {δ : Type} {m : Nat} [Word δ m] (h : k ≤ 32) (g : Term m .word) (i : Nat) (ys : Array β) :
    (total g i (wide ys) : δ) = total g i ys := by
  unfold total wide
  rw [Array.foldl_map]
  simp only [bits_word, again h]

/-- A sum after a chain. -/
theorem total_sends {δ : Type} {m : Nat} [Word δ m] {t : δ} {g : Term m .word} {h : Term 32 .word} {i : Nat} (n32 : n ≤ 32) (k32 : k ≤ 32)
    (hm : 32 ≤ m) (hy : Sends xs ys c h) (ht : t = total g i ys) :
    t = total (.ite (c.widen m true) (g.after (h.widen m true)) (.lit 0)) i xs := by
  rw [← total_wide k32] at ht
  rw [← total_wide n32]
  exact total_emit hm (by decide) hy ht
end

end Entry
