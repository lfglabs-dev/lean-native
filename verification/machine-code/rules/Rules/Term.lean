/-!
# Terms: what a test and a body of a user's loop may say

A `Term n k` is an expression over one word `x` of `n` bits: a word again, or a condition. `Term.den` is its meaning, in bit vectors.
`emit c g xs` is the ordinary Lean function that keeps the elements of an array for which `c` holds and gives `g` of each.

`Gate.lean` finds the terms of a function of a program, and proves with the lemmas below that the function is `emit c g`. This module imports
nothing, because it is loaded next to the modules of the program.
-/

namespace Entry

inductive Kind where
  | word | cond

/-- The words of `n` bits, or the truth values. -/
@[reducible] def Kind.T (n : Nat) : Kind → Type
  | .word => BitVec n
  | .cond => Bool

inductive Op where
  | add | sub | mul | div | mod | and | or | xor | shl | shr
  deriving Repr, DecidableEq

inductive Cmp where
  | eq | ne | lt | le
  deriving Repr, DecidableEq

inductive Term (n : Nat) : Kind → Type where
  /-- The element of the array. -/
  | x : Term n .word
  | lit (v : Nat) : Term n .word
  | bin (op : Op) (a b : Term n .word) : Term n .word
  | ite (c : Term n .cond) (a b : Term n .word) : Term n .word
  | bool (b : Bool) : Term n .cond
  | cmp (op : Cmp) (a b : Term n .word) : Term n .cond
  | and (a b : Term n .cond) : Term n .cond
  | or (a b : Term n .cond) : Term n .cond
  | not (a : Term n .cond) : Term n .cond
  deriving Repr, DecidableEq

/-- As the operations of `UInt32`: modulo `2^n`; a quotient by 0 is 0; a shift takes the distance modulo `n`. -/
def Op.den {n : Nat} : Op → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b.toNat % n)
  | .shr, a, b => a >>> (b.toNat % n)

def Cmp.den {n : Nat} : Cmp → BitVec n → BitVec n → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => a.ult b
  | .le, a, b => a.ule b

def Term.den {n : Nat} (x : BitVec n) : {k : Kind} → Term n k → k.T n
  | _, .x => x
  | _, .lit v => BitVec.ofNat n v
  | _, .bin op a b => op.den (a.den x) (b.den x)
  | _, .ite c a b => bif c.den x then a.den x else b.den x
  | _, .bool b => b
  | _, .cmp op a b => op.den (a.den x) (b.den x)
  | _, .and a b => a.den x && b.den x
  | _, .or a b => a.den x || b.den x
  | _, .not a => !a.den x

/-- The term `g` with `f` for `x`: `g` after `f`. -/
def Term.after {n : Nat} : {k : Kind} → Term n k → Term n .word → Term n k
  | _, .x, f => f
  | _, .lit v, _ => .lit v
  | _, .bin op a b, f => .bin op (a.after f) (b.after f)
  | _, .ite c a b, f => .ite (c.after f) (a.after f) (b.after f)
  | _, .bool b, _ => .bool b
  | _, .cmp op a b, f => .cmp op (a.after f) (b.after f)
  | _, .and a b, f => .and (a.after f) (b.after f)
  | _, .or a b, f => .or (a.after f) (b.after f)
  | _, .not a, f => .not (a.after f)

theorem Term.after_den {n : Nat} (f : Term n .word) (x : BitVec n) {k : Kind} (g : Term n k) :
    (g.after f).den x = g.den (f.den x) := by
  induction g with
  | x | lit | bool => rfl
  | bin _ _ _ h1 h2 | cmp _ _ _ h1 h2 | and _ _ h1 h2 | or _ _ h1 h2 => simp only [Term.after, Term.den, h1, h2]
  | ite _ _ _ h1 h2 h3 => simp only [Term.after, Term.den, h1, h2, h3]
  | not _ h => simp only [Term.after, Term.den, h]

/-! ## Machine words -/

/-- The types of machine words. -/
class Word (α : Type) (n : outParam Nat) where
  bits : α → BitVec n
  word : BitVec n → α
  bits_word : ∀ v, bits (word v) = v
  word_bits : ∀ a, word (bits a) = a

instance : Word UInt8 8 := ⟨UInt8.toBitVec, UInt8.ofBitVec, fun _ => rfl, fun _ => rfl⟩
instance : Word UInt16 16 := ⟨UInt16.toBitVec, UInt16.ofBitVec, fun _ => rfl, fun _ => rfl⟩
instance : Word UInt32 32 := ⟨UInt32.toBitVec, UInt32.ofBitVec, fun _ => rfl, fun _ => rfl⟩
instance : Word UInt64 64 := ⟨UInt64.toBitVec, UInt64.ofBitVec, fun _ => rfl, fun _ => rfl⟩

open Word

variable {α : Type} {n : Nat} [Word α n]

theorem word_inj {a b : α} (h : bits a = bits b) : a = b := by rw [← word_bits a, h, word_bits]

/-- **What a loop over an array computes**: `g` of the elements for which `c` holds, in order. -/
def emit (c : Term n .cond) (g : Term n .word) (xs : Array α) : Array α :=
  (xs.filter fun x => c.den (bits x)).map fun x => word (g.den (bits x))

/-! ## Loops over arrays -/

/-- `a` is the word that `A` means for the element with bits `v`. This and the relations after it are not `abbrev`: the kernel would unfold them
before it compares their arguments, and would then compute the `if`s in them, with constants as unary numbers. -/
@[reducible] def Is (v : BitVec n) (a : α) (A : Term n .word) : Prop := bits a = A.den v
@[reducible] def Holds (v : BitVec n) (b : Bool) (C : Term n .cond) : Prop := b = C.den v
@[reducible] def Says (v : BitVec n) (p : Prop) (C : Term n .cond) : Prop := p ↔ C.den v = true
@[reducible] def IsNat (v : BitVec n) (a : Nat) (A : Term n .word) : Prop := a = (A.den v).toNat

theorem emit_self (xs : Array α) : xs = emit (.bool true) .x xs := by
  have : (fun x : α => word (n := n) (Term.den (bits x) .x)) = id := funext fun x => word_bits x
  rw [emit, this, Array.map_id, show (fun x : α => Term.den (bits x) (.bool true)) = fun _ => true from rfl]
  exact (Array.filter_eq_self.mpr fun _ _ => rfl).symm

theorem emit_filter {xs ys : Array α} {p : α → Bool} {c d : Term n .cond} {g : Term n .word} (hy : ys = emit c g xs)
    (hp : ∀ x, Holds (bits x) (p x) d) : ys.filter p = emit (.and c (d.after g)) g xs := by
  rw [hy, emit, emit, Array.filter_map, Array.filter_filter]
  refine congrArg _ (congrArg (Array.filter · xs) (funext fun x => ?_))
  show (p (word _) && _) = (_ && _)
  rw [hp, bits_word, Term.after_den, Bool.and_comm]

theorem emit_map {xs ys : Array α} {f : α → α} {c : Term n .cond} {g h : Term n .word} (hy : ys = emit c g xs)
    (hf : ∀ x, Is (bits x) (f x) h) : ys.map f = emit c (h.after g) xs := by
  rw [hy, emit, emit, Array.map_map]
  congr 1
  funext x
  refine word_inj ?_
  rw [Function.comp, hf, bits_word, bits_word, Term.after_den]

/-! ## Words -/

section
variable {v : BitVec n} {A B : Term n .word} {C D : Term n .cond}

theorem is_x (x : α) : Is (bits x) x (.x : Term n .word) := rfl

theorem is_ite {p : Prop} {i : Decidable p} {a b : α} (hp : Says v p C) (ha : Is v a A) (hb : Is v b B) :
    Is v (@ite α p i a b) (.ite C A B) := by
  unfold Is Says at *
  rw [Term.den, ← ha, ← hb]
  cases h : C.den v <;> simp [h] at hp <;> simp [hp]

theorem is_dite {p : Prop} {i : Decidable p} {a : p → α} {b : ¬p → α} (hp : Says v p C) (ha : ∀ h, Is v (a h) A) (hb : ∀ h, Is v (b h) B) :
    Is v (@dite α p i a b) (.ite C A B) := by
  unfold Is Says at *
  by_cases h : p
  · rw [dite_eq_left h, ha h]; simp [Term.den, hp.mp h]
  · rw [dite_eq_right h, hb h]; simp [Term.den, Bool.eq_false_of_ne_true fun e => h (hp.mpr e)]

/-- What `match` on a literal does with a branch. -/
theorem is_symm {γ : Type} {c x : γ} {a : α} (h : x = c) (ha : Is v a A) : Is v (@Eq.ndrec_symm γ c (fun _ => α) a x h) A := by
  cases h; exact ha

theorem is_cond {c : Bool} {a b : α} (hc : Holds v c C) (ha : Is v a A) (hb : Is v b B) :
    Is v (cond c a b) (.ite C A B) := by
  unfold Is Holds at *
  rw [Term.den, ← ha, ← hb, ← hc]; cases c <;> rfl

/-! ## Conditions -/

theorem holds_bool (b : Bool) : Holds v b (.bool b) := rfl
theorem holds_and {a b : Bool} (ha : Holds v a C) (hb : Holds v b D) : Holds v (a && b) (.and C D) := by
  unfold Holds at *; rw [ha, hb]; rfl
theorem holds_or {a b : Bool} (ha : Holds v a C) (hb : Holds v b D) : Holds v (a || b) (.or C D) := by
  unfold Holds at *; rw [ha, hb]; rfl
theorem holds_not {a : Bool} (ha : Holds v a C) : Holds v (!a) (.not C) := by unfold Holds at *; rw [ha]; rfl
theorem holds_decide {p : Prop} {i : Decidable p} (h : Says v p C) : Holds v (@decide p i) C := by
  unfold Holds Says at *; rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact h
theorem holds_ite {p : Prop} {i : Decidable p} {a b : Bool} {F : Term n .cond} (hp : Says v p C) (ha : Holds v a D) (hb : Holds v b F) :
    Holds v (@ite Bool p i a b) (.or (.and C D) (.and (.not C) F)) := by
  unfold Holds Says at *
  simp only [Term.den, ← ha, ← hb]
  cases h : C.den v <;> simp [h] at hp <;> simp [hp]
theorem holds_dite {p : Prop} {i : Decidable p} {a : p → Bool} {b : ¬p → Bool} {F : Term n .cond} (hp : Says v p C)
    (ha : ∀ h, Holds v (a h) D) (hb : ∀ h, Holds v (b h) F) : Holds v (@dite Bool p i a b) (.or (.and C D) (.and (.not C) F)) := by
  unfold Holds Says at *
  by_cases h : p
  · rw [dite_eq_left h, ha h]; simp [Term.den, hp.mp h]
  · rw [dite_eq_right h, hb h]; simp [Term.den, Bool.eq_false_of_ne_true fun e => h (hp.mpr e)]
theorem holds_symm {γ : Type} {c x : γ} {a : Bool} (h : x = c) (ha : Holds v a C) :
    Holds v (@Eq.ndrec_symm γ c (fun _ => Bool) a x h) C := by
  cases h; exact ha
theorem holds_cond {c a b : Bool} {F : Term n .cond} (hc : Holds v c C) (ha : Holds v a D) (hb : Holds v b F) :
    Holds v (cond c a b) (.or (.and C D) (.and (.not C) F)) := by
  unfold Holds at *
  simp only [Term.den, ← ha, ← hb, ← hc]; cases c <;> simp
theorem holds_beq {a b : Bool} (ha : Holds v a C) (hb : Holds v b D) :
    Holds v (a == b) (.or (.and C D) (.and (.not C) (.not D))) := by
  unfold Holds at *
  simp only [Term.den, ← ha, ← hb]; cases a <;> cases b <;> rfl
theorem holds_bne {a b : Bool} (ha : Holds v a C) (hb : Holds v b D) :
    Holds v (a != b) (.or (.and C (.not D)) (.and (.not C) D)) := by
  unfold Holds at *
  simp only [Term.den, ← ha, ← hb]; cases a <;> cases b <;> rfl

theorem says_true : Says v True (.bool true) := ⟨fun _ => rfl, fun _ => trivial⟩
theorem says_false : Says v False (.bool false) := ⟨False.elim, fun h => nomatch h⟩
theorem says_holds {a : Bool} (h : Holds v a C) : Says v (a = true) C := by unfold Holds Says at *; rw [h]
theorem says_eq {a b : Bool} (ha : Holds v a C) (hb : Holds v b D) :
    Says v (a = b) (.or (.and C D) (.and (.not C) (.not D))) := by
  have := holds_beq ha hb
  unfold Holds Says at *; rw [← this, beq_iff_eq]
theorem says_and {p q : Prop} (hp : Says v p C) (hq : Says v q D) : Says v (p ∧ q) (.and C D) := by
  unfold Says at *; rw [hp, hq, Term.den, Bool.and_eq_true]
theorem says_or {p q : Prop} (hp : Says v p C) (hq : Says v q D) : Says v (p ∨ q) (.or C D) := by
  unfold Says at *; rw [hp, hq, Term.den, Bool.or_eq_true]
theorem says_not {p : Prop} (hp : Says v p C) : Says v (¬p) (.not C) := by
  unfold Says at *; rw [hp, Term.den]; cases C.den v <;> simp
theorem says_word_eq {a b : α} (ha : Is v a A) (hb : Is v b B) : Says v (a = b) (.cmp .eq A B) := by
  unfold Is Says at *
  simp only [Term.den, Cmp.den, ← ha, ← hb, beq_iff_eq]
  exact ⟨congrArg _, word_inj⟩

/-! ## Natural numbers that are those of words -/

theorem nat_bits {a : BitVec n} (ha : a = A.den v) : IsNat v a.toNat A := congrArg _ ha
theorem nat_const {k : Nat} (h : k % 2 ^ n = k) : IsNat v k (.lit k) := by
  unfold IsNat; rw [Term.den, BitVec.toNat_ofNat, h]
theorem nat_mod {a b : Nat} (ha : IsNat v a A) (hb : IsNat v b B) : IsNat v (a % b) (.bin .mod A B) := by
  unfold IsNat at *; rw [ha, hb]; exact BitVec.toNat_umod.symm
theorem nat_div {a b : Nat} (ha : IsNat v a A) (hb : IsNat v b B) : IsNat v (a / b) (.bin .div A B) := by
  unfold IsNat at *; rw [ha, hb]; exact BitVec.toNat_udiv.symm
theorem nat_and {a b : Nat} (ha : IsNat v a A) (hb : IsNat v b B) : IsNat v (a &&& b) (.bin .and A B) := by
  unfold IsNat at *; rw [ha, hb]; exact (BitVec.toNat_and _ _).symm
theorem says_nat_eq {a b : Nat} (ha : IsNat v a A) (hb : IsNat v b B) : Says v (a = b) (.cmp .eq A B) := by
  unfold IsNat Says at *
  simp only [Term.den, Cmp.den, beq_iff_eq, ha, hb]
  exact BitVec.toNat_inj
theorem says_nat_lt {a b : Nat} (ha : IsNat v a A) (hb : IsNat v b B) : Says v (a < b) (.cmp .lt A B) := by
  unfold IsNat Says at *
  simp only [Term.den, Cmp.den, BitVec.ult, decide_eq_true_eq, ha, hb]
theorem says_nat_le {a b : Nat} (ha : IsNat v a A) (hb : IsNat v b B) : Says v (a ≤ b) (.cmp .le A B) := by
  unfold IsNat Says at *
  simp only [Term.den, Cmp.den, BitVec.ule, decide_eq_true_eq, ha, hb]
theorem says_nat_dvd {a b : Nat} (ha : IsNat v a A) (hb : IsNat v b B) : Says v (a ∣ b) (.cmp .eq (.bin .mod B A) (.lit 0)) := by
  have h := says_nat_eq (nat_mod hb ha) (nat_const (v := v) (Nat.zero_mod _))
  unfold Says at *; rw [Nat.dvd_iff_mod_eq_zero]; exact h
end

/-! ## The operations of each type of words -/

open Lean in
/-- The lemmas for one type. -/
macro "word_lemmas" T:ident n:num : command => do
  let ops := [("add", "HAdd.hAdd"), ("sub", "HSub.hSub"), ("mul", "HMul.hMul"), ("div", "HDiv.hDiv"), ("mod", "HMod.hMod"),
    ("and", "HAnd.hAnd"), ("or", "HOr.hOr"), ("xor", "HXor.hXor"), ("shl", "HShiftLeft.hShiftLeft"), ("shr", "HShiftRight.hShiftRight")]
  let mut out := #[]
  for (o, h) in ops do
    let name := mkIdent (T.getId ++ .mkSimple s!"is_{o}")
    let (op, f) := (mkIdent (`Entry.Op ++ .mkSimple o), mkIdent h.toName)
    let proof ← if o == "shl" || o == "shr" then
        let f := mkIdent (T.getId ++ .mkSimple (if o == "shl" then "toBitVec_shiftLeft" else "toBitVec_shiftRight"))
        `(by have := $f a b; unfold Is at *; rw [Term.den, ← ha, ← hb]; exact this.trans (by simp [Op.den, bits]))
      else `(by unfold Is at *; rw [Term.den, ← ha, ← hb]; rfl)
    out := out.push (← `(theorem $name {v : BitVec $n} {A B : Term $n .word} {a b : $T} (ha : Is v a A) (hb : Is v b B) :
      Is v ($f a b : $T) (.bin $op A B) := $proof))
  let n1 := mkIdent (T.getId ++ `is_not)
  let n2 := mkIdent (T.getId ++ `says_lt)
  let n3 := mkIdent (T.getId ++ `says_le)
  let n4 := mkIdent (T.getId ++ `is_lit)
  let n5 := mkIdent (T.getId ++ `nat_word)
  let n6 := mkIdent (T.getId ++ `of_nat)
  let all := Syntax.mkNumLit (toString (2 ^ n.getNat - 1))
  out := out.push (← `(theorem $n1 {v : BitVec $n} {A : Term $n .word} {a : $T} (ha : Is v a A) :
    Is v (~~~a : $T) (.bin .xor A (.lit $all)) := by
      unfold Is at *; rw [Term.den, ← ha]
      show ~~~a.toBitVec = a.toBitVec ^^^ _
      exact (BitVec.xor_allOnes (x := a.toBitVec)).symm))
  out := out.push (← `(theorem $n2 {v : BitVec $n} {A B : Term $n .word} {a b : $T} (ha : Is v a A) (hb : Is v b B) :
    Says v (a < b) (.cmp .lt A B) := by
      unfold Is Says at *; rw [Term.den, ← ha, ← hb]
      exact (decide_eq_true_iff (p := a.toBitVec.toNat < b.toBitVec.toNat)).symm))
  out := out.push (← `(theorem $n3 {v : BitVec $n} {A B : Term $n .word} {a b : $T} (ha : Is v a A) (hb : Is v b B) :
    Says v (a ≤ b) (.cmp .le A B) := by
      unfold Is Says at *; rw [Term.den, ← ha, ← hb]
      exact (decide_eq_true_iff (p := a.toBitVec.toNat ≤ b.toBitVec.toNat)).symm))
  out := out.push (← `(theorem $n4 {v : BitVec $n} {a : $T} (k : Nat) (h : a.toBitVec = BitVec.ofNat $n k) : Is v a (.lit k) := h))
  out := out.push (← `(theorem $n5 {v : BitVec $n} {A : Term $n .word} {a : $T} (ha : Is v a A) : IsNat v a.toNat A :=
    nat_bits (a := a.toBitVec) ha))
  out := out.push (← `(theorem $n6 {v : BitVec $n} {A : Term $n .word} {a : Nat} (ha : IsNat v a A) : Is v ($(mkIdent (T.getId ++ `ofNat)) a) A := by
      unfold IsNat at ha; rw [ha]; exact (BitVec.ofNat_toNat (m := $n) (A.den v)).trans (BitVec.setWidth_eq _)))
  return ⟨mkNullNode out⟩

word_lemmas UInt8 8
word_lemmas UInt16 16
word_lemmas UInt32 32
word_lemmas UInt64 64

end Entry
