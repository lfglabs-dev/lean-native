import Rules.Fold
import Plans.Table

/-!
# Bodies on the slots of an array

A slot has the element `x` as `2 x + 1`. `Term.inSlot` is the term that gives on the slot what a term gives on the element, with fewer shifts.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-- The element, as a term of its slot. -/
def unslot {n : Nat} : Term n .word := .bin .shr .x (.lit 1)

theorem unslot_den (x : BitVec 64) : (unslot : Term 64 .word).den x = x >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  show (Op.den .shr x (BitVec.ofNat 64 1)).toNat = _
  rw [Term.shr_den _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

namespace Term

/-- `a` and `d` if the word is `x * a + d`. -/
def affine : Term 64 .word → Option (Nat × Nat)
  | .bin .add (.bin .mul .x (.lit a)) (.lit d) => some (a, d)
  | _ => none

def plus (t : Term 64 .word) (d : Nat) : Term 64 .word := if d % 2 ^ 64 = 0 then t else .bin .add t (.lit d)

def times (t : Term 64 .word) (a : Nat) : Term 64 .word := if a = 1 then t else .bin .mul t (.lit a)

/-- `x * a + d` on the slot `s = 2 x + 1`: it is `s * (a / 2) + (d - a / 2)`, and `x` more if `a` is odd. So the shift that gives `x` is not
needed for an even `a`, and there is one constant less if `d = a / 2`. -/
def line (a d : Nat) : Term 64 .word :=
  if a % 2 = 0 ∧ 0 < a then plus (times .x (a / 2)) (d + (2 ^ 64 - a / 2 % 2 ^ 64))
  else if d = a / 2 ∧ 0 < a then .bin .add (times .x (a / 2)) unslot
  else .bin .add (.bin .mul unslot (.lit a)) (.lit d)

/-- The term of the element as a term of the slot. -/
def inSlot : {k : Kind} → Term 64 k → Term 64 k
  | _, .x => unslot
  | _, .lit v => .lit v
  | _, .bin op a b =>
    match affine (.bin op a b) with
    | some (a, d) => line a d
    | none => .bin op a.inSlot b.inSlot
  | _, .ite c a b => .ite c.inSlot a.inSlot b.inSlot
  | _, .bool b => .bool b
  | _, .cmp op a b => .cmp op a.inSlot b.inSlot
  | _, .and a b => .and a.inSlot b.inSlot
  | _, .or a b => .or a.inSlot b.inSlot
  | _, .not a => .not a.inSlot

theorem affine_den {t : Term 64 .word} {a d : Nat} (h : t.affine = some (a, d)) (x : BitVec 64) :
    t.den x = x * BitVec.ofNat 64 a + BitVec.ofNat 64 d := by
  unfold affine at h
  split at h
  · cases h; rfl
  · cases h

theorem plus_den (t : Term 64 .word) (d : Nat) (x : BitVec 64) : (t.plus d).den x = t.den x + BitVec.ofNat 64 d := by
  unfold plus
  split
  · rename_i h
    rw [show BitVec.ofNat 64 d = 0 from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, h]; rfl)]
    exact (BitVec.add_zero _).symm
  · rfl

theorem times_den (t : Term 64 .word) (a : Nat) (x : BitVec 64) : (t.times a).den x = t.den x * BitVec.ofNat 64 a := by
  unfold times
  split
  · rename_i h
    subst h
    exact (BitVec.mul_one _).symm
  · rfl

theorem line_den (a d : Nat) {s : BitVec 64} (odd : s = s >>> 1 + s >>> 1 + 1) :
    (line a d).den s = s >>> 1 * BitVec.ofNat 64 a + BitVec.ofNat 64 d := by
  generalize hx : s >>> 1 = x at odd
  have hu : (unslot : Term 64 .word).den s = x := (unslot_den s).trans hx
  unfold line
  split
  · rename_i h
    have ea : BitVec.ofNat 64 a = BitVec.ofNat 64 (a / 2) + BitVec.ofNat 64 (a / 2) := by
      rw [← BitVec.ofNat_add, show a / 2 + a / 2 = a by omega]
    have ed : BitVec.ofNat 64 (d + (2 ^ 64 - a / 2 % 2 ^ 64)) = BitVec.ofNat 64 d - BitVec.ofNat 64 (a / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [plus_den, times_den, ed, ea]
    show s * _ + _ = _
    generalize BitVec.ofNat 64 (a / 2) = h
    generalize BitVec.ofNat 64 d = d
    clear hx hu ea ed
    subst odd
    grind
  · split
    · rename_i h h'
      show (times .x (a / 2)).den s + (unslot : Term 64 .word).den s = _
      rw [times_den, hu]
      show s * _ + _ = _
      obtain ⟨h', _⟩ := h'
      have ea : BitVec.ofNat 64 a = BitVec.ofNat 64 (a / 2) + BitVec.ofNat 64 (a / 2) + 1 := by
        show _ = _ + BitVec.ofNat 64 1
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, show a / 2 + a / 2 + 1 = a by omega]
      rw [ea, h']
      generalize BitVec.ofNat 64 (a / 2) = h
      clear hx hu ea
      subst odd
      grind
    · show (unslot : Term 64 .word).den s * _ + _ = _
      rw [hu]; rfl

theorem inSlot_den {s : BitVec 64} (odd : s = s >>> 1 + s >>> 1 + 1) {k : Kind} (g : Term 64 k) : g.inSlot.den s = g.den (s >>> 1) := by
  induction g with
  | x => exact unslot_den s
  | lit | bool => rfl
  | bin op a b h1 h2 =>
    unfold inSlot
    split
    · rename_i h
      rw [line_den _ _ odd, affine_den h]
    · simp only [den, h1, h2]
  | cmp _ _ _ h1 h2 | and _ _ h1 h2 | or _ _ h1 h2 => simp only [inSlot, den, h1, h2]
  | ite _ _ _ h1 h2 h3 => simp only [inSlot, den, h1, h2, h3]
  | not _ h => simp only [inSlot, den, h]

end Term

/-- The body as the kernel has it, for elements of `n` bits. -/
def slotTerm (n : Nat) (g : Term 64 .word) : Term 64 .word := (foldTerm n g).inSlot

theorem slotTerm_slot (n : Nat) (g : Term 64 .word) {s : BitVec 64} (odd : s = s >>> 1 + s >>> 1 + 1) :
    (slotTerm n g).den s = (foldTerm n g).den (s >>> 1) := Term.inSlot_den odd _

/-- Whether a fold may be worth it one word at a time. Measured (`test/buildexe/kinds.py`): the ordinary code of a long body shares divisions
and jumps over what is not needed. -/
def shortBody (n : Nat) (g : Term 64 .word) : Bool := (foldTerm n g).ops ≤ 8

end Entry
