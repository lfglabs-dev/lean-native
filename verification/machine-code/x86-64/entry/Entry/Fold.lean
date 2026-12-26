import Entry.Rounds
import Entry.Total

/-!
# The body of a fold, on the slots

The kernels take a slot of the array as it is: `2 v + 1` for the element `v`. `foldTerm n g` is the body `g` as a term of the slot, with divisions
by constants as products where the elements, of `n` bits, are small enough for that.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

namespace Term

/-! ## Division by constants, where the numerator is small

There is no vector division. A numerator below `2^32` has room for its product with a constant in 64 bits. -/

/-- No value of the term is larger, if the element is not larger than `k`. -/
def most (k : Nat) : {j : Kind} → Term 64 j → Nat
  | _, .x => k
  | _, .lit v => v % 2 ^ 64
  | _, .bin op a b => match op, a.most k, b.most k with
    | .add, u, v => if u + v < 2 ^ 64 then u + v else 2 ^ 64 - 1
    | .mul, u, v => if u * v < 2 ^ 64 then u * v else 2 ^ 64 - 1
    | .and, u, v => min u v
    | .or, u, v | .xor, u, v => 2 ^ (Nat.log2 (max u v) + 1) - 1
    | .div, u, _ | .mod, u, _ | .shr, u, _ => u
    | _, _, _ => 2 ^ 64 - 1
  | _, .ite _ a b => max (a.most k) (b.most k)
  | _, _ => 0

def Low (u : Nat) : {j : Kind} → j.T 64 → Prop
  | .word, v => v.toNat ≤ u
  | .cond, _ => True

theorem most_low {k : Nat} {x : BitVec 64} (hx : x.toNat ≤ k) {j : Kind} (t : Term 64 j) : Low (t.most k) (t.den x) := by
  induction t with
  | x => exact hx
  | lit v => exact Nat.le_of_eq (BitVec.toNat_ofNat ..)
  | ite c a b _ ha hb =>
    show (bif c.den x then a.den x else b.den x).toNat ≤ max _ _
    cases c.den x
    · exact Nat.le_trans hb (Nat.le_max_right ..)
    · exact Nat.le_trans ha (Nat.le_max_left ..)
  | bin op a b ha hb =>
    have ha : (a.den x).toNat ≤ a.most k := ha
    have hb : (b.den x).toNat ≤ b.most k := hb
    have all := (op.den (a.den x) (b.den x)).isLt
    show (op.den (a.den x) (b.den x)).toNat ≤ _
    unfold most
    cases op with
    | sub | shl => simp only; omega
    | or | xor =>
      have ha := Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.le_max_left _ (b.most k))) Nat.lt_log2_self
      have hb := Nat.lt_of_le_of_lt (Nat.le_trans hb (Nat.le_max_right (a.most k) _)) Nat.lt_log2_self
      simp only [Op.den, BitVec.toNat_or, BitVec.toNat_xor]
      first
      | exact Nat.le_sub_one_of_lt (Nat.or_lt_two_pow ha hb)
      | exact Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow ha hb)
    | add =>
      simp only
      split
      · rw [Op.den, BitVec.toNat_add]; exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add ha hb)
      · omega
    | mul =>
      simp only
      split
      · rw [Op.den, BitVec.toNat_mul]; exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul ha hb)
      · omega
    | and =>
      simp only [Op.den, BitVec.toNat_and]
      exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left ha, Nat.le_trans Nat.and_le_right hb⟩
    | div => simp only [Op.den, BitVec.toNat_udiv]; exact Nat.le_trans (Nat.div_le_self ..) ha
    | mod => simp only [Op.den, BitVec.toNat_umod]; exact Nat.le_trans (Nat.mod_le ..) ha
    | shr =>
      simp only [Op.den, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans (Nat.div_le_self ..) ha
  | _ => trivial

theorem most_le {k : Nat} {x : BitVec 64} (hx : x.toNat ≤ k) (t : Term 64 .word) : (t.den x).toNat ≤ t.most k := most_low hx t

/-- `a / d` for `a < 2^b`, by the factor `m`: if the product may be too long, the factor is `2^32 + m'`, and `a` is added after the shift. -/
def quot (a : Term 64 .word) (b d s : Nat) : Option (Term 64 .word) :=
  let m := 2 ^ s / d + 1
  if b ≤ 32 ∧ 32 ≤ s ∧ s < 64 ∧ 0 < d ∧ d < 2 ^ 64 ∧ 2 ^ s ≤ m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - b) then
    if 2 ^ b * m ≤ 2 ^ 64 then some (.bin .shr (.bin .mul a (.lit m)) (.lit s))
    else if 2 ^ 32 ≤ m ∧ m < 2 ^ 33 then
      some (.bin .shr (.bin .add (.bin .shr (.bin .mul a (.lit (m - 2 ^ 32))) (.lit 32)) a) (.lit (s - 32)))
    else none
  else none

theorem quot_den {a e : Term 64 .word} {b d s : Nat} (h : quot a b d s = some e) {x : BitVec 64} (ha : (a.den x).toNat < 2 ^ b) :
    e.den x = a.den x / BitVec.ofNat 64 d := by
  unfold quot at h
  simp only at h
  generalize 2 ^ s / d + 1 = m at h
  split at h
  · rename_i c
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    have key := magic ha (by omega) c4 c6 c7
    split at h
    · rename_i lt
      cases h
      have hm : 0 < m := Nat.pos_of_ne_zero fun e => by subst e; have := Nat.two_pow_pos s; omega
      have prod : (a.den x).toNat * m < 2 ^ 64 := Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_right hm).mpr ha) lt
      have small : m < 2 ^ 64 + 1 := by
        have := Nat.mul_le_mul_right m (Nat.two_pow_pos b); omega
      apply BitVec.eq_of_toNat_eq
      show (Op.den .shr (a.den x * BitVec.ofNat 64 m) (BitVec.ofNat 64 s)).toNat = _
      rw [shr_den _ c3, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_eq_of_lt prod, key, BitVec.toNat_udiv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt c5]
    · split at h
      · rename_i c8
        cases h
        have ha : (a.den x).toNat < 2 ^ 32 := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) c1)
        have prod : (a.den x).toNat * (m - 2 ^ 32) < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha (by omega)
        apply BitVec.eq_of_toNat_eq
        show (Op.den .shr (Op.den .shr (a.den x * BitVec.ofNat 64 (m - 2 ^ 32)) (BitVec.ofNat 64 32) + a.den x) (BitVec.ofNat 64 (s - 32))).toNat = _
        rw [shr_den _ (by omega), BitVec.toNat_add, shr_den _ (by omega), BitVec.toNat_mul, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show m - 2 ^ 32 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show _ * (m - 2 ^ 32) < 2 ^ 64 by omega),
          BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c5, ← key]
        have e : (a.den x).toNat * m = (a.den x).toNat * (m - 2 ^ 32) + 2 ^ 32 * (a.den x).toNat := by
          rw [Nat.mul_comm (2 ^ 32), ← Nat.mul_add]; congr 1; omega
        have low : (a.den x).toNat * (m - 2 ^ 32) / 2 ^ 32 + (a.den x).toNat = (a.den x).toNat * m / 2 ^ 32 := by
          rw [e, Nat.add_mul_div_left _ _ (by omega)]
        rw [low, Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, show 32 + (s - 32) = s by omega]
      · cases h
  · cases h

/-- `a / d` for a constant `d`, by multiplication if `a` is not larger than `u`. -/
def quotBy (a : Term 64 .word) (u d : Nat) : Option (Term 64 .word) :=
  if u < 2 ^ 32 then
    let b := Nat.log2 u + 1
    if u < 2 ^ b then (List.range 32).firstM fun i => quot a b d (32 + i) else none
  else none

theorem quotBy_den {a e : Term 64 .word} {u d : Nat} (h : quotBy a u d = some e) {x : BitVec 64} (ha : (a.den x).toNat ≤ u) :
    e.den x = a.den x / BitVec.ofNat 64 d := by
  unfold quotBy at h
  split at h
  · simp only at h
    split at h
    · rename_i lt
      obtain ⟨i, hi⟩ := firstM_some h
      exact quot_den hi (Nat.lt_of_le_of_lt ha lt)
    · cases h
  · cases h

/-- The term without the divisions that can be products. The element is not larger than `k`. -/
def thin (k : Nat) : {j : Kind} → Term 64 j → Term 64 j
  | _, .x => .x
  | _, .lit v => .lit v
  | _, .bin op a b =>
    let a' := a.thin k
    match op, b with
    | .div, .lit d => (quotBy a' (a.most k) d).getD (.bin .div a' (.lit d))
    | .mod, .lit d => match quotBy a' (a.most k) d with
      | some q => .bin .sub a' (.bin .mul q (.lit d))
      | none => .bin .mod a' (.lit d)
    | op, b => .bin op a' (b.thin k)
  | _, .ite c a b => .ite (c.thin k) (a.thin k) (b.thin k)
  | _, .bool b => .bool b
  | _, .cmp op a b => .cmp op (a.thin k) (b.thin k)
  | _, .and a b => .and (a.thin k) (b.thin k)
  | _, .or a b => .or (a.thin k) (b.thin k)
  | _, .not a => .not (a.thin k)

theorem thin_den {k : Nat} {x : BitVec 64} (hx : x.toNat ≤ k) {j : Kind} (t : Term 64 j) : (t.thin k).den x = t.den x := by
  induction t with
  | x | lit | bool => rfl
  | ite c a b hc ha hb => simp only [thin, den, hc, ha, hb]
  | cmp op a b ha hb | and a b ha hb | or a b ha hb => simp only [thin, den, ha, hb]
  | not a ha => simp only [thin, den, ha]
  | bin op a b ha hb =>
    have le : ((a.thin k).den x).toNat ≤ a.most k := ha ▸ most_le hx a
    unfold thin
    simp only
    split
    · rename_i d
      cases h : quotBy (a.thin k) (a.most k) d with
      | none => simp only [Option.getD_none, den, ha]
      | some q => simp only [Option.getD_some]; rw [quotBy_den h le, ha]; rfl
    · rename_i d
      split
      · rename_i q h
        simp only [den, quotBy_den h le, ha, Op.den]
        exact (mod_eq _ _).symm
      · simp only [den, ha]
    · simp only [den, ha, hb]

end Term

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
def foldTerm (n : Nat) (g : Term 64 .word) : Term 64 .word := (g.simp.thin (2 ^ n - 1)).inSlot

theorem foldTerm_slot (n : Nat) (g : Term 64 .word) {s : BitVec 64} (odd : s = s >>> 1 + s >>> 1 + 1) :
    (foldTerm n g).den s = (g.simp.thin (2 ^ n - 1)).den (s >>> 1) := Term.inSlot_den odd _

/-- Whether a fold may be worth it one word at a time. Measured (`test/buildexe/kinds.py`): the ordinary code of a long body shares divisions
and jumps over what is not needed. -/
def shortBody (n : Nat) (g : Term 64 .word) : Bool := (g.simp.thin (2 ^ n - 1)).ops ≤ 8

end Entry
