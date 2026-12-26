import Rules.Exp

/-!
# Terms on the slots of a Lean array

A slot holds `2 * v + 1` for the element `v`. `Term.onSlot` computes from the slot what a term computes from the element, and `Term.toSlot`
the slot of that result, without going from the slot to the element where that can be avoided: for `v + 1` it is the slot plus 2.
-/

namespace Entry

/-- The word of a slot of a Lean array with elements of at most 32 bits. -/
def IsSlot (x : BitVec 64) : Prop := ∃ y : Nat, y < 2 ^ 32 ∧ x = BitVec.ofNat 64 (2 * y + 1)

theorem IsSlot.twice {x : BitVec 64} (h : IsSlot x) : x = x >>> 1 + x >>> 1 + 1#64 := by
  obtain ⟨y, hy, rfl⟩ := h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-! ## Products with small constants are sums -/

def Term.repeated (a : Term 64 .word) : Nat → Term 64 .word
  | 0 => .lit 0
  | 1 => a
  | n + 2 => .bin .add (a.repeated (n + 1)) a

theorem Term.repeated_den (a : Term 64 .word) (x : BitVec 64) : ∀ n, (a.repeated n).den x = BitVec.ofNat 64 n * a.den x
  | 0 => (BitVec.zero_mul).symm
  | 1 => (BitVec.one_mul _).symm
  | n + 2 => by
    show (a.repeated (n + 1)).den x + a.den x = _
    rw [a.repeated_den x (n + 1), BitVec.ofNat_add (n := 64) (n + 1) 1, BitVec.add_mul]
    show _ = _ + 1#64 * _
    rw [BitVec.one_mul]

/-- Lanes of 64 bits have no product. -/
def Term.adds : {k : Kind} → Term 64 k → Term 64 k
  | _, .bin .mul a (.lit n) => if 2 ≤ n ∧ n ≤ 8 then a.adds.repeated n else .bin .mul a.adds (.lit n)
  | _, .bin op a b => .bin op a.adds b.adds
  | _, .ite c a b => .ite c.adds a.adds b.adds
  | _, .cmp op a b => .cmp op a.adds b.adds
  | _, .and a b => .and a.adds b.adds
  | _, .or a b => .or a.adds b.adds
  | _, .not a => .not a.adds
  | _, t => t

theorem Term.adds_den (x : BitVec 64) {k : Kind} (t : Term 64 k) : t.adds.den x = t.den x := by
  fun_induction Term.adds t with
  | case1 a n h ha => rw [Term.repeated_den, ha]; exact BitVec.mul_comm _ _
  | case2 a n h ha => simp only [Term.den, ha]
  | case3 op a b _ ha hb | case5 op a b ha hb | case6 a b ha hb | case7 a b ha hb => simp only [Term.den, ha, hb]
  | case4 c a b hc ha hb => simp only [Term.den, hc, ha, hb]
  | case8 a ha => simp only [Term.den, ha]
  | case9 => rfl

/-! ## Multiples of the element plus a constant -/

def Term.linear : {k : Kind} → Term 64 k → Option (Nat × Nat)
  | _, .x => some (1, 0)
  | _, .lit c => some (0, c)
  | _, .bin .add a b => a.linear.bind fun p => b.linear.map fun q => (p.1 + q.1, p.2 + q.2)
  | _, _ => none

theorem Term.linear_den (x : BitVec 64) {t : Term 64 .word} : ∀ {k c : Nat}, t.linear = some (k, c) →
    t.den x = BitVec.ofNat 64 k * x + BitVec.ofNat 64 c := by
  have : ∀ {j : Kind} (t : Term 64 j) (e : j = .word) {k c : Nat}, t.linear = some (k, c) →
      (e ▸ t : Term 64 .word).den x = BitVec.ofNat 64 k * x + BitVec.ofNat 64 c := by
    intro j t
    fun_induction Term.linear t with
    | case1 => intro _ k c h; cases h; simp [Term.den]
    | case2 v => intro _ k c h; cases h; simp [Term.den]
    | case3 a b ha hb =>
      intro _ k c h
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      show a.den x + b.den x = _
      rw [ha rfl hp, hb rfl hq, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_mul]
      ac_rfl
    | case4 => intro _ k c h; cases h
  intro k c h; exact this t rfl h

def Term.plus (a : Term 64 .word) (c : Nat) : Term 64 .word := if c % 2 ^ 64 = 0 then a else .bin .add a (.lit (c % 2 ^ 64))

theorem Term.plus_den (a : Term 64 .word) (c : Nat) (x : BitVec 64) : (a.plus c).den x = a.den x + BitVec.ofNat 64 c := by
  have e : BitVec.ofNat 64 (c % 2 ^ 64) = BitVec.ofNat 64 c := by apply BitVec.eq_of_toNat_eq; simp
  unfold Term.plus
  split
  · rename_i h; rw [← e, h]; exact (BitVec.add_zero _).symm
  · show _ + BitVec.ofNat 64 (c % 2 ^ 64) = _; rw [e]

def Term.half : Term 64 .word := .bin .shr .x (.lit 1)

theorem Term.half_den (x : BitVec 64) : Term.half.den x = x >>> 1 := rfl

/-- `k * v + c`, for the slot of `v`. -/
def multiple (k c : Nat) : Term 64 .word :=
  let a := Term.x.repeated (k / 2)
  (if k % 2 = 1 then .bin .add a .half else a).plus (c + (2 ^ 64 - k / 2))

theorem multiple_den {x : BitVec 64} (h : IsSlot x) {k c : Nat} (hk : k < 2 ^ 64) :
    (multiple k c).den x = BitVec.ofNat 64 k * (x >>> 1) + BitVec.ofNat 64 c := by
  have hx := h.twice
  have m : BitVec.ofNat 64 (2 ^ 64 - k / 2) = - BitVec.ofNat 64 (k / 2) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
  have hk2 : BitVec.ofNat 64 k = BitVec.ofNat 64 (k / 2) + BitVec.ofNat 64 (k / 2) + BitVec.ofNat 64 (k % 2) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
  unfold multiple
  rw [Term.plus_den, BitVec.ofNat_add, m, hk2]
  have r : (Term.x.repeated (k / 2)).den x = BitVec.ofNat 64 (k / 2) * x := Term.repeated_den _ _ _
  split
  · rename_i e
    show (Term.x.repeated (k / 2)).den x + x >>> 1 + _ = _
    rw [r, e]; generalize BitVec.ofNat 64 (k / 2) = n; generalize x >>> 1 = v at *; subst hx; grind
  · rename_i e
    rw [r, show k % 2 = 0 by omega]; generalize BitVec.ofNat 64 (k / 2) = n; generalize x >>> 1 = v at *; subst hx; grind

/-! ## What a term makes of the element, from the slot -/

def Term.onSlot : {k : Kind} → Term 64 k → Term 64 k
  | _, .x => .half
  | _, .bin .shr .x (.lit d) => if d < 62 then .bin .shr .x (.lit (d + 1)) else .bin .shr .half (.lit d)
  | _, .bin op a b => match (Term.bin op a b).linear with
    | some (k, c) => if 2 ≤ k ∧ k ≤ 16 then multiple k c else .bin op a.onSlot b.onSlot
    | none => .bin op a.onSlot b.onSlot
  | _, .ite c a b => .ite c.onSlot a.onSlot b.onSlot
  | _, .cmp op .x (.lit c) => if c < 2 ^ 62 then .cmp op .x (.lit (2 * c + 1)) else .cmp op .half (.lit c)
  | _, .cmp op (.bin .and .x (.lit c)) (.lit d) =>
    if c < 2 ^ 62 ∧ d < 2 ^ 62 then .cmp op (.bin .and .x (.lit (2 * c))) (.lit (2 * d)) else .cmp op (.bin .and .half (.lit c)) (.lit d)
  | _, .cmp op a b => .cmp op a.onSlot b.onSlot
  | _, .and a b => .and a.onSlot b.onSlot
  | _, .or a b => .or a.onSlot b.onSlot
  | _, .not a => .not a.onSlot
  | _, t => t

/-- A comparison sees only the order of the numbers. -/
theorem Cmp.den_mono (op : Cmp) {a b c d : BitVec 64} (h1 : a.toNat = b.toNat ↔ c.toNat = d.toNat) (h2 : a.toNat < b.toNat ↔ c.toNat < d.toNat) :
    op.den a b = op.den c d := by
  rw [Bool.eq_iff_iff]
  cases op <;> simp only [Cmp.den, bne, beq_iff_eq, BitVec.ult, BitVec.ule, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    ← BitVec.toNat_inj] <;> omega

theorem double_and (y c : Nat) : (2 * y + 1) &&& (2 * c) = 2 * (y &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show (2 * y + 1) / 2 = y by omega, show 2 * c / 2 = c by omega,
      show 2 * (y &&& c) / 2 = y &&& c by omega, Nat.testBit_and]

theorem Term.onSlot_den {x : BitVec 64} (h : IsSlot x) {k : Kind} (t : Term 64 k) : t.onSlot.den x = t.den (x >>> 1) := by
  have hy := h
  obtain ⟨y, hy, ex⟩ := hy
  have hv : (x >>> 1).toNat = y := by
    rw [ex, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hx : x.toNat = 2 * y + 1 := by rw [ex, BitVec.toNat_ofNat]; omega
  fun_induction Term.onSlot t with
  | case1 => rfl
  | case2 d hd =>
    apply BitVec.eq_of_toNat_eq
    simp only [Term.den, Op.den, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    rw [show (d + 1) % 2 ^ 64 % 64 = d + 1 by omega, show d % 2 ^ 64 % 64 = d by omega, Nat.pow_add, Nat.mul_comm]
  | case3 => rfl
  | case4 op a b _ k c hl hk => rw [multiple_den h (by omega), ← Term.linear_den _ hl]
  | case5 op a b _ k c hl hk ha hb => simp only [Term.den, ha, hb]
  | case6 op a b _ hl ha hb => simp only [Term.den, ha, hb]
  | case7 c a b hc ha hb => simp only [Term.den, hc, ha, hb]
  | case8 op c hc =>
    have e1 : (BitVec.ofNat 64 (2 * c + 1)).toNat = 2 * c + 1 := by rw [BitVec.toNat_ofNat]; omega
    have e2 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    exact op.den_mono (by simp only [Term.den, e1, e2, hx, hv]; omega) (by simp only [Term.den, e1, e2, hx, hv]; omega)
  | case9 => rfl
  | case10 op c d hc =>
    have e1 : (BitVec.ofNat 64 (2 * d)).toNat = 2 * d := by rw [BitVec.toNat_ofNat]; omega
    have e2 : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat]; omega
    have e3 : (x &&& BitVec.ofNat 64 (2 * c)).toNat = 2 * (y &&& c) := by
      rw [BitVec.toNat_and, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), double_and]
    have e4 : (x >>> 1 &&& BitVec.ofNat 64 c).toNat = y &&& c := by
      rw [BitVec.toNat_and, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact op.den_mono (by simp only [Term.den, Op.den, e1, e2, e3, e4]; omega) (by simp only [Term.den, Op.den, e1, e2, e3, e4]; omega)
  | case11 => rfl
  | case12 op a b _ _ ha hb | case13 a b ha hb | case14 a b ha hb => simp only [Term.den, ha, hb]
  | case15 a ha => simp only [Term.den, ha]
  | case16 k t h1 h2 h3 h4 h5 h6 h7 h8 =>
    cases t with
    | lit | bool => rfl
    | x => exact (h1 rfl HEq.rfl).elim
    | _ => simp_all

/-! ## The slot of the result -/

/-- `2 * r + 1`. -/
def twice (r : BitVec 64) : BitVec 64 := r + r + 1#64

def Term.twice (r : Term 64 .word) : Term 64 .word := .bin .add (.bin .add r r) (.lit 1)

def Term.toSlot : Term 64 .word → Term 64 .word
  | .x => .x
  | .lit c => .lit ((2 * c + 1) % 2 ^ 64)
  | .bin op a b => match (Term.bin op a b).linear with
    | some (k, c) => if 1 ≤ k ∧ k ≤ 16 then (Term.x.repeated k).plus (2 * c + 1 + (2 ^ 64 - k)) else (Term.bin op a b).onSlot.twice
    | none => match op, b with
      | .add, .lit c => a.toSlot.plus (2 * c)
      | .add, b => (Term.bin .add a.toSlot b.toSlot).plus (2 ^ 64 - 1)
      | .sub, .lit c => a.toSlot.plus (2 ^ 64 - 2 * c % 2 ^ 64)
      | .sub, b => (Term.bin .sub a.toSlot b.toSlot).plus 1
      | .and, b => .bin .and a.toSlot b.toSlot
      | .or, b => .bin .or a.toSlot b.toSlot
      | .xor, .lit c => .bin .xor a.toSlot (.lit (2 * c % 2 ^ 64))
      | .xor, b => .bin .or (.bin .xor a.toSlot b.toSlot) (.lit 1)
      | op, b => (Term.bin op a b).onSlot.twice
  | .ite c a b => .ite c.onSlot a.toSlot b.toSlot

theorem twice_or (r : BitVec 64) : twice r = r <<< 1 ||| 1#64 := by
  have h : r + r = r <<< 1 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [twice, h]
  refine BitVec.add_eq_or_of_and_eq_zero _ _ ?_
  ext i hi
  cases i <;> simp

theorem twice_bits (r : BitVec 64) (i : Nat) (hi : i < 64) : (twice r)[i] = if i = 0 then true else r[i - 1] := by
  rw [twice_or]
  cases i <;> simp

theorem twice_and (a b : BitVec 64) : twice a &&& twice b = twice (a &&& b) := by
  ext i hi; simp only [BitVec.getElem_and, twice_bits]; split <;> rfl
theorem twice_or' (a b : BitVec 64) : twice a ||| twice b = twice (a ||| b) := by
  ext i hi; simp only [BitVec.getElem_or, twice_bits]; split <;> rfl
theorem one_bits (i : Nat) (hi : i < 64) : (1#64)[i] = decide (i = 0) := by cases i <;> simp
theorem twice_xor (a b : BitVec 64) : (twice a ^^^ twice b) ||| 1#64 = twice (a ^^^ b) := by
  ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_xor, twice_bits, one_bits]; split <;> simp_all
theorem twice_xor_even (a b : BitVec 64) : twice a ^^^ (b + b) = twice (a ^^^ b) := by
  have h : b + b = twice b ^^^ 1#64 := by
    have e : b + b = b <<< 1 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [e, twice_or]; ext i hi; cases i <;> simp
  rw [h]; ext i hi; simp only [BitVec.getElem_xor, twice_bits, one_bits]; split <;> simp_all

theorem ofNat_mod (c : Nat) : BitVec.ofNat 64 (c % 2 ^ 64) = BitVec.ofNat 64 c := by apply BitVec.eq_of_toNat_eq; simp

theorem Term.twice_den (r : Term 64 .word) (x : BitVec 64) : r.twice.den x = Entry.twice (r.den x) := rfl

theorem ofNat_twice (c : Nat) : BitVec.ofNat 64 (2 * c) = BitVec.ofNat 64 c + BitVec.ofNat 64 c := by
  rw [← BitVec.ofNat_add]; congr 1; omega

theorem ofNat_less (k : Nat) (h : k ≤ 2 ^ 64) : BitVec.ofNat 64 (2 ^ 64 - k) = - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

theorem Term.toSlot_den {x : BitVec 64} (h : IsSlot x) (t : Term 64 .word) : t.toSlot.den x = Entry.twice (t.den (x >>> 1)) := by
  have hx := h.twice
  have rest : ∀ t : Term 64 .word, t.onSlot.twice.den x = Entry.twice (t.den (x >>> 1)) := fun t => by rw [Term.twice_den, t.onSlot_den h]
  fun_induction Term.toSlot t with
  | case1 => exact hx
  | case2 c =>
    show BitVec.ofNat 64 ((2 * c + 1) % 2 ^ 64) = BitVec.ofNat 64 c + BitVec.ofNat 64 c + 1#64
    rw [ofNat_mod, BitVec.ofNat_add, ofNat_twice]
  | case3 op a b k c hl hk =>
    have r : (Term.x.repeated k).den x = BitVec.ofNat 64 k * x := Term.repeated_den _ _ _
    rw [Term.linear_den _ hl, Term.plus_den, BitVec.ofNat_add, BitVec.ofNat_add, ofNat_twice, ofNat_less k (by omega), r, Entry.twice]
    generalize BitVec.ofNat 64 k = n; generalize x >>> 1 = v at *; subst hx; grind
  | case4 | case13 => exact rest _
  | case5 a c _ ha =>
    rw [Term.plus_den, ha, ofNat_twice]; show _ = Entry.twice (a.den (x >>> 1) + BitVec.ofNat 64 c); simp only [Entry.twice]; grind
  | case6 a b _ _ ha hb =>
    rw [Term.plus_den, ofNat_less 1 (by omega)]
    show a.toSlot.den x + b.toSlot.den x + _ = Entry.twice (a.den (x >>> 1) + b.den (x >>> 1))
    rw [ha, hb]; simp only [Entry.twice]; grind
  | case7 a c _ ha =>
    rw [Term.plus_den, ha, ofNat_less _ (by omega), ofNat_mod, ofNat_twice]
    show _ = Entry.twice (a.den (x >>> 1) - BitVec.ofNat 64 c); simp only [Entry.twice]; grind
  | case8 a b _ _ ha hb =>
    rw [Term.plus_den]
    show a.toSlot.den x - b.toSlot.den x + _ = Entry.twice (a.den (x >>> 1) - b.den (x >>> 1))
    rw [ha, hb]; simp only [Entry.twice]; grind
  | case9 a b _ ha hb => show a.toSlot.den x &&& b.toSlot.den x = _; rw [ha, hb]; exact twice_and _ _
  | case10 a b _ ha hb => show a.toSlot.den x ||| b.toSlot.den x = _; rw [ha, hb]; exact twice_or' _ _
  | case11 a c _ ha =>
    show a.toSlot.den x ^^^ BitVec.ofNat 64 (2 * c % 2 ^ 64) = _
    rw [ha, ofNat_mod, ofNat_twice]; exact twice_xor_even _ _
  | case12 a b _ _ ha hb => show (a.toSlot.den x ^^^ b.toSlot.den x) ||| 1#64 = _; rw [ha, hb]; exact twice_xor _ _
  | case14 c a b ha hb =>
    simp only [Term.den, Term.onSlot_den h, ha, hb]; cases c.den (x >>> 1) <;> rfl

end Entry
