import Rules.Total

/-!
# Shorter terms for numbers of 32 bits in words of 64

A number below `2 ^ 32` leaves the upper half of a word free. So a sum often needs no mask, and a quotient by a constant is one product and one
shift. `Term.quick` uses this, and `Term.upTo` is what it knows of the size of a word.
-/

namespace Entry

/-- `f m` if it is a number of 64 bits, else the largest word. -/
def capped (m : Nat) : Nat := if m < 2 ^ 64 then m else 2 ^ 64 - 1

/-- No word of the term is larger, if the element is below `2 ^ 32`. -/
def Term.upTo : {k : Kind} → Term 64 k → Nat
  | _, .x => 2 ^ 32 - 1
  | _, .lit v => v % 2 ^ 64
  | _, .bin .add a b => capped (a.upTo + b.upTo)
  | _, .bin .mul a b => capped (a.upTo * b.upTo)
  | _, .bin .and a b => min a.upTo b.upTo
  | _, .bin .shr a (.lit v) => a.upTo / 2 ^ (v % 64)
  | _, .bin .div a _ | _, .bin .mod a _ => a.upTo
  | _, .ite _ a b => max a.upTo b.upTo
  | _, _ => 2 ^ 64 - 1

theorem capped_le {a m : Nat} (h : a % 2 ^ 64 ≤ a) (l : a ≤ m) : a % 2 ^ 64 ≤ capped m := by
  unfold capped; split <;> omega

theorem Term.upTo_le {x : BitVec 64} (hx : x.toNat < 2 ^ 32) (t : Term 64 .word) : (t.den x).toNat ≤ t.upTo := by
  have all : ∀ {k : Kind} (t : Term 64 k) (e : k = .word), ((e ▸ t : Term 64 .word).den x).toNat ≤ t.upTo := by
    intro k t
    fun_induction Term.upTo t with
    | case1 => intro _; show x.toNat ≤ _; omega
    | case2 v => intro _; exact Nat.le_of_eq (BitVec.toNat_ofNat _ _)
    | case3 a b ha hb =>
      intro _
      show (a.den x + b.den x).toNat ≤ _
      rw [BitVec.toNat_add]
      exact capped_le (Nat.mod_le _ _) (Nat.add_le_add (ha rfl) (hb rfl))
    | case4 a b ha hb =>
      intro _
      show (a.den x * b.den x).toNat ≤ _
      rw [BitVec.toNat_mul]
      exact capped_le (Nat.mod_le _ _) (Nat.mul_le_mul (ha rfl) (hb rfl))
    | case5 a b ha hb =>
      intro _
      show (a.den x &&& b.den x).toNat ≤ _
      rw [BitVec.toNat_and]
      exact Nat.le_min.2 ⟨Nat.le_trans Nat.and_le_left (ha rfl), Nat.le_trans Nat.and_le_right (hb rfl)⟩
    | case6 a v ha =>
      intro _
      show (a.den x >>> ((BitVec.ofNat 64 v).toNat % 64)).toNat ≤ _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd v (by decide : 64 ∣ 2 ^ 64)]
      exact Nat.div_le_div_right (ha rfl)
    | case7 a b ha =>
      intro _
      show (a.den x / b.den x).toNat ≤ _
      rw [BitVec.toNat_udiv]
      exact Nat.le_trans (Nat.div_le_self _ _) (ha rfl)
    | case8 a b ha =>
      intro _
      show (a.den x % b.den x).toNat ≤ _
      rw [BitVec.toNat_umod]
      exact Nat.le_trans (Nat.mod_le _ _) (ha rfl)
    | case9 c a b ha hb =>
      intro _
      show (bif c.den x then a.den x else b.den x).toNat ≤ _
      cases c.den x
      · exact Nat.le_trans (hb rfl) (Nat.le_max_right _ _)
      · exact Nat.le_trans (ha rfl) (Nat.le_max_left _ _)
    | case10 => intro e; subst e; exact Nat.le_pred_of_lt (BitVec.isLt _)
  exact all t rfl

/-! ## Quotients -/

/-- `m` and `s` with `y / d = y * m / 2 ^ s` for all `y` up to `n`, where the product has 64 bits. -/
def Factor (n d m s : Nat) : Prop := 2 ^ s ≤ m * d ∧ (m * d - 2 ^ s) * n < 2 ^ s ∧ n * m < 2 ^ 64 ∧ 0 < d ∧ s < 64

instance {n d m s : Nat} : Decidable (Factor n d m s) := inferInstanceAs (Decidable (_ ∧ _))

theorem Factor.div {n d m s y : Nat} (h : Factor n d m s) (hy : y ≤ n) : y * m / 2 ^ s = y / d := by
  obtain ⟨h1, h2, -, h4, -⟩ := h
  generalize 2 ^ s = p at *
  obtain ⟨r, hr⟩ : ∃ r, m * d = p + r := ⟨m * d - p, by omega⟩
  have h2 : r * n < p := by rwa [hr, Nat.add_sub_cancel_left] at h2
  obtain ⟨q, hq⟩ : ∃ q, q = y / d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = y % d := ⟨_, rfl⟩
  have e : y = d * q + t := by rw [hq, ht]; exact (Nat.div_add_mod y d).symm
  have l : t < d := by rw [ht]; exact Nat.mod_lt _ h4
  have ry : r * y < p := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left r hy) h2
  have main : y * m * d = y * p + r * y := by rw [Nat.mul_assoc, hr, Nat.mul_add, Nat.mul_comm y r]
  have yp : y * p = q * p * d + t * p := by rw [e, Nat.add_mul, Nat.mul_comm d q, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm d p]
  have tp : t * p + p ≤ p * d := by rw [Nat.mul_comm p d, ← Nat.succ_mul]; exact Nat.mul_le_mul_right p l
  rw [← hq]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · refine Nat.le_of_mul_le_mul_right (c := d) ?_ h4
    omega
  · refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    rw [Nat.succ_mul, Nat.add_mul]
    omega

def factor (n d : Nat) : Option (Nat × Nat) :=
  ((List.range 64).map fun s => (2 ^ s / d + 1, s)).find? fun p => decide (Factor n d p.1 p.2)

/-- `a / d` for `a` up to `n`. -/
def quotient (n : Nat) (a : Term 64 .word) (d : Nat) : Term 64 .word :=
  match factor n (d % 2 ^ 64) with
  | some (m, s) => .bin .shr (.bin .mul a (.lit m)) (.lit s)
  | none => .bin .div a (.lit d)

theorem quotient_den {x : BitVec 64} {n d : Nat} {a : Term 64 .word} (h : (a.den x).toNat ≤ n) :
    (quotient n a d).den x = (Term.bin .div a (.lit d)).den x := by
  unfold quotient
  split
  · next m s e =>
    have g : Factor n (d % 2 ^ 64) m s := of_decide_eq_true (List.find?_some (p := fun p : Nat × Nat => decide (Factor n (d % 2 ^ 64) p.1 p.2)) e)
    show (a.den x * BitVec.ofNat 64 m) >>> ((BitVec.ofNat 64 s).toNat % 64) = a.den x / BitVec.ofNat 64 d
    apply BitVec.eq_of_toNat_eq
    have hs := g.2.2.2.2
    have hm := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m h) g.2.2.1
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod,
      Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, g.div h]
  · rfl

/-! ## Everywhere in a term -/

/-- No mask that changes nothing, and no division where a product will do. A remainder needs its operand twice, so that has to be short. -/
def Term.quick : {k : Kind} → Term 64 k → Term 64 k
  | _, .bin .and a (.lit m) =>
    if a.upTo ≤ m ∧ m = 2 ^ 32 - 1 then a.quick else .bin .and a.quick (.lit m)
  | _, .bin .div a (.lit d) => quotient a.upTo a.quick d
  | _, .bin .mod a (.lit d) =>
    if a = .x then .bin .sub .x (.bin .mul (quotient a.upTo .x d) (.lit d)) else .bin .mod a.quick (.lit d)
  | _, .bin op a b => .bin op a.quick b.quick
  | _, .ite c a b => .ite c.quick a.quick b.quick
  | _, .cmp op a b => .cmp op a.quick b.quick
  | _, .and a b => .and a.quick b.quick
  | _, .or a b => .or a.quick b.quick
  | _, .not a => .not a.quick
  | _, t => t

theorem Term.quick_den {x : BitVec 64} (hx : x.toNat < 2 ^ 32) {k : Kind} (t : Term 64 k) : t.quick.den x = t.den x := by
  fun_induction Term.quick t with
  | case1 a m h ha =>
    obtain ⟨h, rfl⟩ := h
    have l := Nat.le_trans (a.upTo_le hx) h
    rw [ha]
    show _ = a.den x &&& BitVec.ofNat 64 (2 ^ 32 - 1)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ 32 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod]
    omega
  | case2 a m h ha => simp only [Term.den, ha]
  | case3 a d ha => rw [quotient_den (by rw [ha]; exact a.upTo_le hx)]; simp only [Term.den, ha]
  | case4 d =>
    show x - (quotient _ .x d).den x * BitVec.ofNat 64 d = x % BitVec.ofNat 64 d
    rw [quotient_den (Term.upTo_le hx .x)]
    show x - x / BitVec.ofNat 64 d * BitVec.ofNat 64 d = _
    generalize BitVec.ofNat 64 d = e
    have := Nat.div_add_mod x.toNat e.toNat
    have l : x.toNat / e.toNat * e.toNat ≤ x.toNat := Nat.div_mul_le_self _ _
    have hx := x.isLt
    rw [Nat.mul_comm] at this
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
    omega
  | case5 a d h ha => simp only [Term.den, ha]
  | case6 op a b _ _ _ ha hb => simp only [Term.den, ha, hb]
  | case7 c a b hc ha hb => simp only [Term.den, hc, ha, hb]
  | case8 op a b ha hb | case9 a b ha hb | case10 a b ha hb => simp only [Term.den, ha, hb]
  | case11 a ha => simp only [Term.den, ha]
  | case12 => rfl

/-- What is added to itself is computed once. -/
def Term.once : {k : Kind} → Term 64 k → Term 64 k
  | _, .bin .add a b => if a = b ∧ a ≠ .x then .bin .shl a.once (.lit 1) else .bin .add a.once b.once
  | _, .bin op a b => .bin op a.once b.once
  | _, .ite c a b => .ite c.once a.once b.once
  | _, .cmp op a b => .cmp op a.once b.once
  | _, .and a b => .and a.once b.once
  | _, .or a b => .or a.once b.once
  | _, .not a => .not a.once
  | _, t => t

theorem Term.once_den (x : BitVec 64) {k : Kind} (t : Term 64 k) : t.once.den x = t.den x := by
  fun_induction Term.once t with
  | case1 a b h ha =>
    obtain ⟨rfl, -⟩ := h
    show a.once.den x <<< 1 = a.den x + a.den x
    rw [ha]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
    omega
  | case2 a b h ha hb => simp only [Term.den, ha, hb]
  | case3 op a b _ ha hb => simp only [Term.den, ha, hb]
  | case4 c a b hc ha hb => simp only [Term.den, hc, ha, hb]
  | case5 op a b ha hb | case6 a b ha hb | case7 a b ha hb => simp only [Term.den, ha, hb]
  | case8 a ha => simp only [Term.den, ha]
  | case9 => rfl

end Entry
