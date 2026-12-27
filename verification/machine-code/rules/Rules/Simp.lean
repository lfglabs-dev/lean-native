import Rules.Term

/-!
# Terms without divisions

A vector has no division, and the one of a word is slow. `Term.simp` rewrites `/` and `%` by a constant to multiplications, shifts and
comparisons, removes `!`, and computes with constants. `Term.simp_den`: the meaning stays. How the numbers are found does not matter:
each rewrite tests what its proof needs, and else does nothing.
-/

namespace Entry

theorem ofNat_eq {n : Nat} {x : BitVec n} {k : Nat} (h : x.toNat = k) : x = BitVec.ofNat n k :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt])

/-- `x % d == r` by one multiplication: an odd `d` has an inverse `i`, and `(x - r) * i` is the quotient if and only if it is small. -/
theorem odd_test {n : Nat} (a : BitVec n) {d i r : Nat} (hi : d * i % 2 ^ n = 1 % 2 ^ n) (hr : r < d) (hd : d < 2 ^ n) :
    ((a - BitVec.ofNat n r) * BitVec.ofNat n i).ule (BitVec.ofNat n ((2 ^ n - 1 - r) / d)) =
      (a % BitVec.ofNat n d == BitVec.ofNat n r) := by
  have one : BitVec.ofNat n d * BitVec.ofNat n i = 1#n := by
    rw [← BitVec.ofNat_mul]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hi]
  have hx := a.isLt
  have hle : (2 ^ n - 1 - r) / d < 2 ^ n := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have back : BitVec.ofNat n d * ((a - BitVec.ofNat n r) * BitVec.ofNat n i) + BitVec.ofNat n r = a := by
    rw [BitVec.mul_comm (a - _), ← BitVec.mul_assoc, one, BitVec.one_mul, BitVec.sub_add_cancel]
  generalize hq : (a - BitVec.ofNat n r) * BitVec.ofNat n i = q at back
  rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq,
    ← BitVec.toNat_inj, BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
    Nat.mod_eq_of_lt (Nat.lt_trans hr hd), Nat.le_div_iff_mul_le (by omega)]
  constructor
  · intro h
    have e := congrArg BitVec.toNat back
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
      Nat.mod_eq_of_lt (Nat.lt_trans hr hd), Nat.mul_comm d, Nat.mod_eq_of_lt (show q.toNat * d < _ by omega),
      Nat.mod_eq_of_lt (by omega)] at e
    rw [← e, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro h
    have dm := Nat.div_add_mod a.toNat d
    rw [h] at dm
    have : q = BitVec.ofNat n (a.toNat / d) := by
      have : a - BitVec.ofNat n r = BitVec.ofNat n d * BitVec.ofNat n (a.toNat / d) := by
        rw [← BitVec.ofNat_mul]
        have : a = BitVec.ofNat n (d * (a.toNat / d)) + BitVec.ofNat n r := by rw [← BitVec.ofNat_add]; exact ofNat_eq dm.symm
        exact (congrArg (· - BitVec.ofNat n r) this).trans (BitVec.add_sub_cancel _ _)
      rw [← hq, this, BitVec.mul_comm, ← BitVec.mul_assoc, BitVec.mul_comm (BitVec.ofNat n i), one, BitVec.one_mul]
    have hk : a.toNat / d < 2 ^ n := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mul_comm]
    omega

/-- Division by a constant is one multiplication and a shift, if the constant is close enough to `2^s / d`. -/
theorem magic {n s x d m : Nat} (hx : x < 2 ^ n) (hs : n ≤ s) (hd : 0 < d) (lo : 2 ^ s ≤ m * d) (hi : m * d ≤ 2 ^ s + 2 ^ (s - n)) :
    x * m / 2 ^ s = x / d := by
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have hsn : 2 ^ (s - n) * 2 ^ n = 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have dm := Nat.div_add_mod x d
  have hr := Nat.mod_lt x hd
  generalize x / d = q at dm
  generalize x % d = r at dm hr
  apply Nat.div_eq_of_lt_le
  · -- q * 2^s ≤ q * (m * d) ≤ x * m
    calc q * 2 ^ s ≤ q * (m * d) := Nat.mul_le_mul_left _ lo
      _ = d * q * m := by rw [Nat.mul_comm m d, ← Nat.mul_assoc, Nat.mul_comm q d]
      _ ≤ x * m := Nat.mul_le_mul_right _ (by omega)
  · -- multiply by d
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    have h1 : x * (m * d) ≤ x * 2 ^ s + x * 2 ^ (s - n) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hi
    have h2 : x * 2 ^ (s - n) < 2 ^ s := by
      rw [← hsn, Nat.mul_comm]; exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mpr hx
    have h3 : (x + 1) * 2 ^ s ≤ (q + 1) * d * 2 ^ s := Nat.mul_le_mul_right _ (by rw [Nat.succ_mul, Nat.mul_comm q]; omega)
    rw [Nat.mul_assoc x, Nat.mul_right_comm]
    rw [Nat.succ_mul x] at h3
    omega

namespace Term

variable {n : Nat}

/-! ## Upper halves of products -/

/-- The upper 32 bits of the product with `m`, from products of 16-bit halves. -/
def high (a : Term 32 .word) (m : Nat) : Term 32 .word :=
  let lo (a : Term 32 .word) : Term 32 .word := .bin .and a (.lit 65535)
  let up (a : Term 32 .word) : Term 32 .word := .bin .shr a (.lit 16)
  let (ml, mh) := (m % 65536, m / 65536)
  let t := .bin .add (.bin .mul (up a) (.lit ml)) (up (.bin .mul (lo a) (.lit ml)))
  .bin .add (.bin .add (.bin .mul (up a) (.lit mh)) (up t)) (up (.bin .add (.bin .mul (lo a) (.lit mh)) (lo t)))

theorem and_low (a : BitVec 32) : (a &&& 65535#32).toNat = a.toNat % 65536 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 16

theorem high_den (a : Term 32 .word) {m : Nat} (hm : m < 2 ^ 32) (x : BitVec 32) :
    ((high a m).den x).toNat = (a.den x).toNat * m / 2 ^ 32 := by
  have hx := (a.den x).isLt
  simp only [high, den, Op.den, show (BitVec.ofNat 32 16).toNat % 32 = 16 from rfl]
  generalize a.den x = a at *
  have h1 : a.toNat = a.toNat / 65536 * 65536 + a.toNat % 65536 := by omega
  have h2 : m = m / 65536 * 65536 + m % 65536 := by omega
  have ha : a.toNat / 65536 ≤ 65535 := by omega
  have hb : a.toNat % 65536 ≤ 65535 := by omega
  have hc : m / 65536 ≤ 65535 := by omega
  have hd : m % 65536 ≤ 65535 := by omega
  have e : a.toNat * m = a.toNat / 65536 * (m / 65536) * 4294967296 + (a.toNat / 65536 * (m % 65536)) * 65536 +
      (a.toNat % 65536 * (m / 65536)) * 65536 + a.toNat % 65536 * (m % 65536) := by
    conv => lhs; rw [h1, h2]
    simp only [Nat.add_mul, Nat.mul_add]
    have a1 : ∀ p q : Nat, p * 65536 * (q * 65536) = p * q * 4294967296 := fun p q => by
      rw [Nat.mul_mul_mul_comm]
    have a2 : ∀ p q : Nat, p * 65536 * q = p * q * 65536 := fun p q => Nat.mul_right_comm _ _ _
    have a3 : ∀ p q : Nat, p * (q * 65536) = p * q * 65536 := fun p q => (Nat.mul_assoc _ _ _).symm
    rw [a1, a2, a3]; omega
  have b1 := Nat.mul_le_mul ha hc
  have b2 := Nat.mul_le_mul ha hd
  have b3 := Nat.mul_le_mul hb hc
  have b4 := Nat.mul_le_mul hb hd
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, and_low, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show m % 65536 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show m / 65536 < 2 ^ 32 by omega), Nat.reducePow]
  rw [e]
  generalize a.toNat / 65536 * (m / 65536) = p1 at *
  generalize a.toNat / 65536 * (m % 65536) = p2 at *
  generalize a.toNat % 65536 * (m / 65536) = p3 at *
  generalize a.toNat % 65536 * (m % 65536) = p4 at *
  omega

/-! ## Quotients and rests by a constant -/

/-- `a op k`, without an operation that does nothing. -/
def by_ (op : Op) (a : Term n .word) (k : Nat) : Term n .word :=
  if k = 0 ∧ (op = .add ∨ op = .sub ∨ op = .shl ∨ op = .shr ∨ op = .or ∨ op = .xor) then a else .bin op a (.lit k)

theorem by_den (op : Op) (a : Term n .word) (k : Nat) (x : BitVec n) :
    (by_ op a k).den x = op.den (a.den x) (BitVec.ofNat n k) := by
  unfold by_
  split
  · rename_i h
    obtain ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ := h <;> simp [Op.den]
  · rfl

theorem shr_den (a : BitVec n) {k : Nat} (h : k < n) : (Op.den .shr a (BitVec.ofNat n k)).toNat = a.toNat / 2 ^ k := by
  have : k < 2 ^ n := Nat.lt_trans h Nat.lt_two_pow_self
  rw [Op.den, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]

/-- `a / (2^t * d)`: first the shift by `t`, then the upper half of the product with `m`, then the shift to `2^s`. -/
def divOnce (a : Term 32 .word) (t d s m : Nat) : Option (Term 32 .word) :=
  if t < 32 ∧ 0 < d ∧ 32 ≤ s ∧ s < 64 ∧ m < 2 ^ 32 ∧ 2 ^ t * d < 2 ^ 32 ∧ 2 ^ s ≤ m * d ∧ m * d ≤ 2 ^ s + 2 ^ (s - (32 - t)) then
    some (by_ .shr (high (by_ .shr a t) m) (s - 32))
  else none

theorem divOnce_den {a e : Term 32 .word} {t d s m : Nat} (h : divOnce a t d s m = some e) (x : BitVec 32) :
    e.den x = a.den x / BitVec.ofNat 32 (2 ^ t * d) := by
  unfold divOnce at h
  split at h
  · rename_i c
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := c
    cases h
    apply BitVec.eq_of_toNat_eq
    rw [by_den, shr_den _ (by omega), high_den _ c5, by_den, shr_den _ c1, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c6,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 32 + (s - 32) = s by omega, ← Nat.div_div_eq_div_mul]
    refine magic (n := 32 - t) ?_ (by omega) c2 c7 c8
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 32 - t + t = 32 by omega]
    exact (a.den x).isLt
  · cases h

/-- `a / d` with a factor `2^32 + m`, one bit too long for a word. -/
def divLong (a : Term 32 .word) (d s m : Nat) : Option (Term 32 .word) :=
  if 0 < d ∧ d < 2 ^ 32 ∧ 33 ≤ s ∧ s < 64 ∧ m < 2 ^ 32 ∧ 2 ^ s ≤ (2 ^ 32 + m) * d ∧ (2 ^ 32 + m) * d ≤ 2 ^ s + 2 ^ (s - 32) then
    some (by_ .shr (.bin .add (.bin .shr (.bin .sub a (high a m)) (.lit 1)) (high a m)) (s - 33))
  else none

theorem divLong_den {a e : Term 32 .word} {d s m : Nat} (h : divLong a d s m = some e) (x : BitVec 32) :
    e.den x = a.den x / BitVec.ofNat 32 d := by
  unfold divLong at h
  split at h
  · rename_i c
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    cases h
    have hx := (a.den x).isLt
    apply BitVec.eq_of_toNat_eq
    rw [by_den, shr_den _ (by omega), BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c2, ← magic hx (by omega) c1 c6 c7]
    have hh := high_den a c5 x
    have : (a.den x).toNat * m / 2 ^ 32 ≤ (a.den x).toNat :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
    have e : ((bin .add (.bin .shr (.bin .sub a (high a m)) (.lit 1)) (high a m)).den x).toNat =
        (a.den x).toNat * (2 ^ 32 + m) / 2 ^ 33 := by
      show (Op.den .add (Op.den .shr (Op.den .sub (a.den x) ((high a m).den x)) (BitVec.ofNat 32 1)) ((high a m).den x)).toNat = _
      rw [Op.den, BitVec.toNat_add, shr_den _ (by omega), Op.den, BitVec.toNat_sub, hh, Nat.mul_add]
      omega
    rw [e, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 33 + (s - 33) = s by omega]
  · cases h

/-- The number of zero bits at the end. -/
def zerosOf (d : Nat) : Nat := ((List.range 64).find? fun i => d.testBit i).getD 0

/-- `a / d` for a constant `d`, without a division if one is found. -/
def divBy (a : Term n .word) (d : Nat) : Term n .word :=
  let t := zerosOf d
  if d = 2 ^ t ∧ t < n then by_ .shr a t else
    if h : n = 32 then
      let try_ (t : Nat) : Option (Term 32 .word) :=
        (List.range 32).firstM fun i => divOnce (h ▸ a) t (d / 2 ^ t) (32 + i) (2 ^ (32 + i) / (d / 2 ^ t) + 1)
      let long : Option (Term 32 .word) := (List.range 31).firstM fun i => divLong (h ▸ a) d (33 + i) (2 ^ (33 + i) / d + 1 - 2 ^ 32)
      if d = 2 ^ t * (d / 2 ^ t) then h ▸ ((try_ 0 <|> try_ t <|> long).getD (.bin .div (h ▸ a) (.lit d)))
      else .bin .div a (.lit d)
    else .bin .div a (.lit d)

theorem firstM_some {α β : Type} {f : α → Option β} {l : List α} {b : β} (h : l.firstM f = some b) : ∃ a, f a = some b := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.firstM] at h
    cases e : f a with
    | some c => rw [e] at h; exact ⟨a, e.trans h⟩
    | none => rw [e] at h; exact ih h

theorem orElse_some {α : Type} {a b : Option α} {c : α} (h : (a <|> b) = some c) : a = some c ∨ b = some c := by
  cases a with
  | none => exact .inr h
  | some a => exact .inl h

theorem divBy_den (a : Term n .word) (d : Nat) (x : BitVec n) : (divBy a d).den x = a.den x / BitVec.ofNat n d := by
  unfold divBy
  simp only
  split
  · rename_i h
    generalize zerosOf d = t at h
    obtain ⟨rfl, ht⟩ := h
    apply BitVec.eq_of_toNat_eq
    rw [by_den, shr_den _ ht, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) ht)]
  · split
    · rename_i h
      subst h
      split
      · rename_i h'
        simp only
        generalize hg : (HOrElse.hOrElse (α := Option (Term 32 .word)) (List.firstM _ _) _ : Option (Term 32 .word)) = o
        cases o with
        | none => rfl
        | some e =>
          simp only [Option.getD_some]
          rcases orElse_some hg with hg | hg
          · obtain ⟨i, hi⟩ := firstM_some hg
            rw [divOnce_den hi]; congr 2; simp
          · rcases orElse_some hg with hg | hg
            · obtain ⟨i, hi⟩ := firstM_some hg
              rw [divOnce_den hi, ← h']
            · obtain ⟨i, hi⟩ := firstM_some hg
              exact divLong_den hi x
      · rfl
    · rfl

/-- `a % d` for a constant `d`. -/
def modBy (a : Term n .word) (d : Nat) : Term n .word :=
  if d = 2 ^ zerosOf d ∧ zerosOf d < n then .bin .and a (.lit (d - 1)) else
    match divBy a d with
    | .bin .div _ _ => .bin .mod a (.lit d)
    | q => .bin .sub a (.bin .mul q (.lit d))

theorem mask_mod (a : BitVec n) {t : Nat} (h : t < n) : (a &&& BitVec.ofNat n (2 ^ t - 1)).toNat = a.toNat % 2 ^ t := by
  have := Nat.pow_lt_pow_right (a := 2) (by omega) h
  have := Nat.two_pow_pos t
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

theorem mod_eq (a d : BitVec n) : a % d = a - a / d * d := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Nat.div_add_mod a.toNat d.toNat
  have h2 := a.isLt
  rw [Nat.mul_comm] at h1
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod, Nat.mod_eq_of_lt (show a.toNat / d.toNat * d.toNat < _ by omega)]
  generalize a.toNat / d.toNat * d.toNat = q at *
  generalize a.toNat % d.toNat = r at *
  generalize a.toNat = u at *
  rw [show 2 ^ n - q + u = r + 2 ^ n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem modBy_den (a : Term n .word) (d : Nat) (x : BitVec n) : (modBy a d).den x = a.den x % BitVec.ofNat n d := by
  unfold modBy
  split
  · rename_i h
    generalize zerosOf d = t at h
    obtain ⟨rfl, ht⟩ := h
    apply BitVec.eq_of_toNat_eq
    show (a.den x &&& BitVec.ofNat n (2 ^ t - 1)).toNat = _
    rw [mask_mod _ ht, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) ht)]
  · have := divBy_den a d x
    split
    · rfl
    · show a.den x - (divBy a d).den x * _ = _
      rw [this]; exact (mod_eq _ _).symm

/-! ## Tests of a rest -/

/-- The inverse of an odd number modulo `2^n`, by Newton's method. -/
def inverse (n d : Nat) : Nat := (List.range 6).foldl (fun i _ => i * (2 ^ n * d + 2 - d * i % 2 ^ n) % 2 ^ n) d

/-- `a % d == r` for an odd `d`. -/
def oddTest (a : Term n .word) (d r : Nat) : Term n .cond :=
  if d * inverse n d % 2 ^ n = 1 % 2 ^ n ∧ r < d ∧ d < 2 ^ n then
    .cmp .le (.bin .mul (by_ .sub a r) (.lit (inverse n d))) (.lit ((2 ^ n - 1 - r) / d))
  else .cmp .eq (modBy a d) (.lit r)

theorem oddTest_den (a : Term n .word) (d r : Nat) (x : BitVec n) :
    (oddTest a d r).den x = (a.den x % BitVec.ofNat n d == BitVec.ofNat n r) := by
  unfold oddTest
  split
  · rename_i h
    show ((by_ .sub a r).den x * _).ule _ = _
    rw [by_den]; exact odd_test _ h.1 h.2.1 h.2.2
  · exact congrArg (· == BitVec.ofNat n r) (modBy_den a d x)

/-- `a % d == r`. An even `d` is a power of two and an odd number. -/
def restTest (a : Term n .word) (d r : Nat) : Term n .cond :=
  let t := zerosOf d
  if d = 2 ^ t ∧ t < n then .cmp .eq (.bin .and a (.lit (d - 1))) (.lit r) else
    if 0 < t ∧ t < n ∧ d = 2 ^ t * (d / 2 ^ t) ∧ d < 2 ^ n ∧ r < d then
      .and (.cmp .eq (.bin .and a (.lit (2 ^ t - 1))) (.lit (r % 2 ^ t))) (oddTest (.bin .shr a (.lit t)) (d / 2 ^ t) (r / 2 ^ t))
    else oddTest a d r

theorem restTest_den (a : Term n .word) (d r : Nat) (x : BitVec n) :
    (restTest a d r).den x = (a.den x % BitVec.ofNat n d == BitVec.ofNat n r) := by
  unfold restTest
  simp only
  split
  · rename_i h
    have := modBy_den a d x
    unfold modBy at this
    rw [ite_eq_left h] at this
    show ((bin .and a (.lit (d - 1))).den x == BitVec.ofNat n r) = _
    rw [this]
  · split
    · rename_i h
      obtain ⟨h0, h1, h2, h3, h4⟩ := h
      show (_ && (oddTest _ _ _).den x) = _
      rw [oddTest_den]
      generalize zerosOf d = t at *
      generalize d / 2 ^ t = e at *
      subst h2
      show ((a.den x &&& BitVec.ofNat n (2 ^ t - 1)) == BitVec.ofNat n (r % 2 ^ t) && (Op.den .shr (a.den x) (BitVec.ofNat n t) % _ == _)) = _
      have ht := Nat.two_pow_pos t
      have hlt := Nat.pow_lt_pow_right (a := 2) (by omega) h1
      have he : e < 2 ^ n := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ht) h3
      have hr2 : r / 2 ^ t < e := (Nat.div_lt_iff_lt_mul ht).mpr (by rw [Nat.mul_comm]; exact h4)
      have hr1 := Nat.mod_lt r ht
      rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj,
        ← BitVec.toNat_inj, mask_mod _ h1, BitVec.toNat_umod, BitVec.toNat_umod, shr_den _ h1]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (show r % 2 ^ t < 2 ^ n by omega),
        Nat.mod_eq_of_lt (show r / 2 ^ t < 2 ^ n by omega), Nat.mod_eq_of_lt (show r < 2 ^ n by omega), Nat.mod_mul]
      have dm := Nat.div_add_mod r (2 ^ t)
      constructor
      · rintro ⟨e1, e2⟩; rw [e1, e2]; omega
      · intro e
        have m1 := Nat.mod_lt (a.den x).toNat ht
        generalize (a.den x).toNat % 2 ^ t = u at *
        generalize (a.den x).toNat / 2 ^ t % _ = w at *
        have e1 : u = r % 2 ^ t := by rw [← e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m1]
        have e2 : w = r / 2 ^ t := by rw [← e, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt m1, Nat.zero_add]
        exact ⟨e1, e2⟩
    · exact oddTest_den _ _ _ _

/-! ## All of it -/

/-- The opposite of a condition. -/
def neg : {k : Kind} → Term n k → Term n k
  | _, .bool b => .bool !b
  | _, .cmp .eq a b => .cmp .ne a b
  | _, .cmp .ne a b => .cmp .eq a b
  | _, .cmp .lt a b => .cmp .le b a
  | _, .cmp .le a b => .cmp .lt b a
  | _, .and a b => .or a.neg b.neg
  | _, .or a b => .and a.neg b.neg
  | _, .not a => a
  | _, .x => .x
  | _, .lit v => .lit v
  | _, .bin op a b => .bin op a b
  | _, .ite c a b => .ite c a b

theorem neg_den : ∀ (t : Term n .cond) (v : BitVec n), t.neg.den v = !t.den v
  | .bool b, _ => rfl
  | .cmp .eq a b, v | .cmp .ne a b, v => by simp [neg, den, Cmp.den, bne]
  | .cmp .lt a b, v | .cmp .le a b, v => by
    simp only [neg, den, Cmp.den, BitVec.ult, BitVec.ule]
    rw [← decide_not]; congr 1; simp
  | .and a b, v => by simp only [neg, den, neg_den a, neg_den b, Bool.not_and]
  | .or a b, v => by simp only [neg, den, neg_den a, neg_den b, Bool.not_or]
  | .not a, v => by simp only [neg, den, Bool.not_not]

def _root_.Entry.Op.swaps (op : Op) : Bool := op matches .add | .mul | .and | .or | .xor

theorem _root_.Entry.Op.swaps_den {op : Op} (h : op.swaps = true) (a b : BitVec n) : op.den a b = op.den b a := by
  cases op <;> first | cases h | skip
  · exact BitVec.add_comm _ _
  · exact BitVec.mul_comm _ _
  · exact BitVec.and_comm _ _
  · exact BitVec.or_comm _ _
  · exact BitVec.xor_comm _ _

def lit? : Term n .word → Option Nat
  | .lit v => some v
  | _ => none

theorem lit_some {t : Term n .word} {v : Nat} (h : t.lit? = some v) : t = .lit v := by
  cases t <;> cases h; rfl

/-- `a op b`, for terms that are simple already. -/
def bin' (op : Op) (a b : Term n .word) : Term n .word :=
  match a.lit?, b.lit? with
  | some u, some v => .lit (op.den (BitVec.ofNat n u) (BitVec.ofNat n v)).toNat
  | _, some v => match op with
    | .div => if v % 2 ^ n = 0 then .lit 0 else divBy a v
    | .mod => if v % 2 ^ n = 0 then a else modBy a v
    | op => by_ op a v
  | some u, none => if op.swaps then by_ op b u else .bin op a b
  | none, none => .bin op a b

theorem bin'_den (op : Op) (a b : Term n .word) (x : BitVec n) : (bin' op a b).den x = op.den (a.den x) (b.den x) := by
  unfold bin'
  split
  · rename_i h1 h2
    rw [lit_some h1, lit_some h2]
    exact (ofNat_eq rfl).symm
  · rename_i h _
    rw [lit_some h]
    have zero : ∀ {v : Nat}, v % 2 ^ n = 0 → BitVec.ofNat n v = 0#n := fun h =>
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, h]; rfl)
    split
    · split
      · rename_i h
        show _ = a.den x / BitVec.ofNat n _
        rw [zero h]; exact BitVec.udiv_zero.symm
      · exact divBy_den _ _ _
    · split
      · rename_i h
        show _ = a.den x % BitVec.ofNat n _
        rw [zero h]; exact BitVec.umod_zero.symm
      · exact modBy_den _ _ _
    · exact by_den _ _ _ _
  · rename_i h1 h2
    split
    · rename_i h; rw [by_den, lit_some h1, Op.swaps_den h]; rfl
    · rfl
  · rfl

/-- `a % d` and `r`, if the test `a == b` says `a % d == r`: also in the form `a / d * d == a`. -/
def rest? (a b : Term n .word) : Option (Term n .word × Nat × Nat) :=
  match a, b with
  | .bin .mod a (.lit d), .lit r => some (a, d, r)
  | .bin .mul (.bin .div a (.lit d)) (.lit d'), b => if d = d' ∧ a = b then some (a, d, 0) else none
  | _, _ => none

theorem rest_den {a b c : Term n .word} {d r : Nat} (h : rest? a b = some (c, d, r)) (x : BitVec n) :
    (a.den x == b.den x) = (c.den x % BitVec.ofNat n d == BitVec.ofNat n r) := by
  unfold rest? at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i h'
      obtain ⟨rfl, rfl⟩ := h'
      cases h
      show (c.den x / BitVec.ofNat n d * BitVec.ofNat n d == c.den x) = _
      rw [mod_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h; rw [h]; exact BitVec.sub_self _
      · intro h
        have := congrArg (· + c.den x / BitVec.ofNat n d * BitVec.ofNat n d) h
        simp only [BitVec.sub_add_cancel] at this
        rw [BitVec.zero_add] at this; exact this.symm
    · cases h
  · cases h

/-- `a op b`, for terms that are simple already. -/
def cmp' (op : Cmp) (a b : Term n .word) : Term n .cond :=
  match a.lit?, b.lit? with
  | some u, some v => .bool (op.den (BitVec.ofNat n u) (BitVec.ofNat n v))
  | _, _ => .cmp op a b

theorem cmp'_den (op : Cmp) (a b : Term n .word) (x : BitVec n) : (cmp' op a b).den x = op.den (a.den x) (b.den x) := by
  unfold cmp'
  split
  · rename_i h1 h2; rw [lit_some h1, lit_some h2]; rfl
  · rfl

/-- `<` and `≤` next to 0 are tests for 0. -/
def edge (op : Cmp) (a b : Term n .word) : Cmp × Term n .word × Term n .word :=
  if 0 < n then match op, a, b with
    | .lt, a, .lit 1 => (.eq, a, .lit 0)
    | .le, a, .lit 0 => (.eq, a, .lit 0)
    | .lt, .lit 0, a => (.ne, a, .lit 0)
    | .le, .lit 1, a => (.ne, a, .lit 0)
    | .eq, .lit u, b => (.eq, b, .lit u)
    | .ne, .lit u, b => (.ne, b, .lit u)
    | op, a, b => (op, a, b)
  else (op, a, b)

theorem edge_den (op : Cmp) (a b : Term n .word) (x : BitVec n) :
    (edge op a b).1.den ((edge op a b).2.1.den x) ((edge op a b).2.2.den x) = op.den (a.den x) (b.den x) := by
  unfold edge
  split
  · rename_i hn
    have one : (1#n).toNat = 1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    have zero : (0#n).toNat = 0 := by simp
    split <;> simp only [Cmp.den, den, BitVec.ult, BitVec.ule, one, zero] <;>
      first
      | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, zero]; omega)
      | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, bne_iff_ne, ne_eq]; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩)
      | (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩)
      | rfl
  · rfl

/-- At most `fuel` operations deep. -/
def go : Nat → {k : Kind} → Term n k → Term n k
  | 0, _, t => t
  | f + 1, _, .bin op a b => bin' op (go f a) (go f b)
  | f + 1, _, .ite c a b => match go f c with
    | .bool true => go f a
    | .bool false => go f b
    | c => .ite c (go f a) (go f b)
  | f + 1, _, .cmp op a b =>
    let (op, a, b) := edge op a b
    match op, rest? a b, rest? b a with
    | .eq, some (a, d, r), _ | .eq, none, some (a, d, r) => restTest (go f a) d r
    | .ne, some (a, d, r), _ | .ne, none, some (a, d, r) => neg (restTest (go f a) d r)
    | op, _, _ => cmp' op (go f a) (go f b)
  | f + 1, _, .and a b => match go f a, go f b with
    | .bool true, c | c, .bool true => c
    | .bool false, _ | _, .bool false => .bool false
    | a, b => .and a b
  | f + 1, _, .or a b => match go f a, go f b with
    | .bool false, c | c, .bool false => c
    | .bool true, _ | _, .bool true => .bool true
    | a, b => .or a b
  | f + 1, _, .not a => neg (go f a)
  | _, _, t => t

theorem go_den (f : Nat) : ∀ {k : Kind} (t : Term n k) (x : BitVec n), (go f t).den x = t.den x := by
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro k t x
    cases t with
    | x | lit | bool => rfl
    | bin op a b => rw [go, bin'_den, ih, ih]; rfl
    | ite c a b =>
      have hc := ih c x
      rw [go, den, ← hc, ← ih a, ← ih b]
      split
      · rename_i h; rw [h]; rfl
      · rename_i h; rw [h]; rfl
      · rfl
    | cmp op a b =>
      rw [den, ← edge_den, go]
      generalize edge op a b = e
      obtain ⟨op, a, b⟩ := e
      simp only
      split
      · rename_i h; rw [restTest_den, ih]; exact (rest_den h x).symm
      · rename_i h; rw [restTest_den, ih, ← rest_den h x]; exact Bool.beq_comm
      · rename_i h; rw [neg_den, restTest_den, ih, ← rest_den h x]; rfl
      · rename_i h; rw [neg_den, restTest_den, ih, ← rest_den h x, Bool.beq_comm]; rfl
      · rw [cmp'_den, ih, ih]
    | and a b =>
      rw [go, den, ← ih a, ← ih b]
      split <;> first | rfl | (rename_i h; rw [h]; simp [den]; done) | (rename_i h _; rw [h]; simp [den]; done) | (rename_i h _ _; rw [h]; simp [den]; done)
    | or a b =>
      rw [go, den, ← ih a, ← ih b]
      split <;> first | rfl | (rename_i h; rw [h]; simp [den]; done) | (rename_i h _; rw [h]; simp [den]; done) | (rename_i h _ _; rw [h]; simp [den]; done)
    | not a => rw [go, neg_den, ih]; rfl

/-- The simple form of a term. -/
def simp {k : Kind} (t : Term n k) : Term n k := go 64 t

theorem simp_den {k : Kind} (t : Term n k) (x : BitVec n) : t.simp.den x = t.den x := go_den _ _ _

end Term
end Entry
