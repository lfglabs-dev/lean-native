import Plans.Slots
import Rules.Total

/-!
# Terms on lanes of 64 bits

A lane holds a number of 32 bits. The lowering has no shift to the left for vectors, and a product of lanes is one of their lower halves, so
`Term.lane` writes a term without the first and with masks for the second.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop

set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

/-- The lowering for ARM64 has no shift to the left for vectors, but it has products. -/
def Term.noShl {n : Nat} : {k : Kind} → Term n k → Term n k
  | _, .bin .shl a (.lit d) => .bin .mul a.noShl (.lit (2 ^ (d % 2 ^ n % n)))
  | _, .bin op a b => .bin op a.noShl b.noShl
  | _, .ite c a b => .ite c.noShl a.noShl b.noShl
  | _, .cmp op a b => .cmp op a.noShl b.noShl
  | _, .and a b => .and a.noShl b.noShl
  | _, .or a b => .or a.noShl b.noShl
  | _, .not a => .not a.noShl
  | _, t => t

/-- `a` without its upper 32 bits. -/
def Term.masked : Term 64 .word → Term 64 .word
  | .bin .and a (.lit 4294967295) => .bin .and a (.lit 4294967295)
  | a => .bin .and a (.lit 4294967295)

/-- The constant of a product goes to the right. -/
def Term.times (a b : Term 64 .word) : Term 64 .word := if a.lit?.isSome then .bin .mul b a else .bin .mul a b

/-- A lane has the lower half of a product, and only that. So where the upper bits do not matter, `exact` is false, a product gets a mask. -/
def Term.lowMul : (exact : Bool) → {k : Kind} → Term 64 k → Term 64 k
  | false, _, .bin .mul a b => (Term.times (a.lowMul false) (b.lowMul false)).masked
  | _, _, .bin .and a (.lit 4294967295) => (a.lowMul false).masked
  | e, _, .bin .add a b => .bin .add (a.lowMul e) (b.lowMul e)
  | e, _, .bin .sub a b => .bin .sub (a.lowMul e) (b.lowMul e)
  | e, _, .bin .and a b => .bin .and (a.lowMul e) (b.lowMul e)
  | e, _, .bin .or a b => .bin .or (a.lowMul e) (b.lowMul e)
  | e, _, .bin .xor a b => .bin .xor (a.lowMul e) (b.lowMul e)
  | _, _, .bin op a b => .bin op (a.lowMul true) (b.lowMul true)
  | e, _, .ite c a b => .ite (c.lowMul true) (a.lowMul e) (b.lowMul e)
  | _, _, .cmp op a b => .cmp op (a.lowMul true) (b.lowMul true)
  | _, _, .and a b => .and (a.lowMul true) (b.lowMul true)
  | _, _, .or a b => .or (a.lowMul true) (b.lowMul true)
  | _, _, .not a => .not (a.lowMul true)
  | _, _, t => t

/-- The term on a number of 32 bits in a lane of 64. -/
def Term.lane {k : Kind} (t : Term 32 k) : Term 64 k := (t.widen 64 true).simp.noShl.adds.lowMul true

theorem Term.noShl_bin {n : Nat} {op : Op} {a b : Term n .word} (h : ∀ d, op = .shl → b = .lit d → False) :
    (Term.bin op a b).noShl = .bin op a.noShl b.noShl := by
  cases op <;> cases b <;> first | rfl | exact (h _ rfl rfl).elim

theorem Term.noShl_den {n : Nat} (x : BitVec n) {k : Kind} (t : Term n k) : t.noShl.den x = t.den x := by
  induction t with
  | x | lit | bool => rfl
  | cmp _ _ _ h1 h2 | and _ _ h1 h2 | or _ _ h1 h2 => simp only [Term.noShl, Term.den, h1, h2]
  | ite _ _ _ h1 h2 h3 => simp only [Term.noShl, Term.den, h1, h2, h3]
  | not _ h => simp only [Term.noShl, Term.den, h]
  | bin op a b h1 h2 =>
    by_cases h : ∃ d, op = .shl ∧ b = .lit d
    · obtain ⟨d, rfl, rfl⟩ := h
      simp only [Term.noShl, Term.den, h1, Op.den]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod_mod]
    · rw [Term.noShl_bin fun d e1 e2 => h ⟨d, e1, e2⟩]
      simp only [Term.den, h1, h2]

theorem Term.masked_den (a : Term 64 .word) (x : BitVec 64) : a.masked.den x = a.den x &&& 4294967295#64 := by
  unfold Term.masked
  split
  · show _ &&& 4294967295#64 = (_ &&& 4294967295#64) &&& 4294967295#64
    rw [BitVec.and_assoc, BitVec.and_self]
  · rfl

theorem Term.times_den (a b : Term 64 .word) (x : BitVec 64) : (Term.times a b).den x = a.den x * b.den x := by
  unfold Term.times
  split
  · exact BitVec.mul_comm _ _
  · rfl

/-- Equal, or equal in the lower 32 bits. -/
def Low : Bool → {k : Kind} → k.T 64 → k.T 64 → Prop
  | false, .word, a, b => a.setWidth 32 = b.setWidth 32
  | _, _, a, b => a = b

theorem Low.of_eq {e : Bool} {k : Kind} {a b : k.T 64} (h : a = b) : Low e a b := by
  subst h; cases e <;> cases k <;> rfl

theorem low_mask {a b : BitVec 64} (h : a.setWidth 32 = b.setWidth 32) : a &&& 4294967295#64 = b &&& 4294967295#64 := by
  have k : ∀ v : BitVec 64, (v &&& 4294967295#64).toNat = (v.setWidth 32).toNat := fun v => by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  exact BitVec.eq_of_toNat_eq (by rw [k, k, h])

theorem mask_low (a : BitVec 64) : (a &&& 4294967295#64).setWidth 32 = a.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth]
  exact (congrArg (· % 2 ^ 32) (Nat.and_two_pow_sub_one_eq_mod a.toNat 32)).trans (Nat.mod_mod _ _)

theorem Low.bin {e : Bool} {op : Op} (h : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .and ∨ op = .or ∨ op = .xor) {a a' b b' : BitVec 64}
    (ha : Low (k := .word) e a a') (hb : Low (k := .word) e b b') : Low (k := .word) e (op.den a b) (op.den a' b') := by
  cases e with
  | true =>
    have ha : a = a' := ha
    have hb : b = b' := hb
    rw [ha, hb]; exact .of_eq rfl
  | false =>
    have ha : a.setWidth 32 = a'.setWidth 32 := ha
    have hb : b.setWidth 32 = b'.setWidth 32 := hb
    show (op.den a b).setWidth 32 = (op.den a' b').setWidth 32
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Op.den]
    · rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide), ha, hb]
    · have k := congrArg BitVec.toNat ha
      have l := congrArg BitVec.toNat hb
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub] at k l ⊢
      omega
    · rw [BitVec.setWidth_mul _ _ (by decide), BitVec.setWidth_mul _ _ (by decide), ha, hb]
    · rw [BitVec.setWidth_and, BitVec.setWidth_and, ha, hb]
    · rw [BitVec.setWidth_or, BitVec.setWidth_or, ha, hb]
    · rw [BitVec.setWidth_xor, BitVec.setWidth_xor, ha, hb]

theorem Term.lowMul_den (x : BitVec 64) (e : Bool) {k : Kind} (t : Term 64 k) : Low e ((t.lowMul e).den x) (t.den x) := by
  have eqs : ∀ {k : Kind} {a b : k.T 64}, Low true a b → a = b := fun {k _ _} h => by cases k <;> exact h
  fun_induction Term.lowMul e t with
  | case1 a b ha hb =>
    show ((Term.masked _).den x).setWidth 32 = _
    rw [Term.masked_den, mask_low, Term.times_den]
    exact Low.bin (op := .mul) (e := false) (by simp) ha hb
  | case2 e a ha =>
    refine .of_eq ?_
    rw [Term.masked_den]; exact low_mask ha
  | case3 e a b ha hb | case4 e a b ha hb | case5 e a b _ ha hb | case6 e a b ha hb | case7 e a b ha hb =>
    exact Low.bin (by simp) ha hb
  | case8 e op a b _ _ _ _ _ _ _ ha hb => refine .of_eq ?_; simp only [Term.den, eqs ha, eqs hb]
  | case9 e c a b hc ha hb =>
    have hc := eqs hc
    simp only [Term.den, hc]
    cases c.den x
    · exact hb
    · exact ha
  | case10 e op a b ha hb => refine .of_eq ?_; simp only [Term.den, eqs ha, eqs hb]
  | case11 e a b ha hb => refine .of_eq ?_; simp only [Term.den, eqs ha, eqs hb]
  | case12 e a b ha hb => refine .of_eq ?_; simp only [Term.den, eqs ha, eqs hb]
  | case13 e a ha => refine .of_eq ?_; simp only [Term.den, eqs ha]
  | case14 => exact .of_eq rfl

theorem lane_word (t : Term 32 .word) (x : BitVec 32) : t.lane.den (x.setWidth 64) = (t.den x).setWidth 64 :=
  (Term.lowMul_den _ true _ : _ = _).trans ((Term.adds_den _ _).trans
    ((Term.noShl_den _ _).trans ((Term.simp_den _ _).trans (widen_word (by decide) (by decide) x t))))
theorem lane_cond (t : Term 32 .cond) (x : BitVec 32) : t.lane.den (x.setWidth 64) = t.den x :=
  (Term.lowMul_den _ true _ : _ = _).trans ((Term.adds_den _ _).trans
    ((Term.noShl_den _ _).trans ((Term.simp_den _ _).trans (widen_cond (by decide) (by decide) x t))))

end Entry
