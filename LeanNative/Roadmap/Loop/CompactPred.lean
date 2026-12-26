import LeanNative.Roadmap.Loop.VecReason

/-!
# Tests of one `UInt32`

`Pred` is a small language of tests. `keep` is the Lean function, written so that for a given test it is by
definition the text a user writes (`fun x => x % 3 == 0`); `scalar` is the expression of `K`.
`dvd d inv` tests `x % d == 0` by `x * inv ≤ (2^32 - 1) / d`, where `inv` is the inverse of `d` modulo `2^32`:
`Pred.good` checks `d * inv = 1`, so there is none for an even `d`.
-/

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3

inductive Pred where
  | dvd (d inv : UInt32)
  | eq (c : UInt32) | ne (c : UInt32) | lt (c : UInt32) | le (c : UInt32) | gt (c : UInt32) | ge (c : UInt32)
  /-- `x &&& m == c` -/
  | mask (m c : UInt32)
  | conj (a b : Pred) | disj (a b : Pred) | neg (a : Pred)
  deriving Repr, DecidableEq, Inhabited

namespace Pred

/-- The test as a Lean function. -/
def keep : Pred → UInt32 → Bool
  | .dvd d _, x => x % d == 0
  | .eq c, x => x == c
  | .ne c, x => x != c
  | .lt c, x => decide (x < c)
  | .le c, x => decide (x ≤ c)
  | .gt c, x => decide (c < x)
  | .ge c, x => decide (c ≤ x)
  | .mask m c, x => x &&& m == c
  | .conj a b, x => a.keep x && b.keep x
  | .disj a b, x => a.keep x || b.keep x
  | .neg a, x => !a.keep x

/-- The inverses are inverses. -/
def good : Pred → Bool
  | .dvd d inv => d.toBitVec * inv.toBitVec == 1#32
  | .conj a b | .disj a b => a.good && b.good
  | .neg a => a.good
  | _ => true

/-- The number of multiples of `d` below `2^32`, without 0. -/
def quot (d : UInt32) : BitVec 32 := BitVec.ofNat 32 ((2 ^ 32 - 1) / d.toNat)

/-- The test as the machine does it. -/
def bit : Pred → BitVec 32 → Bool
  | .dvd d inv, x => (x * inv.toBitVec).ule (quot d)
  | .eq c, x => x == c.toBitVec
  | .ne c, x => x != c.toBitVec
  | .lt c, x => x.ult c.toBitVec
  | .le c, x => x.ule c.toBitVec
  | .gt c, x => c.toBitVec.ult x
  | .ge c, x => c.toBitVec.ule x
  | .mask m c, x => x &&& m.toBitVec == c.toBitVec
  | .conj a b, x => a.bit x && b.bit x
  | .disj a b, x => a.bit x || b.bit x
  | .neg a, x => !a.bit x

theorem dvd_test {d i x : BitVec 32} (h : d * i = 1#32) :
    (x * i).ule (BitVec.ofNat 32 ((2 ^ 32 - 1) / d.toNat)) = (x % d == 0#32) := by
  have h1 : d.toNat * i.toNat % 2 ^ 32 = 1 := by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_mul] at this
  have hd : 0 < d.toNat := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at h1; cases h1
  have hx := x.isLt
  have hq : (2 ^ 32 - 1) / d.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [Bool.eq_iff_iff, BitVec.ule, decide_eq_true_iff, beq_iff_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    Nat.le_div_iff_mul_le hd]
  have hy : (x * i).toNat * d.toNat % 2 ^ 32 = x.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm i.toNat, Nat.mul_mod, h1, Nat.mul_one,
      Nat.mod_mod]
    exact Nat.mod_eq_of_lt hx
  constructor
  · intro hle
    rw [Nat.mod_eq_of_lt (by omega)] at hy
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, ← hy, Nat.mul_mod_left]; rfl
  · intro e
    have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_umod] at e
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (show x.toNat % d.toNat = 0 from e)
    have hkl : k < 2 ^ 32 := by have := Nat.le_mul_of_pos_left k hd; omega
    have : (x * i).toNat = k := by
      rw [BitVec.toNat_mul, hk, Nat.mul_comm d.toNat, Nat.mul_assoc, Nat.mul_mod, h1, Nat.mul_one, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hkl
    rw [this, Nat.mul_comm, ← hk]; omega

theorem beq_bits (a b : UInt32) : (a.toBitVec == b.toBitVec) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt32.toBitVec_inj]

theorem bit_eq (p : Pred) (h : p.good = true) (x : UInt32) : p.bit x.toBitVec = p.keep x := by
  induction p with
  | dvd d inv => exact (dvd_test (eq_of_beq h)).trans (beq_bits (x % d) 0)
  | eq c => exact beq_bits x c
  | ne c => exact congrArg not (beq_bits x c)
  | lt c | le c | gt c | ge c => rfl
  | mask m c => exact beq_bits (x &&& m) c
  | conj a b iha ihb =>
    have h := (Bool.and_eq_true _ _).mp (show (a.good && b.good) = true from h)
    exact congr (congrArg and (iha h.1)) (ihb h.2)
  | disj a b iha ihb =>
    have h := (Bool.and_eq_true _ _).mp (show (a.good && b.good) = true from h)
    exact congr (congrArg or (iha h.1)) (ihb h.2)
  | neg a ih => exact congrArg not (ih h)

def k32 (c : UInt32) : Exp .i32 := .lit c.toBitVec

/-- The test of 32-bit variable `x`. -/
def scalar (x : Exp .i32) : Pred → Exp .i1
  | .dvd d inv => .cmp .ule (.bin .mul x (k32 inv)) (.lit (quot d))
  | .eq c => .cmp .eq x (k32 c)
  | .ne c => .cmp .ne x (k32 c)
  | .lt c => .cmp .ult x (k32 c)
  | .le c => .cmp .ule x (k32 c)
  | .gt c => .cmp .ult (k32 c) x
  | .ge c => .cmp .ule (k32 c) x
  | .mask m c => .cmp .eq (.bin .and_ x (k32 m)) (k32 c)
  | .conj a b => .bin .and_ (a.scalar x) (b.scalar x)
  | .disj a b => .bin .or_ (a.scalar x) (b.scalar x)
  | .neg a => .bin .xor (a.scalar x) (.lit 1#1)

theorem ofBool_and (a b : Bool) : BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl
theorem ofBool_or (a b : Bool) : BitVec.ofBool a ||| BitVec.ofBool b = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl
theorem ofBool_not (a : Bool) : BitVec.ofBool a ^^^ 1#1 = BitVec.ofBool (!a) := by cases a <;> rfl

theorem scalar_eval {env : Env} {x : Exp .i32} (p : Pred) :
    (p.scalar x).eval env = BitVec.ofBool (p.bit (x.eval env)) := by
  induction p with
  | conj a b iha ihb =>
    refine Eq.trans ?_ (ofBool_and _ _)
    exact congr (congrArg (fun a b : BitVec 1 => a &&& b) iha) ihb
  | disj a b iha ihb =>
    refine Eq.trans ?_ (ofBool_or _ _)
    exact congr (congrArg (fun a b : BitVec 1 => a ||| b) iha) ihb
  | neg a ih => exact (congrArg (fun a : BitVec 1 => a ^^^ 1#1) ih).trans (ofBool_not _)
  | dvd | eq | ne | lt | le | gt | ge | mask => with_unfolding_all rfl

end Pred

end LeanNative.Loop.Compact
