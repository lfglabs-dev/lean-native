/-! # The theorems behind `Driver.ParityButterfly`

They need nothing but Lean's `Init`, so that `Driver.Carried` can take them into the environment of any program.
Every runtime definition uses `Nat.fold`, `Nat.add` (`half + half`), and dependent in-bounds `Array` operations
(`a[idx]'h`, `a.set idx v h`), avoiding recursion, `Nat.pow`, `Nat.shiftLeft`, `Nat.shiftRight`, and panicking `!` calls. -/

universe u
namespace LeanNative.Driver.ButterflyLaws

/-- Algebraic laws for `(zero, add, sub)` satisfied by `Int`, `UInt32`, `UInt64`, `Int32`, and `Int64`,
    expressed as a plain `Prop` conjunction so `Driver.Carried` carries zero custom inductive/structure types. -/
def LawfulGroupOps {α : Type u} (zero : α) (add sub : α → α → α) : Prop :=
  (∀ x, add zero x = x) ∧
  (∀ x, add x zero = x) ∧
  (∀ x, sub x zero = x) ∧
  (∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)) ∧
  (∀ a b c d, sub (add a b) (add c d) = add (sub a c) (sub b d)) ∧
  (∀ a b c d, add (sub a b) (sub c d) = sub (add a c) (add b d)) ∧
  (∀ a b c d, sub (sub a b) (sub c d) = sub (sub a c) (sub b d)) ∧
  (∀ a b c d, add (add a b) (sub c d) = add (add a c) (sub b d)) ∧
  (∀ a b c d, add (sub a b) (add c d) = sub (add a c) (sub b d)) ∧
  (∀ a b c d, sub (add a b) (sub c d) = add (sub a c) (add b d)) ∧
  (∀ a b c d, sub (sub a b) (add c d) = sub (sub a c) (add b d))

theorem bv_pp_add_pp {w : Nat} (a b c d : BitVec w) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [BitVec.add_assoc, ← BitVec.add_assoc b c d, BitVec.add_comm b c, BitVec.add_assoc c b d, ← BitVec.add_assoc]

theorem bv_sub_eq {w : Nat} (a b : BitVec w) : a - b = a + (-b) := BitVec.sub_eq_add_neg a b

theorem bv_neg_add {w : Nat} (a b : BitVec w) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = 0#w := by
    rw [bv_pp_add_pp a b (-a) (-b), ← bv_sub_eq, ← bv_sub_eq, BitVec.sub_self, BitVec.sub_self, BitVec.zero_add]
  calc -(a + b)
    _ = 0#w + -(a + b) := (BitVec.zero_add _).symm
    _ = ((-a + -b) + (a + b)) + -(a + b) := by rw [BitVec.add_comm (-a + -b) (a + b), h1]
    _ = (-a + -b) + ((a + b) + -(a + b)) := by rw [BitVec.add_assoc]
    _ = -a + -b := by rw [← bv_sub_eq (a + b) (a + b), BitVec.sub_self, BitVec.add_zero]

theorem bv_neg_neg {w : Nat} (a : BitVec w) : -(-a) = a := @BitVec.neg_neg w a

theorem bv_pp_sub_pp {w : Nat} (a b c d : BitVec w) : (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [bv_sub_eq, bv_neg_add]; exact bv_pp_add_pp a b (-c) (-d)

theorem bv_pm_add_pm {w : Nat} (a b c d : BitVec w) : (a - b) + (c - d) = (a + c) - (b + d) := by
  simp only [bv_sub_eq, bv_neg_add]; exact bv_pp_add_pp a (-b) c (-d)

theorem bv_pm_sub_pm {w : Nat} (a b c d : BitVec w) : (a - b) - (c - d) = (a - c) - (b - d) := by
  simp only [bv_sub_eq, bv_neg_add, bv_neg_neg]; exact bv_pp_add_pp a (-b) (-c) d

theorem bv_pp_add_pm {w : Nat} (a b c d : BitVec w) : (a + b) + (c - d) = (a + c) + (b - d) := by
  simp only [bv_sub_eq]; exact bv_pp_add_pp a b c (-d)

theorem bv_pm_add_pp {w : Nat} (a b c d : BitVec w) : (a - b) + (c + d) = (a + c) - (b - d) := by
  simp only [bv_sub_eq, bv_neg_add, bv_neg_neg]; exact bv_pp_add_pp a (-b) c d

theorem bv_pp_sub_pm {w : Nat} (a b c d : BitVec w) : (a + b) - (c - d) = (a - c) + (b + d) := by
  simp only [bv_sub_eq, bv_neg_add, bv_neg_neg]; exact bv_pp_add_pp a b (-c) d

theorem bv_pm_sub_pp {w : Nat} (a b c d : BitVec w) : (a - b) - (c + d) = (a - c) - (b + d) := by
  simp only [bv_sub_eq, bv_neg_add]; exact bv_pp_add_pp a (-b) (-c) (-d)

theorem lawful_opsU32 : LawfulGroupOps (0 : UInt32) (· + ·) (· - ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; apply UInt32.toBitVec_inj.mp; simp
  · intro x; apply UInt32.toBitVec_inj.mp; simp
  · intro x; apply UInt32.toBitVec_inj.mp; simp
  · intro a b c d; apply UInt32.toBitVec_inj.mp; exact bv_pp_add_pp _ _ _ _
  · intro a b c d; apply UInt32.toBitVec_inj.mp; exact bv_pp_sub_pp _ _ _ _
  · intro a b c d; apply UInt32.toBitVec_inj.mp; exact bv_pm_add_pm _ _ _ _
  · intro a b c d; apply UInt32.toBitVec_inj.mp; exact bv_pm_sub_pm _ _ _ _
  · intro a b c d; apply UInt32.toBitVec_inj.mp; exact bv_pp_add_pm _ _ _ _
  · intro a b c d; apply UInt32.toBitVec_inj.mp; exact bv_pm_add_pp _ _ _ _
  · intro a b c d; apply UInt32.toBitVec_inj.mp; exact bv_pp_sub_pm _ _ _ _
  · intro a b c d; apply UInt32.toBitVec_inj.mp; exact bv_pm_sub_pp _ _ _ _

theorem lawful_opsU64 : LawfulGroupOps (0 : UInt64) (· + ·) (· - ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; apply UInt64.toBitVec_inj.mp; simp
  · intro x; apply UInt64.toBitVec_inj.mp; simp
  · intro x; apply UInt64.toBitVec_inj.mp; simp
  · intro a b c d; apply UInt64.toBitVec_inj.mp; exact bv_pp_add_pp _ _ _ _
  · intro a b c d; apply UInt64.toBitVec_inj.mp; exact bv_pp_sub_pp _ _ _ _
  · intro a b c d; apply UInt64.toBitVec_inj.mp; exact bv_pm_add_pm _ _ _ _
  · intro a b c d; apply UInt64.toBitVec_inj.mp; exact bv_pm_sub_pm _ _ _ _
  · intro a b c d; apply UInt64.toBitVec_inj.mp; exact bv_pp_add_pm _ _ _ _
  · intro a b c d; apply UInt64.toBitVec_inj.mp; exact bv_pm_add_pp _ _ _ _
  · intro a b c d; apply UInt64.toBitVec_inj.mp; exact bv_pp_sub_pm _ _ _ _
  · intro a b c d; apply UInt64.toBitVec_inj.mp; exact bv_pm_sub_pp _ _ _ _

theorem lawful_opsI32 : LawfulGroupOps (0 : Int32) (· + ·) (· - ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; apply Int32.toBitVec_inj.mp; simp
  · intro x; apply Int32.toBitVec_inj.mp; simp
  · intro x; apply Int32.toBitVec_inj.mp; simp
  · intro a b c d; apply Int32.toBitVec_inj.mp; exact bv_pp_add_pp _ _ _ _
  · intro a b c d; apply Int32.toBitVec_inj.mp; exact bv_pp_sub_pp _ _ _ _
  · intro a b c d; apply Int32.toBitVec_inj.mp; exact bv_pm_add_pm _ _ _ _
  · intro a b c d; apply Int32.toBitVec_inj.mp; exact bv_pm_sub_pm _ _ _ _
  · intro a b c d; apply Int32.toBitVec_inj.mp; exact bv_pp_add_pm _ _ _ _
  · intro a b c d; apply Int32.toBitVec_inj.mp; exact bv_pm_add_pp _ _ _ _
  · intro a b c d; apply Int32.toBitVec_inj.mp; exact bv_pp_sub_pm _ _ _ _
  · intro a b c d; apply Int32.toBitVec_inj.mp; exact bv_pm_sub_pp _ _ _ _

theorem lawful_opsI64 : LawfulGroupOps (0 : Int64) (· + ·) (· - ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; apply Int64.toBitVec_inj.mp; simp
  · intro x; apply Int64.toBitVec_inj.mp; simp
  · intro x; apply Int64.toBitVec_inj.mp; simp
  · intro a b c d; apply Int64.toBitVec_inj.mp; exact bv_pp_add_pp _ _ _ _
  · intro a b c d; apply Int64.toBitVec_inj.mp; exact bv_pp_sub_pp _ _ _ _
  · intro a b c d; apply Int64.toBitVec_inj.mp; exact bv_pm_add_pm _ _ _ _
  · intro a b c d; apply Int64.toBitVec_inj.mp; exact bv_pm_sub_pm _ _ _ _
  · intro a b c d; apply Int64.toBitVec_inj.mp; exact bv_pp_add_pm _ _ _ _
  · intro a b c d; apply Int64.toBitVec_inj.mp; exact bv_pm_add_pp _ _ _ _
  · intro a b c d; apply Int64.toBitVec_inj.mp; exact bv_pp_sub_pm _ _ _ _
  · intro a b c d; apply Int64.toBitVec_inj.mp; exact bv_pm_sub_pp _ _ _ _

theorem lawful_opsInt : LawfulGroupOps (0 : Int) (· + ·) (· - ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · intro x; simp
  · intro x; simp
  · intro a b c d; dsimp only; omega
  · intro a b c d; dsimp only; omega
  · intro a b c d; dsimp only; omega
  · intro a b c d; dsimp only; omega
  · intro a b c d; dsimp only; omega
  · intro a b c d; dsimp only; omega
  · intro a b c d; dsimp only; omega
  · intro a b c d; dsimp only; omega

/-! ## 64-bit XOR-fold parity (`par64`) and homomorphism laws -/

def par64 (x : UInt64) : Bool :=
  let x := x ^^^ (x >>> 32)
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  (x &&& 1) == 1

def par32 (x : UInt32) : Bool :=
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  (x &&& 1) == 1

theorem nat_testBit_one (k : Nat) : (1 : Nat).testBit k = decide (k = 0) := by
  have h1 : (1 : Nat) = 2 ^ 0 := rfl
  rw [h1, Nat.testBit_two_pow]
  cases k <;> rfl

theorem u64_bit0 (z : UInt64) : ((z &&& 1) == 1) = z.toNat.testBit 0 := by
  have hand : (z &&& 1).toNat = if z.toNat.testBit 0 then 1 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [UInt64.toNat_and, Nat.testBit_and]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1, nat_testBit_one]
    cases hz : z.toNat.testBit 0 <;> cases hk : decide (k = 0) <;> simp_all [nat_testBit_one]
  cases hz : z.toNat.testBit 0
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hand
    have h0 : z &&& 1 = 0 := UInt64.toNat_inj.mp hand
    rw [h0]; rfl
  · simp only [hz, ↓reduceIte] at hand
    have h1 : z &&& 1 = 1 := UInt64.toNat_inj.mp hand
    rw [h1]; rfl

theorem u32_bit0 (z : UInt32) : ((z &&& 1) == 1) = z.toNat.testBit 0 := by
  have hand : (z &&& 1).toNat = if z.toNat.testBit 0 then 1 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [UInt32.toNat_and, Nat.testBit_and]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, nat_testBit_one]
    cases hz : z.toNat.testBit 0 <;> cases hk : decide (k = 0) <;> simp_all [nat_testBit_one]
  cases hz : z.toNat.testBit 0
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hand
    have h0 : z &&& 1 = 0 := UInt32.toNat_inj.mp hand
    rw [h0]; rfl
  · simp only [hz, ↓reduceIte] at hand
    have h1 : z &&& 1 = 1 := UInt32.toNat_inj.mp hand
    rw [h1]; rfl

theorem par64_eq_testBit (x : UInt64) :
    par64 x = ((((x.toNat.testBit 0 ^^ x.toNat.testBit 32) ^^
                 (x.toNat.testBit 16 ^^ x.toNat.testBit 48)) ^^
                ((x.toNat.testBit 8 ^^ x.toNat.testBit 40) ^^
                 (x.toNat.testBit 24 ^^ x.toNat.testBit 56))) ^^
               (((x.toNat.testBit 4 ^^ x.toNat.testBit 36) ^^
                 (x.toNat.testBit 20 ^^ x.toNat.testBit 52)) ^^
                ((x.toNat.testBit 12 ^^ x.toNat.testBit 44) ^^
                 (x.toNat.testBit 28 ^^ x.toNat.testBit 60))) ^^
              ((((x.toNat.testBit 2 ^^ x.toNat.testBit 34) ^^
                 (x.toNat.testBit 18 ^^ x.toNat.testBit 50)) ^^
                ((x.toNat.testBit 10 ^^ x.toNat.testBit 42) ^^
                 (x.toNat.testBit 26 ^^ x.toNat.testBit 58))) ^^
               (((x.toNat.testBit 6 ^^ x.toNat.testBit 38) ^^
                 (x.toNat.testBit 22 ^^ x.toNat.testBit 54)) ^^
                ((x.toNat.testBit 14 ^^ x.toNat.testBit 46) ^^
                 (x.toNat.testBit 30 ^^ x.toNat.testBit 62)))) ^^
             (((((x.toNat.testBit 1 ^^ x.toNat.testBit 33) ^^
                 (x.toNat.testBit 17 ^^ x.toNat.testBit 49)) ^^
                ((x.toNat.testBit 9 ^^ x.toNat.testBit 41) ^^
                 (x.toNat.testBit 25 ^^ x.toNat.testBit 57))) ^^
               (((x.toNat.testBit 5 ^^ x.toNat.testBit 37) ^^
                 (x.toNat.testBit 21 ^^ x.toNat.testBit 53)) ^^
                ((x.toNat.testBit 13 ^^ x.toNat.testBit 45) ^^
                 (x.toNat.testBit 29 ^^ x.toNat.testBit 61)))) ^^
              ((((x.toNat.testBit 3 ^^ x.toNat.testBit 35) ^^
                 (x.toNat.testBit 19 ^^ x.toNat.testBit 51)) ^^
                ((x.toNat.testBit 11 ^^ x.toNat.testBit 43) ^^
                 (x.toNat.testBit 27 ^^ x.toNat.testBit 59))) ^^
               (((x.toNat.testBit 7 ^^ x.toNat.testBit 39) ^^
                 (x.toNat.testBit 23 ^^ x.toNat.testBit 55)) ^^
                ((x.toNat.testBit 15 ^^ x.toNat.testBit 47) ^^
                 (x.toNat.testBit 31 ^^ x.toNat.testBit 63)))))) := by
  unfold par64
  dsimp only
  rw [u64_bit0]
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have h8  : (8  : UInt64).toNat % 64 = 8  := rfl
  have h4  : (4  : UInt64).toNat % 64 = 4  := rfl
  have h2  : (2  : UInt64).toNat % 64 = 2  := rfl
  have h1  : (1  : UInt64).toNat % 64 = 1  := rfl
  simp only [UInt64.toNat_xor, UInt64.toNat_shiftRight, Nat.testBit_xor, Nat.testBit_shiftRight,
    h32, h16, h8, h4, h2, h1, Nat.add_zero]

theorem par64_zero : par64 0 = false := rfl

theorem bool_xor_swap (p q r s : Bool) : ((p ^^ r) ^^ (q ^^ s)) = ((p ^^ q) ^^ (r ^^ s)) := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

theorem bool_bne_eq_xor (a b : Bool) : bne a b = (a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem u64_ushr_xor (a b s : UInt64) : (a ^^^ b) >>> s = (a >>> s) ^^^ (b >>> s) := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  simp [UInt64.toNat_xor, UInt64.toNat_shiftRight, Nat.testBit_xor, Nat.testBit_shiftRight]

theorem u64_xor_swap (p q r s : UInt64) : (p ^^^ r) ^^^ (q ^^^ s) = (p ^^^ q) ^^^ (r ^^^ s) := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [UInt64.toNat_xor, Nat.testBit_xor]
  exact bool_xor_swap _ _ _ _

theorem par64_xor (a b : UInt64) : par64 (a ^^^ b) = bne (par64 a) (par64 b) := by
  have step (x y s : UInt64) : (x ^^^ y) ^^^ ((x ^^^ y) >>> s) = (x ^^^ (x >>> s)) ^^^ (y ^^^ (y >>> s)) := by
    rw [u64_ushr_xor, u64_xor_swap]
  unfold par64
  change (let x1 := (a ^^^ b) ^^^ ((a ^^^ b) >>> 32)
          let x2 := x1 ^^^ (x1 >>> 16)
          let x3 := x2 ^^^ (x2 >>> 8)
          let x4 := x3 ^^^ (x3 >>> 4)
          let x5 := x4 ^^^ (x4 >>> 2)
          let x6 := x5 ^^^ (x5 >>> 1)
          (x6 &&& 1) == 1) = bne (par64 a) (par64 b)
  rw [step a b 32]
  let a1 := a ^^^ (a >>> 32); let b1 := b ^^^ (b >>> 32)
  change (let x2 := (a1 ^^^ b1) ^^^ ((a1 ^^^ b1) >>> 16)
          let x3 := x2 ^^^ (x2 >>> 8)
          let x4 := x3 ^^^ (x3 >>> 4)
          let x5 := x4 ^^^ (x4 >>> 2)
          let x6 := x5 ^^^ (x5 >>> 1)
          (x6 &&& 1) == 1) = bne (par64 a) (par64 b)
  rw [step a1 b1 16]
  let a2 := a1 ^^^ (a1 >>> 16); let b2 := b1 ^^^ (b1 >>> 16)
  change (let x3 := (a2 ^^^ b2) ^^^ ((a2 ^^^ b2) >>> 8)
          let x4 := x3 ^^^ (x3 >>> 4)
          let x5 := x4 ^^^ (x4 >>> 2)
          let x6 := x5 ^^^ (x5 >>> 1)
          (x6 &&& 1) == 1) = bne (par64 a) (par64 b)
  rw [step a2 b2 8]
  let a3 := a2 ^^^ (a2 >>> 8); let b3 := b2 ^^^ (b2 >>> 8)
  change (let x4 := (a3 ^^^ b3) ^^^ ((a3 ^^^ b3) >>> 4)
          let x5 := x4 ^^^ (x4 >>> 2)
          let x6 := x5 ^^^ (x5 >>> 1)
          (x6 &&& 1) == 1) = bne (par64 a) (par64 b)
  rw [step a3 b3 4]
  let a4 := a3 ^^^ (a3 >>> 4); let b4 := b3 ^^^ (b3 >>> 4)
  change (let x5 := (a4 ^^^ b4) ^^^ ((a4 ^^^ b4) >>> 2)
          let x6 := x5 ^^^ (x5 >>> 1)
          (x6 &&& 1) == 1) = bne (par64 a) (par64 b)
  rw [step a4 b4 2]
  let a5 := a4 ^^^ (a4 >>> 2); let b5 := b4 ^^^ (b4 >>> 2)
  change (let x6 := (a5 ^^^ b5) ^^^ ((a5 ^^^ b5) >>> 1)
          (x6 &&& 1) == 1) = bne (par64 a) (par64 b)
  rw [step a5 b5 1]
  unfold par64
  dsimp only
  rw [u64_bit0, u64_bit0, u64_bit0, UInt64.toNat_xor, Nat.testBit_xor, bool_bne_eq_xor]

theorem par32_eq_par64 (x : UInt32) : par32 x = par64 x.toUInt64 := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hge : ∀ k, 32 ≤ k → x.toNat.testBit k = false := by
    intro k hk
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk)
  rw [par64_eq_testBit, UInt32.toNat_toUInt64]
  simp only [
    hge 32 (by omega), hge 33 (by omega), hge 34 (by omega), hge 35 (by omega),
    hge 36 (by omega), hge 37 (by omega), hge 38 (by omega), hge 39 (by omega),
    hge 40 (by omega), hge 41 (by omega), hge 42 (by omega), hge 43 (by omega),
    hge 44 (by omega), hge 45 (by omega), hge 46 (by omega), hge 47 (by omega),
    hge 48 (by omega), hge 49 (by omega), hge 50 (by omega), hge 51 (by omega),
    hge 52 (by omega), hge 53 (by omega), hge 54 (by omega), hge 55 (by omega),
    hge 56 (by omega), hge 57 (by omega), hge 58 (by omega), hge 59 (by omega),
    hge 60 (by omega), hge 61 (by omega), hge 62 (by omega), hge 63 (by omega),
    Bool.xor_false]
  unfold par32
  dsimp only
  rw [u32_bit0]
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have h8  : (8  : UInt32).toNat % 32 = 8  := rfl
  have h4  : (4  : UInt32).toNat % 32 = 4  := rfl
  have h2  : (2  : UInt32).toNat % 32 = 2  := rfl
  have h1  : (1  : UInt32).toNat % 32 = 1  := rfl
  simp only [UInt32.toNat_xor, UInt32.toNat_shiftRight, Nat.testBit_xor, Nat.testBit_shiftRight,
    h16, h8, h4, h2, h1, Nat.add_zero]

theorem u64_toNat_of_lt {m : Nat} (hm : m < 2 ^ 64) : m.toUInt64.toNat = m := by
  show (UInt64.ofNat m).toNat = m
  simp [Nat.mod_eq_of_lt hm]

theorem par64_pow2 (s : Nat) (hs : s < 64) : par64 ((2 ^ s).toUInt64) = true := by
  have hlt : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hs
  rw [par64_eq_testBit, u64_toNat_of_lt hlt]
  simp only [Nat.testBit_two_pow]
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
    s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨
    s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨
    s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨
    s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨
    s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨
    s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨
    s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Dyadic bit decomposition via division and modulo -/

theorem testBit_eq_div_mod (m b : Nat) : m.testBit b = decide ((m / 2 ^ b) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (m / 2 ^ b) % 2 with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by
      have hlt : (m / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
      omega
    subst hr; simp

theorem testBit_lt_pow2 {v b : Nat} (hv : v < 2 ^ b) : v.testBit b = false :=
  Nat.testBit_lt_two_pow hv

theorem add_mul_pow2_testBit_low {q r s b : Nat} (_hr : r < 2 ^ s) (hb : b < s) :
    (q * 2 ^ s + r).testBit b = r.testBit b := by
  rw [testBit_eq_div_mod, testBit_eq_div_mod]
  have hsp : 2 ^ s = 2 ^ b * (2 * 2 ^ (s - b - 1)) := by
    have h1 : s = b + (1 + (s - b - 1)) := by omega
    conv => lhs; rw [h1]
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hmul : q * 2 ^ s + r = r + 2 ^ b * (q * (2 * 2 ^ (s - b - 1))) := by
    rw [hsp, ← Nat.mul_assoc q (2 ^ b), Nat.mul_comm q (2 ^ b), Nat.mul_assoc (2 ^ b) q, Nat.add_comm]
  rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
  have heven : (r / 2 ^ b + q * (2 * 2 ^ (s - b - 1))) % 2 = (r / 2 ^ b) % 2 := by
    have h2 : q * (2 * 2 ^ (s - b - 1)) = 2 * (q * 2 ^ (s - b - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    rw [h2, Nat.add_mul_mod_self_left]
  rw [heven]

theorem add_pow2_u64_eq_xor {s v : Nat} (hs : s < 63) (hv : v < 2 ^ s) :
    (2 ^ s + v).toUInt64 = (2 ^ s).toUInt64 ^^^ v.toUInt64 := by
  have hlt64 : 2 ^ s + v < 2 ^ 64 := by
    have h1 : 2 ^ (s + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
    omega
  have hp64 : 2 ^ s < 2 ^ 64 := by omega
  have hv64 : v < 2 ^ 64 := by omega
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro b
  rw [UInt64.toNat_xor, Nat.testBit_xor, u64_toNat_of_lt hlt64, u64_toNat_of_lt hp64, u64_toNat_of_lt hv64,
    Nat.testBit_two_pow]
  by_cases hbs : b < s
  · have heq : (2 ^ s + v).testBit b = v.testBit b := by
      have h1 : 2 ^ s + v = 1 * 2 ^ s + v := by omega
      rw [h1, add_mul_pow2_testBit_low hv hbs]
    have hne : s ≠ b := by omega
    simp [heq, hne]
  · by_cases heq : s = b
    · subst heq
      rw [testBit_lt_pow2 hv, testBit_eq_div_mod]
      have hdiv : (2 ^ s + v) / 2 ^ s = 1 := by
        have h1 : 2 ^ s + v = v + 2 ^ s * 1 := by omega
        rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hv]
      simp [hdiv]
    · have hgt : s < b := by omega
      have hltb : 2 ^ s + v < 2 ^ b := by
        have h1 : 2 ^ (s + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hgt
        have h2 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
        omega
      rw [testBit_lt_pow2 hltb, testBit_lt_pow2 (by omega : v < 2 ^ b)]
      simp [heq]

theorem u64_and_distrib_xor (a b c : UInt64) : a &&& (b ^^^ c) = (a &&& b) ^^^ (a &&& c) := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro b0
  simp only [UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_and, Nat.testBit_xor]
  cases a.toNat.testBit b0 <;> cases b.toNat.testBit b0 <;> cases c.toNat.testBit b0 <;> rfl

theorem pair_bit_props {blk s off v : Nat} (hs : s < 62) (hoff : off < 2 ^ s) (hv : v < 2 ^ s)
    (hi1 : blk * (2 ^ s + 2 ^ s) + 2 ^ s + off < 2 ^ 64) :
    let step := 2 ^ s + 2 ^ s
    let i0 := blk * step + off
    let i1 := blk * step + 2 ^ s + off
    i0.toUInt64 &&& (2 ^ s).toUInt64 = 0 ∧
    i1.toUInt64 &&& (2 ^ s).toUInt64 = (2 ^ s).toUInt64 ∧
    i1.toUInt64 &&& v.toUInt64 = i0.toUInt64 &&& v.toUInt64 := by
  dsimp only
  have hi0 : blk * (2 ^ s + 2 ^ s) + off < 2 ^ 64 := by omega
  have hp : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hv64 : v < 2 ^ 64 := by omega
  have h2x : blk * (2 ^ s + 2 ^ s) = 2 ^ s * (2 * blk) := by
    rw [Nat.mul_add, Nat.mul_comm blk (2 ^ s), Nat.two_mul, Nat.mul_add]
  have hmul0 : blk * (2 ^ s + 2 ^ s) + off = off + 2 ^ s * (2 * blk) := by
    rw [h2x, Nat.add_comm]
  have hmul1 : blk * (2 ^ s + 2 ^ s) + 2 ^ s + off = off + 2 ^ s * (2 * blk + 1) := by
    rw [h2x, Nat.mul_add, Nat.mul_one, Nat.add_comm _ off, ← Nat.add_assoc]
  have hbit_i0_s : (blk * (2 ^ s + 2 ^ s) + off).testBit s = false := by
    rw [testBit_eq_div_mod, hmul0, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hoff]
    simp [Nat.zero_add, Nat.mul_mod_right]
  have hbit_i1_s : (blk * (2 ^ s + 2 ^ s) + 2 ^ s + off).testBit s = true := by
    rw [testBit_eq_div_mod, hmul1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hoff]
    have hmod : (0 + (2 * blk + 1)) % 2 = 1 := by omega
    rw [hmod]; rfl
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro b
    rw [UInt64.toNat_and, Nat.testBit_and, u64_toNat_of_lt hi0, u64_toNat_of_lt hp, Nat.testBit_two_pow]
    have hz : (0 : UInt64).toNat.testBit b = false := Nat.zero_testBit b
    rw [hz]
    by_cases hbs : s = b
    · subst hbs; simp [hbit_i0_s]
    · simp [hbs]
  · apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro b
    rw [UInt64.toNat_and, Nat.testBit_and, u64_toNat_of_lt hi1, u64_toNat_of_lt hp, Nat.testBit_two_pow]
    by_cases hbs : s = b
    · subst hbs; simp [hbit_i1_s]
    · simp [hbs]
  · apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro b
    rw [UInt64.toNat_and, UInt64.toNat_and, Nat.testBit_and, Nat.testBit_and,
      u64_toNat_of_lt hi1, u64_toNat_of_lt hi0, u64_toNat_of_lt hv64]
    by_cases hbs : b < s
    · have h0 : (blk * (2 ^ s + 2 ^ s) + off).testBit b = off.testBit b := by
        have h' : blk * (2 ^ s + 2 ^ s) + off = (2 * blk) * 2 ^ s + off := by
          rw [hmul0, Nat.mul_comm (2 ^ s), Nat.add_comm]
        rw [h', add_mul_pow2_testBit_low hoff hbs]
      have h1 : (blk * (2 ^ s + 2 ^ s) + 2 ^ s + off).testBit b = off.testBit b := by
        have h' : blk * (2 ^ s + 2 ^ s) + 2 ^ s + off = (2 * blk + 1) * 2 ^ s + off := by
          rw [hmul1, Nat.mul_comm (2 ^ s), Nat.add_comm]
        rw [h', add_mul_pow2_testBit_low hoff hbs]
      rw [h0, h1]
    · have hv0 : v.testBit b = false :=
        testBit_lt_pow2 (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hv0]

/-! ## Dyadic sub-block sum specification and `Nat.fold` splitting -/

def signedStep {α : Type u} (add sub : α → α → α) (neg : Bool) (acc x : α) : α :=
  if neg then sub acc x else add acc x

/-- Specification of element `i` after `s` butterfly stages (`len = 2^s`, `base = (i / 2^s) * 2^s`). -/
def dyadicSum {α : Type u} (zero : α) (add sub : α → α → α) (f : Nat → α) (i base len : Nat) : α :=
  len.fold (fun u _ acc => signedStep add sub (par64 (i.toUInt64 &&& u.toUInt64)) acc (f (base + u))) zero

theorem fold_split_add {α : Type u} (m : Nat) (g : Nat → α → α) (init : α) :
    (m + m).fold (fun u _ acc => g u acc) init =
      m.fold (fun v _ acc => g (m + v) acc) (m.fold (fun u _ acc => g u acc) init) := by
  have hgen : ∀ (r : Nat), (m + r).fold (fun u _ acc => g u acc) init =
      r.fold (fun v _ acc => g (m + v) acc) (m.fold (fun u _ acc => g u acc) init) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [← Nat.add_assoc, Nat.fold_succ, Nat.fold_succ, ih]
  exact hgen m

theorem fold_combine_add {α : Type u} (zero : α) (add sub : α → α → α) (hG : LawfulGroupOps zero add sub)
    (m : Nat) (p : Nat → Bool) (f1 f2 : Nat → α) :
    m.fold (fun v _ acc => signedStep add sub (p v) acc (f2 v))
      (m.fold (fun v _ acc => signedStep add sub (p v) acc (f1 v)) zero) =
    add (m.fold (fun v _ acc => signedStep add sub (p v) acc (f1 v)) zero)
        (m.fold (fun v _ acc => signedStep add sub (p v) acc (f2 v)) zero) := by
  obtain ⟨h_zero_add, h_add_zero, h_sub_zero, h_pp_add_pp, h_pp_sub_pp, _, _, _, _, _, _⟩ := hG
  have hshift : ∀ (k : Nat) (X : α),
      k.fold (fun v _ acc => signedStep add sub (p v) acc (f2 v)) X =
        add X (k.fold (fun v _ acc => signedStep add sub (p v) acc (f2 v)) zero) := by
    intro k X
    induction k with
    | zero => simp [h_add_zero]
    | succ k ih =>
      rw [Nat.fold_succ, Nat.fold_succ, ih]
      unfold signedStep
      cases p k with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := h_pp_add_pp X zero (k.fold (fun v _ acc => if p v = true then sub acc (f2 v) else add acc (f2 v)) zero) (f2 k)
        rw [h_add_zero, h_zero_add] at h1
        exact h1.symm
      | true =>
        simp only [↓reduceIte]
        have h1 := h_pp_sub_pp X (k.fold (fun v _ acc => if p v = true then sub acc (f2 v) else add acc (f2 v)) zero) zero (f2 k)
        rw [h_zero_add, h_sub_zero] at h1
        exact h1
  exact hshift m _

theorem fold_combine_sub {α : Type u} (zero : α) (add sub : α → α → α) (hG : LawfulGroupOps zero add sub)
    (m : Nat) (p : Nat → Bool) (f1 f2 : Nat → α) :
    m.fold (fun v _ acc => signedStep add sub (!p v) acc (f2 v))
      (m.fold (fun v _ acc => signedStep add sub (p v) acc (f1 v)) zero) =
    sub (m.fold (fun v _ acc => signedStep add sub (p v) acc (f1 v)) zero)
        (m.fold (fun v _ acc => signedStep add sub (p v) acc (f2 v)) zero) := by
  obtain ⟨h_zero_add, h_add_zero, h_sub_zero, _, _, _, _, _, h_pm_add_pp, _, h_pm_sub_pp⟩ := hG
  have hshift : ∀ (k : Nat) (X : α),
      k.fold (fun v _ acc => signedStep add sub (!p v) acc (f2 v)) X =
        sub X (k.fold (fun v _ acc => signedStep add sub (p v) acc (f2 v)) zero) := by
    intro k X
    induction k with
    | zero => simp [h_sub_zero]
    | succ k ih =>
      rw [Nat.fold_succ, Nat.fold_succ, ih]
      unfold signedStep
      cases p k with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        have h1 := h_pm_sub_pp X zero (k.fold (fun v _ acc => if p v = true then sub acc (f2 v) else add acc (f2 v)) zero) (f2 k)
        rw [h_sub_zero, h_zero_add] at h1
        exact h1.symm
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have h1 := h_pm_add_pp X (k.fold (fun v _ acc => if p v = true then sub acc (f2 v) else add acc (f2 v)) zero) zero (f2 k)
        rw [h_zero_add, h_add_zero] at h1
        exact h1
  exact hshift m _

theorem dyadicSum_pair {α : Type u} (zero : α) (add sub : α → α → α) (hG : LawfulGroupOps zero add sub)
    (f : Nat → α) {blk s off : Nat} (hs : s < 62) (hoff : off < 2 ^ s)
    (hi1 : blk * (2 ^ s + 2 ^ s) + 2 ^ s + off < 2 ^ 64) :
    let half := 2 ^ s
    let step := half + half
    let base := blk * step
    let i0 := base + off
    let i1 := base + half + off
    dyadicSum zero add sub f i0 base step = add (dyadicSum zero add sub f i0 base half) (dyadicSum zero add sub f i1 (base + half) half) ∧
    dyadicSum zero add sub f i1 base step = sub (dyadicSum zero add sub f i0 base half) (dyadicSum zero add sub f i1 (base + half) half) := by
  dsimp only
  unfold dyadicSum
  rw [fold_split_add (2 ^ s), fold_split_add (2 ^ s)]
  have h_i1_base : (2 ^ s).fold (fun u _ acc => signedStep add sub (par64 ((blk * (2 ^ s + 2 ^ s) + 2 ^ s + off).toUInt64 &&& u.toUInt64)) acc (f (blk * (2 ^ s + 2 ^ s) + u))) zero =
      (2 ^ s).fold (fun u _ acc => signedStep add sub (par64 ((blk * (2 ^ s + 2 ^ s) + off).toUInt64 &&& u.toUInt64)) acc (f (blk * (2 ^ s + 2 ^ s) + u))) zero := by
    congr 1; funext u hu acc
    rw [(pair_bit_props hs hoff hu hi1).2.2]
  have h_i1_hi : (2 ^ s).fold (fun u _ acc => signedStep add sub (par64 ((blk * (2 ^ s + 2 ^ s) + 2 ^ s + off).toUInt64 &&& u.toUInt64)) acc (f (blk * (2 ^ s + 2 ^ s) + 2 ^ s + u))) zero =
      (2 ^ s).fold (fun u _ acc => signedStep add sub (par64 ((blk * (2 ^ s + 2 ^ s) + off).toUInt64 &&& u.toUInt64)) acc (f (blk * (2 ^ s + 2 ^ s) + 2 ^ s + u))) zero := by
    congr 1; funext u hu acc
    rw [(pair_bit_props hs hoff hu hi1).2.2]
  rw [h_i1_base, h_i1_hi]
  let P (v : Nat) : Bool := par64 ((blk * (2 ^ s + 2 ^ s) + off).toUInt64 &&& v.toUInt64)
  let init0 := (2 ^ s).fold (fun u _ acc => signedStep add sub (P u) acc (f (blk * (2 ^ s + 2 ^ s) + u))) zero
  have hstep0 : (2 ^ s).fold (fun v _ acc =>
      signedStep add sub (par64 ((blk * (2 ^ s + 2 ^ s) + off).toUInt64 &&& (2 ^ s + v).toUInt64)) acc
        (f (blk * (2 ^ s + 2 ^ s) + (2 ^ s + v)))) init0 =
      (2 ^ s).fold (fun v _ acc => signedStep add sub (P v) acc (f (blk * (2 ^ s + 2 ^ s) + 2 ^ s + v))) init0 := by
    congr 1; funext v hv acc
    have ⟨p0, _, _⟩ := pair_bit_props hs hoff hv hi1
    rw [add_pow2_u64_eq_xor (by omega) hv, u64_and_distrib_xor, p0, UInt64.zero_xor, ← Nat.add_assoc]
  have hstep1 : (2 ^ s).fold (fun v _ acc =>
      signedStep add sub (par64 ((blk * (2 ^ s + 2 ^ s) + 2 ^ s + off).toUInt64 &&& (2 ^ s + v).toUInt64)) acc
        (f (blk * (2 ^ s + 2 ^ s) + (2 ^ s + v)))) init0 =
      (2 ^ s).fold (fun v _ acc => signedStep add sub (!P v) acc (f (blk * (2 ^ s + 2 ^ s) + 2 ^ s + v))) init0 := by
    congr 1; funext v hv acc
    have ⟨_, p1, pv⟩ := pair_bit_props hs hoff hv hi1
    rw [add_pow2_u64_eq_xor (by omega) hv, u64_and_distrib_xor, p1, pv, par64_xor, par64_pow2 s (by omega)]
    have hbne : ∀ b : Bool, bne true b = !b := by intro b; cases b <;> rfl
    rw [hbne, ← Nat.add_assoc]
  change _ ∧ _
  rw [hstep0, hstep1]
  exact ⟨fold_combine_add zero add sub hG (2 ^ s) P (fun v => f (blk * (2 ^ s + 2 ^ s) + v)) (fun v => f (blk * (2 ^ s + 2 ^ s) + 2 ^ s + v)),
         fold_combine_sub zero add sub hG (2 ^ s) P (fun v => f (blk * (2 ^ s + 2 ^ s) + v)) (fun v => f (blk * (2 ^ s + 2 ^ s) + 2 ^ s + v))⟩

/-! ## `Silent`-clean in-place `O(n log n)` butterfly runtime (`Nat.fold` + `Array.set`, zero `Nat.pow` / `Nat` shifts) -/

/-- Find `k ≤ 30` such that `2 ^ k = n` using only `Nat.add` (`pw + pw`). -/
def findLog2 (n : Nat) : Option Nat :=
  (Nat.fold 31 (fun k _ (st : Nat × Option Nat) =>
    (st.1 + st.1, if st.1 == n then some k else st.2)) (1, none)).2

theorem findLog2_spec {n k : Nat} (h : findLog2 n = some k) : k < 31 ∧ 2 ^ k = n := by
  unfold findLog2 at h
  have hinv : ∀ (m : Nat),
      let st := m.fold (fun j _ (s : Nat × Option Nat) => (s.1 + s.1, if s.1 == n then some j else s.2)) (1, none)
      st.1 = 2 ^ m ∧ (∀ j, st.2 = some j → j < m ∧ 2 ^ j = n) := by
    intro m
    induction m with
    | zero =>
      refine ⟨rfl, ?_⟩
      intro j hj; cases hj
    | succ m ih =>
      have ⟨ih1, ih2⟩ := ih
      dsimp only
      rw [Nat.fold_succ]
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [ih1, Nat.pow_succ]; omega
      · intro j hj
        by_cases heq : (m.fold (fun j _ (s : Nat × Option Nat) => (s.1 + s.1, if s.1 == n then some j else s.2)) (1, none)).1 == n
        · simp only [heq, ↓reduceIte] at hj
          injection hj with hjm
          subst hjm
          have hn : (m.fold _ (1, none)).1 = n := beq_iff_eq.mp heq
          exact ⟨Nat.lt_succ_self m, ih1.symm.trans hn⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hj
          have ⟨h1, h2⟩ := ih2 j hj
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
  exact (hinv 31).2 k h

/-- One butterfly pair update at `(i0, i1)` when `i0 < i1 < arr.size`. -/
def butterflyPair {α : Type u} (add sub : α → α → α) (i0 i1 : Nat) (arr : Array α) : Array α :=
  if h : i0 < i1 ∧ i1 < arr.size then
    let u := arr[i0]'(Nat.lt_trans h.1 h.2)
    let v := arr[i1]'h.2
    let a1 := arr.set i0 (add u v) (Nat.lt_trans h.1 h.2)
    a1.set i1 (sub u v) (by rw [Array.size_set]; exact h.2)
  else arr

theorem butterflyPair_size {α : Type u} (add sub : α → α → α) (i0 i1 : Nat) (arr : Array α) :
    (butterflyPair add sub i0 i1 arr).size = arr.size := by
  unfold butterflyPair
  split
  · simp [Array.size_set]
  · rfl

theorem butterflyPair_getElem? {α : Type u} (add sub : α → α → α) (i0 i1 : Nat) (arr : Array α)
    (h01 : i0 < i1) (h1 : i1 < arr.size) (idx : Nat) (hidx : idx < arr.size) :
    (butterflyPair add sub i0 i1 arr)[idx]? =
      some (if idx = i0 then add (arr[i0]'(Nat.lt_trans h01 h1)) (arr[i1]'h1)
            else if idx = i1 then sub (arr[i0]'(Nat.lt_trans h01 h1)) (arr[i1]'h1)
            else arr[idx]'hidx) := by
  have hc : i0 < i1 ∧ i1 < arr.size := ⟨h01, h1⟩
  have hdef : butterflyPair add sub i0 i1 arr =
      (arr.set i0 (add (arr[i0]'(Nat.lt_trans h01 h1)) (arr[i1]'h1)) (Nat.lt_trans h01 h1)).set
        i1 (sub (arr[i0]'(Nat.lt_trans h01 h1)) (arr[i1]'h1)) (by rw [Array.size_set]; exact h1) := by
    unfold butterflyPair; simp [hc]
  have hltOut : idx < (butterflyPair add sub i0 i1 arr).size := by rw [butterflyPair_size]; exact hidx
  rw [Array.getElem?_eq_getElem hltOut]
  congr 1
  simp only [hdef]
  rw [Array.getElem_set]
  by_cases he1 : idx = i1
  · rw [ite_eq_left he1.symm, ite_eq_right (by omega : ¬ idx = i0), ite_eq_left he1]
  · rw [ite_eq_right (fun h => he1 h.symm), Array.getElem_set]
    by_cases he0 : idx = i0
    · rw [ite_eq_left he0.symm, ite_eq_left he0]
    · rw [ite_eq_right (fun h => he0 h.symm), ite_eq_right he0, ite_eq_right he1]

/-- One full `O(n)` butterfly stage of half-stride `half` (`step = half + half`). -/
def butterflyStage {α : Type u} (add sub : α → α → α) (half : Nat) (arr : Array α) : Array α :=
  let step := half + half
  let n := arr.size
  (n / step).fold (fun blk _ cur =>
    let base := blk * step
    half.fold (fun off _ inner =>
      butterflyPair add sub (base + off) (base + half + off) inner) cur) arr

theorem butterflyStage_block_inv {α : Type u} (add sub : α → α → α) (base half : Nat) (cur : Array α)
    (hhalf : 0 < half) (hbase : base + (half + half) ≤ cur.size) :
    let out := half.fold (fun off _ inner => butterflyPair add sub (base + off) (base + half + off) inner) cur
    out.size = cur.size ∧
    ∀ (idx : Nat) (hidx : idx < cur.size),
      out[idx]? =
        some (if hlo : base ≤ idx ∧ idx < base + half then
                add (cur[idx]'hidx) (cur[idx + half]'(by omega))
              else if hhi : base + half ≤ idx ∧ idx < base + (half + half) then
                sub (cur[idx - half]'(by omega)) (cur[idx]'hidx)
              else cur[idx]'hidx) := by
  have hgen : ∀ (m : Nat) (hm : m ≤ half),
      let om := m.fold (fun off _ inner => butterflyPair add sub (base + off) (base + half + off) inner) cur
      om.size = cur.size ∧
      ∀ (idx : Nat) (hidx : idx < cur.size),
        om[idx]? =
          some (if hlo : base ≤ idx ∧ idx < base + m then
                  add (cur[idx]'hidx) (cur[idx + half]'(by omega))
                else if hhi : base + half ≤ idx ∧ idx < base + half + m then
                  sub (cur[idx - half]'(by omega)) (cur[idx]'hidx)
                else cur[idx]'hidx) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨rfl, ?_⟩
      intro idx hidx
      have h1 : ¬ (base ≤ idx ∧ idx < base) := by omega
      have h2 : ¬ (base + half ≤ idx ∧ idx < base + half) := by omega
      simp [h1, h2, hidx]
    | succ m ih =>
      have ⟨hszM, hgetM⟩ := ih (Nat.le_of_succ_le hm)
      let prev := m.fold (fun off _ inner => butterflyPair add sub (base + off) (base + half + off) inner) cur
      have hszNext : (butterflyPair add sub (base + m) (base + half + m) prev).size = cur.size := by
        rw [butterflyPair_size]; exact hszM
      refine ⟨hszNext, ?_⟩
      intro idx hidx
      rw [Nat.fold_succ]
      have h01 : base + m < base + half + m := by omega
      have h1lt : base + half + m < prev.size := by rw [hszM]; omega
      rw [butterflyPair_getElem? add sub (base + m) (base + half + m) prev h01 h1lt idx (by rw [hszM]; exact hidx)]
      congr 1
      have hpm0 : prev[base + m]'(by rw [hszM]; omega) = cur[base + m]'(by omega) := by
        have hq := hgetM (base + m) (by omega)
        rw [Array.getElem?_eq_getElem (by rw [hszM]; omega)] at hq
        have hn0a : ¬ (base ≤ base + m ∧ base + m < base + m) := by omega
        have hn0b : ¬ (base + half ≤ base + m ∧ base + m < base + half + m) := by omega
        simp only [hn0a, hn0b, ↓reduceDIte] at hq
        exact Option.some.inj hq
      have hpm1 : prev[base + half + m]'h1lt = cur[base + half + m]'(by omega) := by
        have hq := hgetM (base + half + m) (by omega)
        rw [Array.getElem?_eq_getElem h1lt] at hq
        have hn1a : ¬ (base ≤ base + half + m ∧ base + half + m < base + m) := by omega
        have hn1b : ¬ (base + half ≤ base + half + m ∧ base + half + m < base + half + m) := by omega
        simp only [hn1a, hn1b, ↓reduceDIte] at hq
        exact Option.some.inj hq
      have hpmIdx : prev[idx]'(by rw [hszM]; exact hidx) =
          if hlo : base ≤ idx ∧ idx < base + m then
            add (cur[idx]'hidx) (cur[idx + half]'(by omega))
          else if hhi : base + half ≤ idx ∧ idx < base + half + m then
            sub (cur[idx - half]'(by omega)) (cur[idx]'hidx)
          else cur[idx]'hidx := by
        have hq := hgetM idx hidx
        rw [Array.getElem?_eq_getElem (by rw [hszM]; exact hidx)] at hq
        exact Option.some.inj hq
      by_cases he0 : idx = base + m
      · subst he0
        have hc1 : base ≤ base + m ∧ base + m < base + (m + 1) := by omega
        have ha1 : base + m + half = base + half + m := by omega
        rw [ite_eq_left rfl, dite_eq_left hc1, hpm0, hpm1]
        simp only [ha1]
      · by_cases he1 : idx = base + half + m
        · subst he1
          have hc0 : ¬ (base ≤ base + half + m ∧ base + half + m < base + (m + 1)) := by omega
          have hc2 : base + half ≤ base + half + m ∧ base + half + m < base + half + (m + 1) := by omega
          have hs1 : base + half + m - half = base + m := by omega
          rw [ite_eq_right he0, ite_eq_left rfl, dite_eq_right hc0, dite_eq_left hc2, hpm0, hpm1]
          simp only [hs1]
        · rw [ite_eq_right he0, ite_eq_right he1, hpmIdx]
          have hiff1 : (base ≤ idx ∧ idx < base + m) ↔ (base ≤ idx ∧ idx < base + (m + 1)) := by omega
          have hiff2 : (base + half ≤ idx ∧ idx < base + half + m) ↔ (base + half ≤ idx ∧ idx < base + half + (m + 1)) := by omega
          by_cases h1 : base ≤ idx ∧ idx < base + m
          · rw [dite_eq_left h1, dite_eq_left (hiff1.mp h1)]
          · rw [dite_eq_right h1, dite_eq_right (fun hc => h1 (hiff1.mpr hc))]
            by_cases h2 : base + half ≤ idx ∧ idx < base + half + m
            · rw [dite_eq_left h2, dite_eq_left (hiff2.mp h2)]
            · rw [dite_eq_right h2, dite_eq_right (fun hc => h2 (hiff2.mpr hc))]
  have ⟨hszF, hgetF⟩ := hgen half (Nat.le_refl half)
  refine ⟨hszF, ?_⟩
  intro idx hidx
  rw [hgetF idx hidx]
  congr 1
  by_cases h1 : base ≤ idx ∧ idx < base + half
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : base + half ≤ idx ∧ idx < base + half + half
    · have h2' : base + half ≤ idx ∧ idx < base + (half + half) := by omega
      rw [dite_eq_left h2, dite_eq_left h2']
    · have h2' : ¬ (base + half ≤ idx ∧ idx < base + (half + half)) := by omega
      rw [dite_eq_right h2, dite_eq_right h2']

theorem butterflyStage_size {α : Type u} (add sub : α → α → α) (half : Nat) (arr : Array α) :
    (butterflyStage add sub half arr).size = arr.size := by
  unfold butterflyStage
  dsimp only
  let step := half + half
  have hgen : ∀ (b : Nat),
      (b.fold (fun blk _ cur =>
        half.fold (fun off _ inner => butterflyPair add sub (blk * step + off) (blk * step + half + off) inner) cur) arr).size = arr.size := by
    intro b; induction b with
    | zero => rfl
    | succ b ih =>
      rw [Nat.fold_succ]
      have hsub : ∀ (m : Nat) (c : Array α),
          (m.fold (fun off _ inner => butterflyPair add sub (b * step + off) (b * step + half + off) inner) c).size = c.size := by
        intro m c; induction m with
        | zero => rfl
        | succ m ihm => rw [Nat.fold_succ, butterflyPair_size, ihm]
      rw [hsub, ih]
  exact hgen (arr.size / step)

theorem butterflyStage_spec {α : Type u} (zero : α) (add sub : α → α → α) (hG : LawfulGroupOps zero add sub)
    (f : Nat → α) {k s : Nat} (hk : k < 31) (hs : s < k) (arr : Array α)
    (hsz : arr.size = 2 ^ k)
    (hinv : ∀ (idx : Nat) (hidx : idx < arr.size),
      arr[idx]'hidx = dyadicSum zero add sub f idx ((idx / 2 ^ s) * 2 ^ s) (2 ^ s)) :
    let next := butterflyStage add sub (2 ^ s) arr
    next.size = 2 ^ k ∧
    ∀ (idx : Nat) (hidx : idx < next.size),
      next[idx]'hidx = dyadicSum zero add sub f idx ((idx / 2 ^ (s + 1)) * 2 ^ (s + 1)) (2 ^ (s + 1)) := by
  dsimp only
  have hnextSz : (butterflyStage add sub (2 ^ s) arr).size = 2 ^ k := by rw [butterflyStage_size, hsz]
  refine ⟨hnextSz, ?_⟩
  have hhalf_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  let half := 2 ^ s
  let step := half + half
  have hstep_eq : step = 2 ^ (s + 1) := by dsimp [step, half]; rw [Nat.pow_succ]; omega
  have hdiv : 2 ^ k = (2 ^ k / step) * step := by
    rw [hstep_eq]
    have hsp : 2 ^ k = 2 ^ (s + 1) * 2 ^ (k - (s + 1)) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hs]
    rw [hsp, Nat.mul_comm (2 ^ (s + 1)), Nat.mul_div_left _ (Nat.two_pow_pos (s + 1))]
  let numB := arr.size / step
  have hnumB_mul : numB * step = arr.size := by dsimp [numB]; rw [hsz, ← hdiv]
  have hblocks : ∀ (b : Nat) (hb : b ≤ numB),
      let cb := b.fold (fun blk _ cur =>
        half.fold (fun off _ inner => butterflyPair add sub (blk * step + off) (blk * step + half + off) inner) cur) arr
      cb.size = arr.size ∧
      ∀ (idx : Nat) (hidx : idx < arr.size),
        cb[idx]? =
          some (if idx < b * step then
                  dyadicSum zero add sub f idx ((idx / step) * step) step
                else arr[idx]'hidx) := by
    intro b hb
    induction b with
    | zero =>
      refine ⟨rfl, ?_⟩
      intro idx hidx; simp [hidx]
    | succ b ih =>
      have ⟨hcb, hgetB⟩ := ih (Nat.le_of_succ_le hb)
      let prev := b.fold (fun blk _ cur =>
        half.fold (fun off _ inner => butterflyPair add sub (blk * step + off) (blk * step + half + off) inner) cur) arr
      have hbase_le : b * step + (half + half) ≤ prev.size := by
        rw [hcb, ← hnumB_mul]
        have : (b + 1) * step ≤ numB * step := Nat.mul_le_mul_right step hb
        have h1 : (b + 1) * step = b * step + step := Nat.succ_mul b step
        omega
      have ⟨hszBlk, hgetBlk⟩ := butterflyStage_block_inv add sub (b * step) half prev hhalf_pos hbase_le
      refine ⟨hszBlk.trans hcb, ?_⟩
      intro idx hidx
      rw [Nat.fold_succ, hgetBlk idx (by rw [hcb]; exact hidx)]
      congr 1
      have hprevAt : ∀ (q : Nat) (hq : q < arr.size),
          prev[q]'(by rw [hcb]; exact hq) =
            if q < b * step then dyadicSum zero add sub f q ((q / step) * step) step else arr[q]'hq := by
        intro q hq
        have hr := hgetB q hq
        rw [Array.getElem?_eq_getElem (by rw [hcb]; exact hq)] at hr
        exact Option.some.inj hr
      have hblk_end : b * step + (half + half) ≤ arr.size := by rw [← hcb]; exact hbase_le
      have hmul2 : b * step = half * (2 * b) := by
        dsimp [step]; rw [Nat.mul_add, Nat.mul_comm b half, Nat.two_mul, Nat.mul_add]
      have hmul2_1 : b * step + half = half * (2 * b + 1) := by
        rw [hmul2, Nat.mul_add, Nat.mul_one]
      have h2k64 : arr.size < 2 ^ 64 := by
        rw [hsz]; exact Nat.pow_lt_pow_right (by omega) (by omega)
      by_cases hltB : idx < b * step
      · have hn1 : ¬ (b * step ≤ idx ∧ idx < b * step + half) := by omega
        have hn2 : ¬ (b * step + half ≤ idx ∧ idx < b * step + (half + half)) := by omega
        have hltB1 : idx < (b + 1) * step := by rw [Nat.succ_mul]; omega
        rw [dite_eq_right hn1, dite_eq_right hn2, ite_eq_left hltB1, hprevAt idx hidx, ite_eq_left hltB]
      · by_cases hlo : b * step ≤ idx ∧ idx < b * step + half
        · rw [dite_eq_left hlo]
          have hstep : step = half + half := rfl
          have hltB1 : idx < (b + 1) * step := by rw [Nat.succ_mul]; omega
          have hidxH : idx + half < arr.size := by omega
          rw [ite_eq_left hltB1]
          have hp0 := hprevAt idx hidx
          rw [ite_eq_right hltB] at hp0
          have hp1 := hprevAt (idx + half) hidxH
          rw [ite_eq_right (by omega : ¬ idx + half < b * step)] at hp1
          rw [hp0, hp1, hinv idx hidx, hinv (idx + half) hidxH]
          let off := idx - b * step
          have hoff : off < half := by omega
          have hidx_eq : idx = b * step + off := by omega
          have hidx1_eq : idx + half = b * step + half + off := by omega
          have hdiv_step : (idx / step) * step = b * step := by
            have h1 : idx = off + step * b := by rw [Nat.mul_comm step b]; omega
            have h2 : off < step := by dsimp [step]; omega
            rw [h1, Nat.add_mul_div_left _ _ (by dsimp [step]; omega), Nat.div_eq_of_lt h2]; simp
          have hdiv_h0 : (idx / half) * half = b * step := by
            have h1 : idx = off + half * (2 * b) := by rw [hidx_eq, hmul2, Nat.add_comm]
            rw [h1, Nat.add_mul_div_left _ _ hhalf_pos, Nat.div_eq_of_lt hoff, Nat.zero_add, Nat.mul_comm (2 * b) half, ← hmul2]
          have hdiv_h1 : ((idx + half) / half) * half = b * step + half := by
            have h1 : idx + half = off + half * (2 * b + 1) := by rw [hidx1_eq, hmul2_1, Nat.add_comm]
            rw [h1, Nat.add_mul_div_left _ _ hhalf_pos, Nat.div_eq_of_lt hoff, Nat.zero_add, Nat.mul_comm (2 * b + 1) half, ← hmul2_1]
          rw [hdiv_step, hdiv_h0, hdiv_h1]
          have hi1_lt64 : b * (2 ^ s + 2 ^ s) + 2 ^ s + off < 2 ^ 64 := by
            show b * step + half + off < 2 ^ 64
            omega
          have hp := (dyadicSum_pair zero add sub hG f (blk := b) (s := s) (off := off) (by omega) hoff hi1_lt64).1
          change dyadicSum zero add sub f (b * step + off) (b * step) step =
            add (dyadicSum zero add sub f (b * step + off) (b * step) half)
                (dyadicSum zero add sub f (b * step + half + off) (b * step + half) half) at hp
          rw [← hidx_eq, ← hidx1_eq] at hp
          exact hp.symm
        · rw [dite_eq_right hlo]
          by_cases hhi : b * step + half ≤ idx ∧ idx < b * step + (half + half)
          · rw [dite_eq_left hhi]
            have hstep : step = half + half := rfl
            have hltB1 : idx < (b + 1) * step := by rw [Nat.succ_mul]; omega
            have hidxM : idx - half < arr.size := by omega
            rw [ite_eq_left hltB1]
            have hp0 := hprevAt (idx - half) hidxM
            rw [ite_eq_right (by omega : ¬ idx - half < b * step)] at hp0
            have hp1 := hprevAt idx hidx
            rw [ite_eq_right hltB] at hp1
            rw [hp0, hp1, hinv (idx - half) hidxM, hinv idx hidx]
            let off := idx - (b * step + half)
            have hoff : off < half := by omega
            have hidx0_eq : idx - half = b * step + off := by omega
            have hidx1_eq : idx = b * step + half + off := by omega
            have hdiv_step : (idx / step) * step = b * step := by
              have h1 : idx = (half + off) + step * b := by rw [Nat.mul_comm step b]; omega
              have h2 : half + off < step := by dsimp [step]; omega
              rw [h1, Nat.add_mul_div_left _ _ (by dsimp [step]; omega), Nat.div_eq_of_lt h2]; simp
            have hdiv_h0 : ((idx - half) / half) * half = b * step := by
              have h1 : idx - half = off + half * (2 * b) := by rw [hidx0_eq, hmul2, Nat.add_comm]
              rw [h1, Nat.add_mul_div_left _ _ hhalf_pos, Nat.div_eq_of_lt hoff, Nat.zero_add, Nat.mul_comm (2 * b) half, ← hmul2]
            have hdiv_h1 : (idx / half) * half = b * step + half := by
              have h1 : idx = off + half * (2 * b + 1) := by rw [hidx1_eq, hmul2_1, Nat.add_comm]
              rw [h1, Nat.add_mul_div_left _ _ hhalf_pos, Nat.div_eq_of_lt hoff, Nat.zero_add, Nat.mul_comm (2 * b + 1) half, ← hmul2_1]
            rw [hdiv_step, hdiv_h0, hdiv_h1]
            have hi1_lt64 : b * (2 ^ s + 2 ^ s) + 2 ^ s + off < 2 ^ 64 := by
              show b * step + half + off < 2 ^ 64
              omega
            have hp := (dyadicSum_pair zero add sub hG f (blk := b) (s := s) (off := off) (by omega) hoff hi1_lt64).2
            change dyadicSum zero add sub f (b * step + half + off) (b * step) step =
              sub (dyadicSum zero add sub f (b * step + off) (b * step) half)
                  (dyadicSum zero add sub f (b * step + half + off) (b * step + half) half) at hp
            rw [← hidx0_eq, ← hidx1_eq] at hp
            exact hp.symm
          · rw [dite_eq_right hhi]
            have hgeB1 : ¬ idx < (b + 1) * step := by
              rw [Nat.succ_mul]; dsimp [step] at *; omega
            rw [ite_eq_right hgeB1, hprevAt idx hidx, ite_eq_right hltB]
  have ⟨_, hgetBF⟩ := hblocks numB (Nat.le_refl numB)
  intro idx hidx
  have hidxA : idx < arr.size := by rw [hsz, ← hnextSz]; exact hidx
  have hres := hgetBF idx hidxA
  change (butterflyStage add sub (2 ^ s) arr)[idx]? = _ at hres
  rw [Array.getElem?_eq_getElem hidx, hnumB_mul] at hres
  simp only [hidxA, ↓reduceIte] at hres
  rw [← hstep_eq]
  exact Option.some.inj hres

/-- Naive `O(n^2)` dyadic parity transform over `(n, elem)`. -/
def slowTransform {α : Type u} (zero : α) (add sub : α → α → α) (n : Nat) (elem : (j : Nat) → j < n → α) : Array α :=
  n.fold (fun i _ out =>
    out.push (n.fold (fun j hj acc =>
      signedStep add sub (par64 (i.toUInt64 &&& j.toUInt64)) acc (elem j hj)) zero))
    (Array.emptyWithCapacity n)

/-- Fast `O(n log n)` in-place dyadic parity butterfly when `n = 2^k` (`1 ≤ n ≤ 2^30`), with exact `slowTransform` fallback. -/
def fastTransform {α : Type u} (zero : α) (add sub : α → α → α) (n : Nat) (elem : (j : Nat) → j < n → α) : Array α :=
  match findLog2 n with
  | some k =>
    let init := n.fold (fun j hj a => a.push (elem j hj)) (Array.emptyWithCapacity n)
    (k.fold (fun _ _ (st : Nat × Array α) =>
      (st.1 + st.1, butterflyStage add sub st.1 st.2)) (1, init)).2
  | none => slowTransform zero add sub n elem

theorem fold_push_eq_ofFn {α : Type u} (n : Nat) (g : (i : Nat) → i < n → α) (cap : Nat) :
    n.fold (fun i hi a => a.push (g i hi)) (Array.emptyWithCapacity cap) =
      Array.ofFn (fun idx : Fin n => g idx.1 idx.2) := by
  have hpre : ∀ (m : Nat) (hm : m ≤ n),
      m.fold (fun i hi a => a.push (g i (Nat.lt_of_lt_of_le hi hm))) (Array.emptyWithCapacity cap) =
        Array.ofFn (fun idx : Fin m => g idx.1 (Nat.lt_of_lt_of_le idx.2 hm)) := by
    intro m hm
    induction m with
    | zero =>
      apply Array.ext
      · simp
      · intro j h1 _; simp at h1
    | succ k ih =>
      rw [Nat.fold_succ, ih (Nat.le_of_succ_le hm)]
      apply Array.ext
      · simp
      · intro j h1 h2
        rw [Array.getElem_push, Array.getElem_ofFn]
        simp only [Array.size_ofFn]
        by_cases hlt : j < k
        · simp [hlt]
        · simp only [Array.size_push, Array.size_ofFn] at h1
          have heq : j = k := by omega
          rw [dite_eq_right hlt]
          simp [heq]
  exact hpre n (Nat.le_refl n)

/-- Core theorem: `slowTransform` equals `fastTransform` for every length `n` (`0`, powers of 2, and non-powers of 2)! -/
theorem slowTransform_eq_fastTransform {α : Type u} (zero : α) (add sub : α → α → α) (hG : LawfulGroupOps zero add sub)
    (n : Nat) (elem : (j : Nat) → j < n → α) :
    slowTransform zero add sub n elem = fastTransform zero add sub n elem := by
  unfold fastTransform
  cases hfl : findLog2 n with
  | none => rfl
  | some k =>
    dsimp only
    have ⟨hk31, h2k⟩ := findLog2_spec hfl
    let f : Nat → α := fun j => if hj : j < n then elem j hj else zero
    let init := n.fold (fun j hj a => a.push (elem j hj)) (Array.emptyWithCapacity n)
    have hinit_ofFn : init = Array.ofFn (fun idx : Fin n => elem idx.1 idx.2) :=
      fold_push_eq_ofFn n elem n
    have hinit_sz : init.size = 2 ^ k := by rw [hinit_ofFn, Array.size_ofFn, h2k]
    have hinit_get : ∀ (idx : Nat) (hidx : idx < init.size),
        init[idx]'hidx = dyadicSum zero add sub f idx ((idx / 2 ^ 0) * 2 ^ 0) (2 ^ 0) := by
      intro idx hidx
      have hidxN : idx < n := by rw [← h2k, ← hinit_sz]; exact hidx
      have h1 : init[idx]'hidx = elem idx hidxN := by simp [hinit_ofFn]
      rw [h1]
      unfold dyadicSum
      have hp1 : 2 ^ 0 = 1 := rfl
      rw [hp1, Nat.fold_succ]
      simp only [Nat.fold_zero, Nat.div_one, Nat.mul_one, Nat.add_zero]
      have hand0 : idx.toUInt64 &&& (0 : Nat).toUInt64 = 0 := by
        show idx.toUInt64 &&& 0 = 0
        apply UInt64.toBitVec_inj.mp; simp
      rw [hand0, par64_zero]
      unfold signedStep
      simp [f, hidxN, hG.1]
    have hstages : ∀ (s : Nat) (hs : s ≤ k),
        let st := s.fold (fun _ _ (st : Nat × Array α) => (st.1 + st.1, butterflyStage add sub st.1 st.2)) (1, init)
        st.1 = 2 ^ s ∧
        ∃ (hsz : st.2.size = 2 ^ k),
        ∀ (idx : Nat) (hidx : idx < st.2.size),
          st.2[idx]'hidx = dyadicSum zero add sub f idx ((idx / 2 ^ s) * 2 ^ s) (2 ^ s) := by
      intro s hs
      induction s with
      | zero => exact ⟨rfl, hinit_sz, hinit_get⟩
      | succ s ih =>
        have ⟨ih1, hszS, hgetS⟩ := ih (Nat.le_of_succ_le hs)
        dsimp only
        rw [Nat.fold_succ]
        dsimp only
        rw [ih1]
        have ⟨hszNext, hgetNext⟩ := butterflyStage_spec zero add sub hG f hk31 hs _ hszS hgetS
        refine ⟨by rw [Nat.pow_succ]; omega, hszNext, hgetNext⟩
    have ⟨_, hszK, hgetK⟩ := hstages k (Nat.le_refl k)
    let res := (k.fold (fun _ _ (st : Nat × Array α) => (st.1 + st.1, butterflyStage add sub st.1 st.2)) (1, init)).2
    have hslow_ofFn : slowTransform zero add sub n elem =
        Array.ofFn (fun idx : Fin n =>
          n.fold (fun j hj acc => signedStep add sub (par64 (idx.1.toUInt64 &&& j.toUInt64)) acc (elem j hj)) zero) :=
      fold_push_eq_ofFn n _ n
    rw [hslow_ofFn]
    apply Array.ext
    · rw [Array.size_ofFn]; change n = res.size; rw [hszK, h2k]
    · intro i h1 h2
      rw [Array.size_ofFn] at h1
      rw [Array.getElem_ofFn]
      change _ = res[i]'h2
      rw [hgetK i h2, h2k]
      have hdiv0 : i / n = 0 := Nat.div_eq_of_lt h1
      rw [hdiv0, Nat.zero_mul]
      unfold dyadicSum
      have hpre : ∀ (m : Nat) (hm : m ≤ n),
          m.fold (fun j hj acc => signedStep add sub (par64 (i.toUInt64 &&& j.toUInt64)) acc (elem j (Nat.lt_of_lt_of_le hj hm))) zero =
            m.fold (fun u _ acc => signedStep add sub (par64 (i.toUInt64 &&& u.toUInt64)) acc (f (0 + u))) zero := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Nat.fold_succ, Nat.fold_succ, ih (Nat.le_of_succ_le hm)]
          have hlt : m < n := by omega
          simp [f, hlt]
      exact hpre n (Nat.le_refl n)

/-! ## Bridge theorems for `Array.ofFn`, `(Array.range n).map`, and `n.fold ... push` -/

theorem ofFn_eq_fold_push {α : Type u} (n : Nat) (g : Fin n → α) :
    Array.ofFn g = n.fold (fun i hi a => a.push (g ⟨i, hi⟩)) (Array.emptyWithCapacity n) :=
  (fold_push_eq_ofFn n (fun i hi => g ⟨i, hi⟩) n).symm

theorem array_range_map_eq_fold_push {α : Type u} (n : Nat) (g : Nat → α) :
    (Array.range n).map g = n.fold (fun i _ a => a.push (g i)) (Array.emptyWithCapacity n) := by
  rw [fold_push_eq_ofFn]
  apply Array.ext
  · simp
  · intro i h1 h2; simp

/-- Master parameterized bridge theorem for `Driver.ParityButterfly`. -/
theorem u64_and_comm (a b : UInt64) : (a &&& b) = (b &&& a) := by
  apply UInt64.toBitVec_inj.mp; exact BitVec.and_comm _ _

def par64Bne (x : UInt64) : Bool :=
  let x := x ^^^ (x >>> 32)
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  (x &&& 1) != 0

theorem par64Bne_eq_par64 (x : UInt64) : par64Bne x = par64 x := by
  unfold par64Bne par64
  dsimp only
  let z :=
    let x1 := x ^^^ (x >>> 32)
    let x2 := x1 ^^^ (x1 >>> 16)
    let x3 := x2 ^^^ (x2 >>> 8)
    let x4 := x3 ^^^ (x3 >>> 4)
    let x5 := x4 ^^^ (x4 >>> 2)
    x5 ^^^ (x5 >>> 1)
  change ((z &&& 1) != 0) = ((z &&& 1) == 1)
  cases hz : ((z &&& 1) == 1)
  · have h0 : z &&& 1 = 0 := by
      rw [u64_bit0] at hz
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro k
      rw [UInt64.toNat_and, Nat.testBit_and]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, nat_testBit_one]
      cases hk : decide (k = 0) <;> simp_all
    rw [h0]; rfl
  · have h1 : z &&& 1 = 1 := beq_iff_eq.mp hz
    rw [h1]; rfl

theorem signedStep_not {α : Type u} (add sub : α → α → α) (b : Bool) (acc x : α) :
    (if !b = true then add acc x else sub acc x) = signedStep add sub b acc x := by
  cases b <;> rfl

theorem signedStep_beq_false {α : Type u} (add sub : α → α → α) (b : Bool) (acc x : α) :
    (if (b == false) = true then add acc x else sub acc x) = signedStep add sub b acc x := by
  cases b <;> rfl

theorem fold_to_fastTransform {α : Type u} (zero : α) (add sub : α → α → α) (hG : LawfulGroupOps zero add sub)
    (n cap : Nat) (elem : (j : Nat) → j < n → α)
    (outerStep : (i : Nat) → i < n → Array α → Array α)
    (houter : ∀ i (hi : i < n) out,
      outerStep i hi out =
        out.push (n.fold (fun j hj acc =>
          signedStep add sub (par64 (i.toUInt64 &&& j.toUInt64)) acc (elem j hj)) zero)) :
    n.fold outerStep (Array.emptyWithCapacity cap) = fastTransform zero add sub n elem := by
  let row (i : Nat) (_ : i < n) : α :=
    n.fold (fun j hj acc => signedStep add sub (par64 (i.toUInt64 &&& j.toUInt64)) acc (elem j hj)) zero
  have h1 : n.fold outerStep (Array.emptyWithCapacity cap) =
      n.fold (fun i hi out => out.push (row i hi)) (Array.emptyWithCapacity cap) := by
    congr 1; funext i hi out; exact houter i hi out
  rw [h1, fold_push_eq_ofFn n row cap, ← fold_push_eq_ofFn n row n]
  exact slowTransform_eq_fastTransform zero add sub hG n elem

end LeanNative.Driver.ButterflyLaws
