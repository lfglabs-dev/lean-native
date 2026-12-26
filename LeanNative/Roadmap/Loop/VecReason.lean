import LeanNative.Roadmap.Loop.Reason

/-!
# Reasoning about vector programs

Notation for programs of `K` (`q i` a word variable, `c n` a constant) and the words of a buffer after a vector
store.
-/

/-- Short name for the type of a 32-bit word. -/
abbrev LeanNative.Loop.Ty.i32 : Ty := .int .i32

namespace LeanNative.Loop.E3

open LeanNative.Backend.TargetIR

abbrev Q := Exp .i64
def q (i : Nat) : Q := .var i
def c (n : Nat) : Q := .lit (BitVec.ofNat 64 n)
instance : Add Q := ⟨.bin .add⟩
instance : Sub Q := ⟨.bin .sub⟩
instance : Mul Q := ⟨.bin .mul⟩
def block (ss : List Stmt) : Stmt := ss.foldr Stmt.seq .skip

theorem exec_block_cons (inp : Nat → ByteArray) (c : Stmt) (l : List Stmt) (s : St) :
    (block (c :: l)).exec inp s = (block l).exec inp (c.exec inp s) := rfl

/-- The number in 64-bit variable `i`. -/
def rg (s : St) (i : Nat) : Nat := (s.vars.get (.i64, i)).toNat

/-- Setting a 64-bit variable. -/
theorem set_ok {inp : Nat → ByteArray} {s : St} {i x : Nat} {e : Q} (h : EvN s.vars e x) :
    rg ((Stmt.set .i64 i e).exec inp s) i = x ∧ ∀ j, j ≠ i → rg ((Stmt.set .i64 i e).exec inp s) j = rg s j :=
  ⟨(congrArg BitVec.toNat (setVar_same s (.i64, i) (e.eval s.vars))).trans h,
    fun _ hj => congrArg BitVec.toNat (setVar_ne (u := (.i64, _)) (v := (.i64, i)) s (e.eval s.vars) fun e => hj (Prod.mk.inj e).2)⟩

abbrev W32 := BitVec IntWidth.i32.bits

theorem rd_writeWords {b : ByteArray} : ∀ {m p : Nat} {f : Nat → W32}, (p + m) * 4 ≤ b.size → ∀ r,
    rd .i32 (writeWords b (p * 4) 4 ((List.range m).map fun i => (f i).toNat)) r =
      if p ≤ r ∧ r < p + m then f (r - p) else rd .i32 b r := by
  intro m
  induction m generalizing b with
  | zero => intro p f _ r; rw [ite_eq_right (by omega)]; rfl
  | succ m ih =>
    intro p f hs r
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, writeWords,
      show p * 4 + 4 = (p + 1) * 4 by omega]
    have hw := rd_write (w := .i32) (by decide) b p r (f 0) (by show p * 4 + 4 ≤ _; omega)
    refine (ih (b := writeLE b (p * 4) 4 (f 0).toNat) (p := p + 1) (f := fun i => f (i + 1))
      (by rw [size_writeLE]; omega) r).trans ?_
    by_cases h : p + 1 ≤ r ∧ r < p + 1 + m
    · rw [ite_eq_left h, ite_eq_left (by omega), show r - (p + 1) + 1 = r - p by omega]
    · rw [ite_eq_right h]
      refine hw.trans ?_
      by_cases e : r = p
      · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]
      · rw [ite_eq_right e, ite_eq_right (by omega)]

theorem readLE_add (b : ByteArray) (o n m : Nat) :
    readLE b o (n + m) = readLE b o n + 256 ^ n * readLE b (o + n) m := by
  induction n generalizing o with
  | zero => simp [readLE]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, readLE, readLE, ih, Nat.mul_add, Nat.pow_succ',
      Nat.mul_assoc, show o + 1 + n = o + (n + 1) by omega, ← Nat.add_assoc]

theorem rd_nat (b : ByteArray) (i : Nat) :
    (rd .i64 b i).toNat = (rd .i32 b (2 * i)).toNat + 2 ^ 32 * (rd .i32 b (2 * i + 1)).toNat := by
  rw [rd_toNat (by decide), rd_toNat (by decide), rd_toNat (by decide)]
  show readLE b (i * 8) (4 + 4) = readLE b (2 * i * 4) 4 + 2 ^ 32 * readLE b ((2 * i + 1) * 4) 4
  rw [readLE_add, show 2 * i * 4 = i * 8 by omega, show (2 * i + 1) * 4 = i * 8 + 4 by omega]

theorem rd_whole {b : ByteArray} {i : Nat} {x : BitVec 64} (h1 : rd .i32 b (2 * i) = x.setWidth 32)
    (h2 : rd .i32 b (2 * i + 1) = (x >>> 32).setWidth 32) : rd .i64 b i = x := by
  have e := rd_nat b i
  rw [h1, h2] at e
  apply BitVec.eq_of_toNat_eq
  refine e.trans ?_
  have l := x.isLt
  have a1 : (x.setWidth 32).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth _ _
  have a2 : ((x >>> 32).setWidth 32).toNat = x.toNat / 2 ^ 32 % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine (congr (congrArg (fun a b => a + 2 ^ 32 * b) a1) a2).trans ?_
  show x.toNat % 2 ^ 32 + 2 ^ 32 * (x.toNat / 2 ^ 32 % 2 ^ 32) = x.toNat
  omega

end LeanNative.Loop.E3
