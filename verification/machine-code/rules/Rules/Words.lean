import LeanNative.Roadmap.Loop.Mach.VecBytes

/-!
# Buffers of words, and loops

Facts about the loop language that a proof of a program needs, and nothing about a machine.
-/

namespace Entry.Loops

open LeanNative.Backend.TargetIR LeanNative.Loop

/-! ## Bytes -/

theorem setB_oob {b : ByteArray} {i : Nat} (v : UInt8) (h : b.size ≤ i) : setB b i v = b := by
  rw [setB, dite_eq_right (by omega)]

/-- A write changes its own bytes only. -/
theorem getB_writeLE_out (n : Nat) : ∀ (b : ByteArray) (o v j : Nat), j < o ∨ o + n ≤ j →
    getB (writeLE b o n v) j = getB b j := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b o v j h
    rw [writeLE, ih _ _ _ _ (by omega)]
    by_cases ho : o < b.size
    · rw [getB_setB _ _ _ _ ho, ite_eq_right (by omega)]
    · rw [setB_oob _ (by omega)]

theorem readLE_congr {a b : ByteArray} (n : Nat) : ∀ {o : Nat}, (∀ j, o ≤ j → j < o + n → getB a j = getB b j) →
    readLE a o n = readLE b o n := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro o h
    rw [readLE, readLE, h o (Nat.le_refl _) (by omega), ih fun j h1 h2 => h j (by omega) (by omega)]

theorem readLE_writeLE (n : Nat) : ∀ (b : ByteArray) (o v : Nat), o + n ≤ b.size →
    readLE (writeLE b o n v) o n = v % 2 ^ (8 * n) := by
  induction n with
  | zero => intros; simp [readLE, Nat.mod_one]
  | succ n ih =>
    intro b o v h
    rw [writeLE, readLE, ih _ _ _ (by rw [size_setB]; omega), getB_writeLE_out _ _ _ _ _ (by omega),
      getB_setB _ _ _ _ (by omega), ite_eq_left rfl, UInt8.toNat_ofNat', Nat.mod_mod,
      show 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) by rw [Nat.mul_succ, Nat.pow_add]; omega, Nat.mod_mul]

/-! ## Words -/

theorem getB_writeWords_out (n : Nat) : ∀ (l : List Nat) (b : ByteArray) (o j : Nat), j < o ∨ o + n * l.length ≤ j →
    getB (writeWords b o n l) j = getB b j
  | [], _, _, _, _ => rfl
  | v :: l, b, o, j, h => by
    rw [List.length_cons, Nat.mul_succ] at h
    rw [writeWords, getB_writeWords_out n l _ _ _ (by omega), getB_writeLE_out _ _ _ _ _ (by omega)]

theorem readLE_writeWords (n : Nat) : ∀ (l : List Nat) (b : ByteArray) (o i : Nat) (h : i < l.length),
    o + n * l.length ≤ b.size → readLE (writeWords b o n l) (o + n * i) n = l[i] % 2 ^ (8 * n)
  | v :: l, b, o, 0, _, hs => by
    rw [List.length_cons, Nat.mul_succ] at hs
    rw [writeWords, Nat.mul_zero, Nat.add_zero,
      readLE_congr n fun j h1 h2 => getB_writeWords_out n l _ _ j (by omega), readLE_writeLE _ _ _ _ (by omega)]
    rfl
  | v :: l, b, o, i + 1, h, hs => by
    rw [List.length_cons, Nat.mul_succ] at hs
    rw [writeWords, show o + n * (i + 1) = o + n + n * i by rw [Nat.mul_succ]; omega,
      readLE_writeWords n l _ _ i (by simpa using h) (by rw [size_writeLE]; omega)]
    rfl

/-! ## Loops -/

theorem loop_inv {f : Nat → St → St} {d : Nat} (P : Nat → St → Prop) :
    ∀ (n i : Nat) (s : St) (k : Nat), P k s → (∀ j t, j < n → P (k + j) t → P (k + j + 1) (f (i + j * d) t)) →
      P (k + n) (loop f d n i s)
  | 0, _, _, _, h, _ => h
  | n + 1, i, s, k, h, hs => by
    rw [loop, show k + (n + 1) = k + 1 + n by omega]
    refine loop_inv P n _ _ _ (by simpa using hs 0 s (by omega) h) fun j t hj ht => ?_
    have := hs (j + 1) t (by omega) (by rwa [show k + (j + 1) = k + 1 + j by omega])
    rwa [show k + (j + 1) + 1 = k + 1 + j + 1 by omega, show i + (j + 1) * d = i + d + j * d by rw [Nat.succ_mul]; omega] at this

theorem trip_mul (lo n : Nat) {d : Nat} (h : 0 < d) : trip lo (lo + n * d) d = n := by
  rw [trip, ite_eq_right (by omega), show lo + n * d - lo + d - 1 = d - 1 + n * d by omega,
    Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add]

end Entry.Loops
