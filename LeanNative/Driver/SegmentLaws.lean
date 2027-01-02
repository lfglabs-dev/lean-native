/-! # The theorems behind `Driver.SegmentScan`

They need nothing but Lean's `Init`, so that `Driver.Carried` can take them into the environment of any program. Every runtime
definition is written with `Nat.fold` (never recursion), so `Carried` compiles it directly as a plain loop that `UnpackLoops`
and `RangeSpec` lower into scalar registers. -/

universe u
namespace LeanNative.Driver.SegmentLaws

/-! ## Exact Kadane equivalence over `Int` (unconditional for all `n`, signs, and initial `b0`) -/

def pickMaxInt (x b : Int) : Int := if b < x then x else b
def pickMinInt (x b : Int) : Int := if x < b then x else b

theorem pickMaxInt_assoc (x y z : Int) :
    pickMaxInt x (pickMaxInt y z) = pickMaxInt (pickMaxInt x y) z := by
  unfold pickMaxInt
  by_cases h1 : z < y <;> by_cases h2 : y < x <;> by_cases h3 : z < x <;> simp_all <;> omega

theorem pickMaxInt_rcomm (b x y : Int) :
    pickMaxInt y (pickMaxInt x b) = pickMaxInt x (pickMaxInt y b) := by
  unfold pickMaxInt
  by_cases h1 : b < x <;> by_cases h2 : b < y <;> by_cases h3 : x < y <;> by_cases h4 : y < x <;> simp_all <;> omega

theorem pickMaxInt_add_right (x y c : Int) :
    pickMaxInt x y + c = pickMaxInt (x + c) (y + c) := by
  unfold pickMaxInt
  by_cases h1 : y < x <;> by_cases h2 : y + c < x + c <;> simp_all <;> omega

/-- Contiguous segment sum `v i + v (i + 1) + ... + v (i + len - 1)`. -/
def segSumInt (v : Nat → Int) (i len : Nat) : Int :=
  len.fold (fun d _ s => s + v (i + d)) 0

theorem segSumInt_zero (v : Nat → Int) (i : Nat) : segSumInt v i 0 = 0 := rfl

theorem segSumInt_succ (v : Nat → Int) (i len : Nat) :
    segSumInt v i (len + 1) = segSumInt v i len + v (i + len) := by
  unfold segSumInt
  rw [Nat.fold_succ]

/-- Suffix scan starting at `i` of length `len`, carrying `(runningSum, bestSoFar)`. -/
def suffPairInt (v : Nat → Int) (i len : Nat) (s best : Int) : Int × Int :=
  len.fold (fun d _ (p : Int × Int) =>
    (p.1 + v (i + d), pickMaxInt (p.1 + v (i + d)) p.2)) (s, best)

theorem suffPairInt_succ (v : Nat → Int) (i len : Nat) (s best : Int) :
    suffPairInt v i (len + 1) s best =
      ((suffPairInt v i len s best).1 + v (i + len),
       pickMaxInt ((suffPairInt v i len s best).1 + v (i + len)) (suffPairInt v i len s best).2) := by
  unfold suffPairInt
  rw [Nat.fold_succ]

theorem suffPairInt_fst (v : Nat → Int) (i len : Nat) (s best : Int) :
    (suffPairInt v i len s best).1 = s + segSumInt v i len := by
  induction len with
  | zero => simp [suffPairInt, segSumInt]
  | succ len ih =>
    rw [suffPairInt_succ]
    dsimp only
    rw [ih, segSumInt_succ]
    omega

theorem suffPairInt_snd_max (v : Nat → Int) (i len : Nat) (s best x : Int) :
    (suffPairInt v i len s (pickMaxInt x best)).2 =
      pickMaxInt x (suffPairInt v i len s best).2 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [suffPairInt_succ, suffPairInt_succ]
    dsimp only
    rw [suffPairInt_fst v i len s (pickMaxInt x best), suffPairInt_fst v i len s best, ih]
    exact pickMaxInt_rcomm (suffPairInt v i len s best).2 x (s + segSumInt v i len + v (i + len))

/-- Maximum of `0` and all suffix sums `segSumInt v i (n - i)` ending at `n` (`0 <= i < n`). -/
def bestEndZeroInt (n : Nat) (v : Nat → Int) : Int :=
  n.fold (fun i _ m => pickMaxInt (segSumInt v i (n - i)) m) 0

theorem bestEndZeroInt_raw (n : Nat) (v : Nat → Int) :
    n.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) (v n) =
      bestEndZeroInt n v + v n := by
  unfold bestEndZeroInt
  have h1 : ∀ (k : Nat), k ≤ n →
      k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) (v n) =
        k.fold (fun i _ m => pickMaxInt (segSumInt v i (n - i)) m) 0 + v n := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.fold_succ, Nat.fold_succ, ihk (Nat.le_of_succ_le hk)]
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      have hidx : k + (n - k) = n := by omega
      rw [hsub, segSumInt_succ, hidx, pickMaxInt_add_right]
  exact h1 n (Nat.le_refl n)

/-- Outer `O(n^2)` segment-maximum scan over all non-empty contiguous subarrays of length `n`. -/
def slowMaxInt (n : Nat) (v : Nat → Int) (b0 : Int) : Int :=
  n.fold (fun i _ b => (suffPairInt v i (n - i) 0 b).2) b0

/-- One-pass `O(n)` Kadane segment-maximum scan over `(n, v, b0)`. -/
def kadanePairInt (n : Nat) (v : Nat → Int) (b0 : Int) : Int × Int :=
  n.fold (fun j _ (p : Int × Int) =>
    (pickMaxInt p.1 0 + v j, pickMaxInt (pickMaxInt p.1 0 + v j) p.2)) (0, b0)

def kadaneMaxInt (n : Nat) (v : Nat → Int) (b0 : Int) : Int :=
  (kadanePairInt n v b0).2

theorem slowMaxInt_step (n : Nat) (v : Nat → Int) (b0 : Int) :
    slowMaxInt (n + 1) v b0 =
      n.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m)
        (pickMaxInt (v n) (slowMaxInt n v b0)) := by
  unfold slowMaxInt
  rw [Nat.fold_succ]
  have hlast : n + 1 - n = 1 := by omega
  rw [hlast]
  have h1 : ∀ b, (suffPairInt v n 1 0 b).2 = pickMaxInt (v n) b := by
    intro b
    rw [suffPairInt_succ]
    simp [suffPairInt, Int.zero_add, Nat.add_zero]
  rw [h1]
  have hprefix : ∀ (k : Nat), k ≤ n →
      k.fold (fun i _ b => (suffPairInt v i (n + 1 - i) 0 b).2) b0 =
        k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m)
          (k.fold (fun i _ b => (suffPairInt v i (n - i) 0 b).2) b0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.fold_succ, Nat.fold_succ, Nat.fold_succ, ih (Nat.le_of_succ_le hk)]
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      let prev := k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m)
        (k.fold (fun i _ b => (suffPairInt v i (n - i) 0 b).2) b0)
      have hsuff : (suffPairInt v k ((n - k) + 1) 0 prev).2 =
          pickMaxInt (segSumInt v k ((n - k) + 1)) (suffPairInt v k (n - k) 0 prev).2 := by
        rw [suffPairInt_succ]
        dsimp only
        rw [suffPairInt_fst v k (n - k) 0 prev, Int.zero_add, segSumInt_succ]
      rw [hsub, hsuff]
      have hpull : ∀ (k2 : Nat), ∀ base,
          (suffPairInt v k (n - k) 0
            (k2.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) base)).2 =
          k2.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m)
            (suffPairInt v k (n - k) 0 base).2 := by
        intro k2 base
        induction k2 with
        | zero => rfl
        | succ k2 ih2 =>
          rw [Nat.fold_succ, Nat.fold_succ, suffPairInt_snd_max, ih2]
      rw [hpull k]
  rw [hprefix n (Nat.le_refl n)]
  have hcomm_fold : ∀ (k : Nat) x base,
      pickMaxInt x (k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) base) =
        k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) (pickMaxInt x base) := by
    intro k x base
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.fold_succ, Nat.fold_succ, ← ih]
      exact pickMaxInt_rcomm _ _ _
  exact hcomm_fold n (v n) (n.fold (fun i _ b => (suffPairInt v i (n - i) 0 b).2) b0)

theorem kadanePairInt_inv (n : Nat) (v : Nat → Int) (b0 : Int) :
    pickMaxInt (kadanePairInt n v b0).1 0 = bestEndZeroInt n v ∧
      (kadanePairInt n v b0).2 = slowMaxInt n v b0 := by
  induction n with
  | zero =>
    refine ⟨?_, rfl⟩
    simp [kadanePairInt, bestEndZeroInt, pickMaxInt]
  | succ n ih =>
    have ⟨ih1, ih2⟩ := ih
    have hksucc : kadanePairInt (n + 1) v b0 =
        (pickMaxInt (kadanePairInt n v b0).1 0 + v n,
         pickMaxInt (pickMaxInt (kadanePairInt n v b0).1 0 + v n) (kadanePairInt n v b0).2) := by
      unfold kadanePairInt; rw [Nat.fold_succ]
    rw [hksucc]
    dsimp only
    rw [ih1, ih2]
    have hshift : ∀ (k : Nat) (S : Int),
        k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) (pickMaxInt (v n) S) =
          pickMaxInt (k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) (v n)) S := by
      intro k S
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Nat.fold_succ, Nat.fold_succ, ihk]
        exact pickMaxInt_assoc _ _ S
    refine ⟨?_, ?_⟩
    · conv => rhs; unfold bestEndZeroInt
      rw [Nat.fold_succ]
      have hlast : n + 1 - n = 1 := by omega
      have h1 : segSumInt v n 1 = v n := by rw [segSumInt_succ, segSumInt_zero, Int.zero_add, Nat.add_zero]
      rw [hlast, h1]
      have hpull0 : ∀ (k : Nat) base,
          k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) (pickMaxInt (v n) base) =
            pickMaxInt (v n) (k.fold (fun i _ m => pickMaxInt (segSumInt v i (n + 1 - i)) m) base) := by
        intro k base
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Nat.fold_succ, Nat.fold_succ, ihk]
          exact pickMaxInt_rcomm _ _ _
      rw [← hpull0 n 0, hshift n 0, bestEndZeroInt_raw n v]
    · rw [slowMaxInt_step, hshift n (slowMaxInt n v b0), bestEndZeroInt_raw n v]

/-- Master theorem on `Int`: the `O(n^2)` segment-maximum scan equals 1-pass `O(n)` Kadane. -/
theorem slowMaxInt_eq_kadaneMaxInt (n : Nat) (v : Nat → Int) (b0 : Int) :
    slowMaxInt n v b0 = kadaneMaxInt n v b0 :=
  (kadanePairInt_inv n v b0).2.symm

/-! ## Dual `O(n)` Kadane theorem for minimum subarray (`pickMinInt`) -/

theorem pickMinInt_neg (x b : Int) : pickMinInt x b = - pickMaxInt (-x) (-b) := by
  unfold pickMinInt pickMaxInt
  by_cases h1 : x < b <;> by_cases h2 : -b < -x <;> simp_all <;> omega

def suffMinPairInt (v : Nat → Int) (i len : Nat) (s best : Int) : Int × Int :=
  len.fold (fun d _ (p : Int × Int) =>
    (p.1 + v (i + d), pickMinInt (p.1 + v (i + d)) p.2)) (s, best)

def slowMinInt (n : Nat) (v : Nat → Int) (b0 : Int) : Int :=
  n.fold (fun i _ b => (suffMinPairInt v i (n - i) 0 b).2) b0

def kadaneMinInt (n : Nat) (v : Nat → Int) (b0 : Int) : Int :=
  (n.fold (fun j _ (p : Int × Int) =>
    (pickMinInt p.1 0 + v j, pickMinInt (pickMinInt p.1 0 + v j) p.2)) (0, b0)).2

theorem suffMinPairInt_eq_neg (v : Nat → Int) (i len : Nat) (s best : Int) :
    suffMinPairInt v i len s best =
      (-(suffPairInt (fun k => -v k) i len (-s) (-best)).1,
       -(suffPairInt (fun k => -v k) i len (-s) (-best)).2) := by
  induction len with
  | zero => simp [suffMinPairInt, suffPairInt]
  | succ len ih =>
    unfold suffMinPairInt suffPairInt at ih ⊢
    rw [Nat.fold_succ, Nat.fold_succ, ih]
    dsimp only
    rw [pickMinInt_neg]
    let A := (len.fold (fun d _ (p : Int × Int) => (p.1 + -v (i + d), pickMaxInt (p.1 + -v (i + d)) p.2)) (-s, -best)).1
    have hsum : -A + v (i + len) = -(A + -v (i + len)) := by omega
    change (-A + v (i + len), -pickMaxInt (-(-A + v (i + len))) (-(-(len.fold (fun d _ (p : Int × Int) => (p.1 + -v (i + d), pickMaxInt (p.1 + -v (i + d)) p.2)) (-s, -best)).2))) = _
    rw [hsum, Int.neg_neg, Int.neg_neg]

theorem slowMinInt_eq_kadaneMinInt (n : Nat) (v : Nat → Int) (b0 : Int) :
    slowMinInt n v b0 = kadaneMinInt n v b0 := by
  have hslow : slowMinInt n v b0 = - slowMaxInt n (fun k => -v k) (-b0) := by
    unfold slowMinInt slowMaxInt
    have hpre : ∀ (k : Nat),
        k.fold (fun i _ b => (suffMinPairInt v i (n - i) 0 b).2) b0 =
          - (k.fold (fun i _ b => (suffPairInt (fun t => -v t) i (n - i) 0 b).2) (-b0)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.fold_succ, Nat.fold_succ, ihk, suffMinPairInt_eq_neg, Int.neg_zero, Int.neg_neg]
    exact hpre n
  have hkad : kadaneMinInt n v b0 = - kadaneMaxInt n (fun k => -v k) (-b0) := by
    unfold kadaneMinInt kadaneMaxInt kadanePairInt
    have hpair : ∀ (k : Nat),
        k.fold (fun j _ (p : Int × Int) =>
          (pickMinInt p.1 0 + v j, pickMinInt (pickMinInt p.1 0 + v j) p.2)) (0, b0) =
        (-(k.fold (fun j _ (p : Int × Int) =>
          (pickMaxInt p.1 0 + -v j, pickMaxInt (pickMaxInt p.1 0 + -v j) p.2)) (0, -b0)).1,
         -(k.fold (fun j _ (p : Int × Int) =>
          (pickMaxInt p.1 0 + -v j, pickMaxInt (pickMaxInt p.1 0 + -v j) p.2)) (0, -b0)).2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.fold_succ, Nat.fold_succ, ihk]
        dsimp only
        rw [pickMinInt_neg, Int.neg_zero, Int.neg_neg]
        let X := (k.fold (fun j _ (p : Int × Int) =>
          (pickMaxInt p.1 0 + -v j, pickMaxInt (pickMaxInt p.1 0 + -v j) p.2)) (0, -b0)).1
        have hc : -pickMaxInt X 0 + v k = -(pickMaxInt X 0 + -v k) := by omega
        change (-pickMaxInt X 0 + v k, pickMinInt (-pickMaxInt X 0 + v k) _) = _
        rw [hc, pickMinInt_neg, Int.neg_neg, Int.neg_neg]
    rw [hpair n]
  rw [hslow, hkad, slowMaxInt_eq_kadaneMaxInt]

/-! ## Bridge from user recursive suffix workers (`worker_max_int_eq`) -/

theorem worker_max_int_eq (n : Nat) (v : Nat → Int) (worker : Nat → Int → Int → Int)
    (pick : Int → Int → Int) (hpick : ∀ x b, pick x b = pickMaxInt x b)
    (hstep : ∀ j s b, worker j s b = if j < n then worker (j + 1) (s + v j) (pick (s + v j) b) else b) :
    ∀ i s b, i ≤ n → worker i s b = (suffPairInt v i (n - i) s b).2 := by
  have hshift : ∀ i m s0 b0,
      suffPairInt v i (m + 1) s0 b0 =
        suffPairInt v (i + 1) m (s0 + v i) (pickMaxInt (s0 + v i) b0) := by
    intro i m
    induction m with
    | zero =>
      intro s0 b0
      rw [suffPairInt_succ]
      simp [suffPairInt, Nat.add_zero]
    | succ m ihm =>
      intro s0 b0
      rw [suffPairInt_succ v i (m + 1), ihm s0 b0, suffPairInt_succ v (i + 1) m]
      have hidx : i + (m + 1) = i + 1 + m := by omega
      rw [hidx]
  have hlen : ∀ len i s b, len = n - i → i ≤ n → worker i s b = (suffPairInt v i len s b).2 := by
    intro len
    induction len with
    | zero =>
      intro i s b hlen hle
      have hi : i = n := by omega
      subst hi
      rw [hstep i s b]
      simp [suffPairInt]
    | succ len ih =>
      intro i s b hlen hle
      have hlt : i < n := by omega
      rw [hstep i s b]
      simp only [hlt, ↓reduceIte]
      rw [hpick, ih (i + 1) (s + v i) (pickMaxInt (s + v i) b) (by omega) (by omega), hshift i len s b]
  intro i s b hle
  exact hlen (n - i) i s b rfl hle

theorem worker_min_int_eq (n : Nat) (v : Nat → Int) (worker : Nat → Int → Int → Int)
    (pick : Int → Int → Int) (hpick : ∀ x b, pick x b = pickMinInt x b)
    (hstep : ∀ j s b, worker j s b = if j < n then worker (j + 1) (s + v j) (pick (s + v j) b) else b) :
    ∀ i s b, i ≤ n → worker i s b = (suffMinPairInt v i (n - i) s b).2 := by
  have hshift : ∀ i m s0 b0,
      suffMinPairInt v i (m + 1) s0 b0 =
        suffMinPairInt v (i + 1) m (s0 + v i) (pickMinInt (s0 + v i) b0) := by
    intro i m
    induction m with
    | zero =>
      intro s0 b0
      unfold suffMinPairInt
      simp [Nat.fold_succ, Nat.fold_zero, Nat.add_zero]
    | succ m ihm =>
      intro s0 b0
      unfold suffMinPairInt at ihm ⊢
      rw [Nat.fold_succ (m + 1), ihm s0 b0, Nat.fold_succ m]
      have hidx : i + (m + 1) = i + 1 + m := by omega
      rw [hidx]
  have hlen : ∀ len i s b, len = n - i → i ≤ n → worker i s b = (suffMinPairInt v i len s b).2 := by
    intro len
    induction len with
    | zero =>
      intro i s b hlen hle
      have hi : i = n := by omega
      subst hi
      rw [hstep i s b]
      simp [suffMinPairInt]
    | succ len ih =>
      intro i s b hlen hle
      have hlt : i < n := by omega
      rw [hstep i s b]
      simp only [hlt, ↓reduceIte]
      rw [hpick, ih (i + 1) (s + v i) (pickMinInt (s + v i) b) (by omega) (by omega), hshift i len s b]
  intro i s b hle
  exact hlen (n - i) i s b rfl hle

/-! ## Exact `Int64` Kadane under bounded segment sums -/

def pickMaxI64 (x b : Int64) : Int64 := if b < x then x else b
def pickMinI64 (x b : Int64) : Int64 := if x < b then x else b

def InI64 (z : Int) : Prop := (-9223372036854775808 : Int) ≤ z ∧ z ≤ 9223372036854775807

theorem int64_toInt_bounds (x : Int64) : InI64 x.toInt := by
  have h1 : (-9223372036854775808 : Int) ≤ x.toInt := x.toBitVec.le_toInt
  have h2 : x.toInt < 9223372036854775808 := x.toBitVec.toInt_lt
  exact ⟨h1, by omega⟩

theorem int64_add_toInt (x y : Int64) (h : InI64 (x.toInt + y.toInt)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [Int64.toInt_add]
  apply Int.bmod_eq_of_le
  · have : -((2 ^ 64 : Nat) : Int) / 2 = -9223372036854775808 := rfl
    have ⟨h1, _⟩ := h; omega
  · have : ((2 ^ 64 : Nat) : Int) / 2 = 9223372036854775808 := rfl
    have ⟨_, h2⟩ := h; omega

theorem pickMaxI64_toInt (x b : Int64) :
    (pickMaxI64 x b).toInt = pickMaxInt x.toInt b.toInt := by
  unfold pickMaxI64 pickMaxInt
  have hlt : (b < x) ↔ (b.toInt < x.toInt) := Int64.lt_iff_toInt_lt
  by_cases h : b < x
  · have h' : b.toInt < x.toInt := hlt.mp h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ b.toInt < x.toInt := fun hc => h (hlt.mpr hc)
    simp only [h, h', ↓reduceIte]

def suffPairI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) (i len : Nat) (hi : i + len ≤ n)
    (s best : Int64) : Int64 × Int64 :=
  len.fold (fun d hd (p : Int64 × Int64) =>
    (p.1 + elem (i + d) (by have := hd; have := hi; omega),
     pickMaxI64 (p.1 + elem (i + d) (by have := hd; have := hi; omega)) p.2)) (s, best)

def slowMaxI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) (b0 : Int64) : Int64 :=
  n.fold (fun i _ b => (suffPairI64 n elem i (n - i) (by omega) 0 b).2) b0

def kadaneMaxI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) (b0 : Int64) : Int64 :=
  (n.fold (fun j hj (p : Int64 × Int64) =>
    (pickMaxI64 p.1 0 + elem j hj, pickMaxI64 (pickMaxI64 p.1 0 + elem j hj) p.2)) (0, b0)).2

def extElemI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) (k : Nat) : Int :=
  if h : k < n then (elem k h).toInt else 0

theorem bestEndZeroInt_attained (n : Nat) (v : Nat → Int) :
    ∃ i, i ≤ n ∧ bestEndZeroInt n v = segSumInt v i (n - i) := by
  unfold bestEndZeroInt
  have hgen : ∀ (k : Nat), k ≤ n →
      (∃ i, i < k ∧ k.fold (fun i _ m => pickMaxInt (segSumInt v i (n - i)) m) 0 = segSumInt v i (n - i)) ∨
        k.fold (fun i _ m => pickMaxInt (segSumInt v i (n - i)) m) 0 = 0 := by
    intro k hk
    induction k with
    | zero => exact .inr rfl
    | succ k ih =>
      rw [Nat.fold_succ]
      unfold pickMaxInt
      split
      · exact .inl ⟨k, Nat.lt_succ_self k, rfl⟩
      · rcases ih (Nat.le_of_succ_le hk) with ⟨i, hi, heq⟩ | hz
        · exact .inl ⟨i, Nat.lt_succ_of_lt hi, heq⟩
        · exact .inr hz
  rcases hgen n (Nat.le_refl n) with ⟨i, hi, heq⟩ | hz
  · exact ⟨i, Nat.le_of_lt hi, heq⟩
  · refine ⟨n, Nat.le_refl n, ?_⟩
    rw [hz, Nat.sub_self, segSumInt_zero]

theorem slowMaxI64_eq_kadaneMaxI64_of_fits (n : Nat) (elem : (k : Nat) → k < n → Int64) (b0 : Int64)
    (hfits : ∀ i len, i + len ≤ n → InI64 (segSumInt (extElemI64 n elem) i len)) :
    slowMaxI64 n elem b0 = kadaneMaxI64 n elem b0 := by
  let v := extElemI64 n elem
  apply Int64.toInt_inj.mp
  have hsuff : ∀ i len (hi : i + len ≤ n) (b : Int64),
      (suffPairI64 n elem i len hi 0 b).1.toInt = (suffPairInt v i len 0 b.toInt).1 ∧
      (suffPairI64 n elem i len hi 0 b).2.toInt = (suffPairInt v i len 0 b.toInt).2 := by
    intro i len hi b
    induction len with
    | zero => simp [suffPairI64, suffPairInt]
    | succ len ih =>
      have hi' : i + len ≤ n := by omega
      have ⟨ih1, ih2⟩ := ih hi'
      unfold suffPairI64 at ih1 ih2 ⊢
      rw [Nat.fold_succ, suffPairInt_succ]
      dsimp only
      let P := len.fold (fun d _ (p : Int64 × Int64) =>
        (p.1 + elem (i + d) (by omega), pickMaxI64 (p.1 + elem (i + d) (by omega)) p.2)) (0, b)
      have hfst : P.1.toInt = segSumInt v i len := by
        rw [ih1, suffPairInt_fst, Int.zero_add]
      have hsnd : P.2.toInt = (suffPairInt v i len 0 b.toInt).2 := ih2
      have hlt_il : i + len < n := by omega
      have hv : (elem (i + len) hlt_il).toInt = v (i + len) := by
        unfold v extElemI64
        simp only [hlt_il, ↓reduceDIte]
      have hsum_fit : InI64 (segSumInt v i len + v (i + len)) := by
        rw [← segSumInt_succ]
        exact hfits i (len + 1) hi
      have hadd := int64_add_toInt P.1 (elem (i + len) hlt_il) (by rw [hfst, hv]; exact hsum_fit)
      refine ⟨?_, ?_⟩
      · show (P.1 + elem (i + len) hlt_il).toInt = _
        rw [hadd, hfst, hv, suffPairInt_fst, Int.zero_add]
      · show (pickMaxI64 (P.1 + elem (i + len) hlt_il) P.2).toInt = _
        rw [pickMaxI64_toInt, hadd, hsnd, hfst, hv, suffPairInt_fst, Int.zero_add]
  have hslow : (slowMaxI64 n elem b0).toInt = slowMaxInt n v b0.toInt := by
    unfold slowMaxI64 slowMaxInt
    have hpre : ∀ (k : Nat) (hk : k ≤ n),
        (k.fold (fun i _ b => (suffPairI64 n elem i (n - i) (by omega) 0 b).2) b0).toInt =
          k.fold (fun i _ b => (suffPairInt v i (n - i) 0 b).2) b0.toInt := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.fold_succ, Nat.fold_succ]
        have h1 := (hsuff k (n - k) (by omega)
          (k.fold (fun i _ b => (suffPairI64 n elem i (n - i) (by omega) 0 b).2) b0)).2
        rw [h1, ih (Nat.le_of_succ_le hk)]
    exact hpre n (Nat.le_refl n)
  have hkad : (kadaneMaxI64 n elem b0).toInt = kadaneMaxInt n v b0.toInt := by
    unfold kadaneMaxI64 kadaneMaxInt kadanePairInt
    have hpre : ∀ (k : Nat) (hk : k ≤ n),
        let p64 := k.fold (fun j hj (p : Int64 × Int64) =>
          (pickMaxI64 p.1 0 + elem j (Nat.lt_of_lt_of_le hj hk),
           pickMaxI64 (pickMaxI64 p.1 0 + elem j (Nat.lt_of_lt_of_le hj hk)) p.2)) (0, b0)
        p64.1.toInt = (kadanePairInt k v b0.toInt).1 ∧
        p64.2.toInt = (kadanePairInt k v b0.toInt).2 := by
      intro k hk
      induction k with
      | zero => simp [kadanePairInt]
      | succ k ih =>
        have ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
        dsimp only at ih1 ih2 ⊢
        rw [Nat.fold_succ]
        have hksucc : kadanePairInt (k + 1) v b0.toInt =
            (pickMaxInt (kadanePairInt k v b0.toInt).1 0 + v k,
             pickMaxInt (pickMaxInt (kadanePairInt k v b0.toInt).1 0 + v k) (kadanePairInt k v b0.toInt).2) := by
          unfold kadanePairInt; rw [Nat.fold_succ]
        rw [hksucc]
        dsimp only
        let p64 := k.fold (fun j hj (p : Int64 × Int64) =>
          (pickMaxI64 p.1 0 + elem j (Nat.lt_of_lt_of_le hj (Nat.le_of_succ_le hk)),
           pickMaxI64 (pickMaxI64 p.1 0 + elem j (Nat.lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) p.2)) (0, b0)
        have hmax0 : (pickMaxI64 p64.1 0).toInt = bestEndZeroInt k v := by
          rw [pickMaxI64_toInt, ih1, Int64.toInt_zero, (kadanePairInt_inv k v b0.toInt).1]
        have ⟨i0, hi0, hseg⟩ := bestEndZeroInt_attained k v
        have hlt_k : k < n := by omega
        have hv : (elem k hlt_k).toInt = v k := by
          unfold v extElemI64; simp only [hlt_k, ↓reduceDIte]
        have hfit_cur : InI64 ((pickMaxI64 p64.1 0).toInt + (elem k hlt_k).toInt) := by
          rw [hmax0, hseg, hv]
          have hidx : i0 + (k - i0) = k := by omega
          conv => arg 1; arg 2; rw [← hidx]
          rw [← segSumInt_succ]
          exact hfits i0 (k - i0 + 1) (by omega)
        have hadd := int64_add_toInt (pickMaxI64 p64.1 0) (elem k hlt_k) hfit_cur
        refine ⟨?_, ?_⟩
        · show (pickMaxI64 p64.1 0 + elem k hlt_k).toInt = _
          rw [hadd, pickMaxI64_toInt, ih1, Int64.toInt_zero, hv]
        · show (pickMaxI64 (pickMaxI64 p64.1 0 + elem k hlt_k) p64.2).toInt = _
          rw [pickMaxI64_toInt, hadd, pickMaxI64_toInt, ih1, ih2, Int64.toInt_zero, hv]
    exact (hpre n (Nat.le_refl n)).2
  rw [hslow, hkad, slowMaxInt_eq_kadaneMaxInt]

/-! ### Fast Path 1: Zero-prescan `O(1)` length check when `|elem k| <= 2^32` -/

theorem segSumInt_abs_bound (v : Nat → Int) (M : Int)
    (hbnd : ∀ k, -M ≤ v k ∧ v k ≤ M) (i len : Nat) :
    -((len : Int) * M) ≤ segSumInt v i len ∧ segSumInt v i len ≤ (len : Int) * M := by
  induction len with
  | zero => simp [segSumInt]
  | succ len ih =>
    rw [segSumInt_succ]
    have ⟨hl, hr⟩ := ih
    have ⟨hvl, hvr⟩ := hbnd (i + len)
    have hstep : ((len + 1 : Nat) : Int) * M = (len : Int) * M + M := by
      have h1 : ((len + 1 : Nat) : Int) = (len : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    rw [hstep]
    omega

def fastBoundedMaxI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) (b0 : Int64) : Int64 :=
  if n ≤ 2147483647 then kadaneMaxI64 n elem b0 else slowMaxI64 n elem b0

theorem slowMaxI64_eq_fastBoundedMaxI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) (b0 : Int64)
    (hbnd : ∀ k (hk : k < n), (-4294967296 : Int) ≤ (elem k hk).toInt ∧ (elem k hk).toInt ≤ 4294967296) :
    slowMaxI64 n elem b0 = fastBoundedMaxI64 n elem b0 := by
  unfold fastBoundedMaxI64
  by_cases hn : n ≤ 2147483647
  · simp only [hn, ↓reduceIte]
    apply slowMaxI64_eq_kadaneMaxI64_of_fits
    intro i len hle
    have hext : ∀ k, (-4294967296 : Int) ≤ extElemI64 n elem k ∧ extElemI64 n elem k ≤ 4294967296 := by
      intro k; unfold extElemI64
      by_cases hk : k < n
      · simp only [hk, ↓reduceDIte]; exact hbnd k hk
      · simp only [hk, ↓reduceDIte]; omega
    have ⟨hl, hr⟩ := segSumInt_abs_bound (extElemI64 n elem) 4294967296 hext i len
    have hlen : len ≤ 2147483647 := by omega
    have hmul : (len : Int) * 4294967296 ≤ 2147483647 * 4294967296 :=
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hlen) (by omega)
    unfold InI64
    omega
  · simp only [hn, ↓reduceIte]

theorem int32_toInt64_bounded (x : Int32) :
    (-4294967296 : Int) ≤ x.toInt64.toInt ∧ x.toInt64.toInt ≤ 4294967296 := by
  rw [Int32.toInt_toInt64]
  have h1 : (-2147483648 : Int) ≤ x.toInt := x.toBitVec.le_toInt
  have h2 : x.toInt < 2147483648 := x.toBitVec.toInt_lt
  omega

theorem int16_toInt64_bounded (x : Int16) :
    (-4294967296 : Int) ≤ x.toInt64.toInt ∧ x.toInt64.toInt ≤ 4294967296 := by
  rw [Int16.toInt_toInt64]
  have h1 : (-32768 : Int) ≤ x.toInt := x.toBitVec.le_toInt
  have h2 : x.toInt < 32768 := x.toBitVec.toInt_lt
  omega

theorem int8_toInt64_bounded (x : Int8) :
    (-4294967296 : Int) ≤ x.toInt64.toInt ∧ x.toInt64.toInt ≤ 4294967296 := by
  rw [Int8.toInt_toInt64]
  have h1 : (-128 : Int) ≤ x.toInt := x.toBitVec.le_toInt
  have h2 : x.toInt < 128 := x.toBitVec.toInt_lt
  omega

/-! ### Fast Path 2: General 1-pass `absSumFitsI64` for arbitrary `Int64` arrays -/

def magCap64 (x : Int64) : UInt64 :=
  if x == (-9223372036854775808 : Int64) then 9223372036854775808
  else if x < 0 then (-x).toUInt64
  else x.toUInt64

def addSat63 (u x : UInt64) : UInt64 :=
  if u ≤ 9223372036854775807 && x ≤ 9223372036854775807 - u then u + x else 9223372036854775808

def absSumFitsI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) : Bool :=
  n.fold (fun k hk u => addSat63 u (magCap64 (elem k hk))) 0 ≤ 9223372036854775807

def fastGeneralMaxI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) (b0 : Int64) : Int64 :=
  if n ≤ 3 then slowMaxI64 n elem b0
  else if absSumFitsI64 n elem then kadaneMaxI64 n elem b0
  else slowMaxI64 n elem b0

theorem nonneg_int64_toUInt64_toNat {y : Int64} (hy : 0 ≤ y.toInt) :
    (y.toUInt64.toNat : Int) = y.toInt := by
  have h1 : y.toInt = y.toBitVec.toInt := rfl
  have h2 : y.toUInt64.toNat = y.toBitVec.toNat := rfl
  rw [h1, h2]
  rw [h1, BitVec.toInt] at hy
  rw [BitVec.toInt]
  by_cases hlt : 2 * y.toBitVec.toNat < 2 ^ 64
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte] at hy
    have hbound : y.toBitVec.toNat < 2 ^ 64 := y.toBitVec.isLt
    omega

theorem magCap64_spec (x : Int64) :
    -((magCap64 x).toNat : Int) ≤ x.toInt ∧ x.toInt ≤ ((magCap64 x).toNat : Int) := by
  unfold magCap64
  have ⟨hmin, hmax⟩ := int64_toInt_bounds x
  by_cases hmin_eq : (x == (-9223372036854775808 : Int64)) = true
  · rw [hmin_eq]
    simp only [↓reduceIte]
    have ht : (9223372036854775808 : UInt64).toNat = 9223372036854775808 := rfl
    rw [ht]; omega
  · have hmin_f : (x == (-9223372036854775808 : Int64)) = false := Bool.eq_false_iff.mpr hmin_eq
    rw [hmin_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne_min : x.toInt ≠ -9223372036854775808 := by
      intro heq
      apply hmin_eq
      apply beq_iff_eq.mpr
      apply Int64.toInt_inj.mp
      exact heq
    have hlt_iff : (x < 0) ↔ (x.toInt < 0) := by
      rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
    by_cases hneg : x < 0
    · simp only [hneg, ↓reduceIte]
      have hxneg : x.toInt < 0 := hlt_iff.mp hneg
      have hneg_toInt : (-x).toInt = -x.toInt := by
        rw [Int64.toInt_neg]
        apply Int.bmod_eq_of_le
        · have : -((2 ^ 64 : Nat) : Int) / 2 = -9223372036854775808 := rfl; omega
        · have : ((2 ^ 64 : Nat) : Int) / 2 = 9223372036854775808 := rfl; omega
      have hpos : 0 ≤ (-x).toInt := by omega
      have hu := nonneg_int64_toUInt64_toNat hpos
      rw [hu, hneg_toInt]
      omega
    · simp only [hneg, ↓reduceIte]
      have hxpos : 0 ≤ x.toInt := by
        have : ¬ x.toInt < 0 := fun hc => hneg (hlt_iff.mpr hc)
        omega
      have hu := nonneg_int64_toUInt64_toNat hxpos
      rw [hu]; omega

theorem addSat63_mono_le {u x : UInt64} (h : (addSat63 u x).toNat ≤ 9223372036854775807) :
    u.toNat ≤ 9223372036854775807 ∧ (addSat63 u x).toNat = u.toNat + x.toNat := by
  unfold addSat63 at h ⊢
  have hc1 : (u ≤ 9223372036854775807) ↔ (u.toNat ≤ 9223372036854775807) := UInt64.le_iff_toNat_le
  by_cases hcond : (u ≤ 9223372036854775807 && x ≤ 9223372036854775807 - u) = true
  · simp only [hcond, ↓reduceIte] at h ⊢
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hcond
    have hua : u.toNat ≤ 9223372036854775807 := hc1.mp (of_decide_eq_true ha)
    have hxb : x.toNat ≤ (9223372036854775807 - u).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hb)
    have hsub : (9223372036854775807 - u).toNat = 9223372036854775807 - u.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (of_decide_eq_true ha)]
      rfl
    rw [hsub] at hxb
    have hadd : (u + x).toNat = u.toNat + x.toNat := by
      rw [UInt64.toNat_add]
      have hsize : UInt64.size = 18446744073709551616 := rfl
      omega
    exact ⟨hua, hadd⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    have ht : (9223372036854775808 : UInt64).toNat = 9223372036854775808 := rfl
    rw [ht] at h
    omega

theorem slowMaxI64_eq_fastGeneralMaxI64 (n : Nat) (elem : (k : Nat) → k < n → Int64) (b0 : Int64) :
    slowMaxI64 n elem b0 = fastGeneralMaxI64 n elem b0 := by
  unfold fastGeneralMaxI64
  by_cases hn : n ≤ 3
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    by_cases hfits_b : absSumFitsI64 n elem = true
    · simp only [hfits_b, ↓reduceIte]
      apply slowMaxI64_eq_kadaneMaxI64_of_fits
      unfold absSumFitsI64 at hfits_b
      have htot_le : (n.fold (fun k hk u => addSat63 u (magCap64 (elem k hk))) 0).toNat ≤ 9223372036854775807 :=
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hfits_b)
      let absAt (k : Nat) : Nat := if hk : k < n then (magCap64 (elem k hk)).toNat else 0
      let absPre (m : Nat) : Nat := m.fold (fun k _ s => s + absAt k) 0
      have hfold_eq : ∀ (m : Nat) (hm : m ≤ n),
          (m.fold (fun k hk u => addSat63 u (magCap64 (elem k (Nat.lt_of_lt_of_le hk hm)))) 0).toNat ≤ 9223372036854775807 →
          (m.fold (fun k hk u => addSat63 u (magCap64 (elem k (Nat.lt_of_lt_of_le hk hm)))) 0).toNat = absPre m := by
        intro m hm
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          rw [Nat.fold_succ]
          intro hle
          have ⟨hprev_le, hadd_eq⟩ := addSat63_mono_le hle
          rw [hadd_eq, ih (Nat.le_of_succ_le hm) hprev_le]
          unfold absPre
          rw [Nat.fold_succ]
          unfold absAt
          have hltm : m < n := by omega
          simp only [hltm, ↓reduceDIte]
      have hpre_bound : absPre n ≤ 9223372036854775807 := by
        rw [← hfold_eq n (Nat.le_refl n) htot_le]
        exact htot_le
      have hpre_mono : ∀ a b, a ≤ b → absPre a ≤ absPre b := by
        intro a b hab
        induction b with
        | zero =>
          have ha : a = 0 := by omega
          subst ha; exact Nat.le_refl _
        | succ b ih =>
          by_cases hab' : a ≤ b
          · have h1 := ih hab'
            have h2 : absPre (b + 1) = absPre b + absAt b := by unfold absPre; rw [Nat.fold_succ]
            omega
          · have ha : a = b + 1 := by omega
            subst ha; exact Nat.le_refl _
      intro i len hilen
      have hseg_abs : -((absPre (i + len) - absPre i : Nat) : Int) ≤ segSumInt (extElemI64 n elem) i len ∧
          segSumInt (extElemI64 n elem) i len ≤ ((absPre (i + len) - absPre i : Nat) : Int) := by
        induction len with
        | zero => simp [segSumInt]
        | succ len ih =>
          have hle' : i + len ≤ n := by omega
          have ⟨ihl, ihr⟩ := ih hle'
          rw [segSumInt_succ]
          have hlt_k : i + len < n := by omega
          have hext_k : extElemI64 n elem (i + len) = (elem (i + len) hlt_k).toInt := by
            unfold extElemI64; simp only [hlt_k, ↓reduceDIte]
          have habs_k : absAt (i + len) = (magCap64 (elem (i + len) hlt_k)).toNat := by
            unfold absAt; simp only [hlt_k, ↓reduceDIte]
          have ⟨hml, hmr⟩ := magCap64_spec (elem (i + len) hlt_k)
          rw [← hext_k, ← habs_k] at hml hmr
          have hpre_step : absPre (i + (len + 1)) = absPre (i + len) + absAt (i + len) := by
            have hidx : i + (len + 1) = (i + len) + 1 := by omega
            rw [hidx]; unfold absPre; rw [Nat.fold_succ]
          have hge_i : absPre i ≤ absPre (i + len) := hpre_mono i (i + len) (by omega)
          omega
      have hdiff_le : absPre (i + len) - absPre i ≤ 9223372036854775807 := by
        have h1 : absPre (i + len) ≤ absPre n := hpre_mono (i + len) n hilen
        omega
      unfold InI64
      omega
    · simp only [hfits_b, Bool.false_eq_true, ↓reduceIte]

theorem worker_max_i64_eq (n : Nat) (elem : (k : Nat) → k < n → Int64) (worker : Nat → Int64 → Int64 → Int64)
    (pick : Int64 → Int64 → Int64) (hpick : ∀ x b, pick x b = pickMaxI64 x b)
    (hstep : ∀ j s b, worker j s b =
      if h : j < n then worker (j + 1) (s + elem j h) (pick (s + elem j h) b) else b) :
    ∀ i s b, (hi : i ≤ n) → worker i s b = (suffPairI64 n elem i (n - i) (by omega) s b).2 := by
  have hshift : ∀ i m (hm : i + (m + 1) ≤ n) s0 b0,
      suffPairI64 n elem i (m + 1) hm s0 b0 =
        suffPairI64 n elem (i + 1) m (by omega) (s0 + elem i (by omega)) (pickMaxI64 (s0 + elem i (by omega)) b0) := by
    intro i m
    induction m with
    | zero =>
      intro hm s0 b0
      unfold suffPairI64
      simp [Nat.fold_succ, Nat.fold_zero, Nat.add_zero]
    | succ m ihm =>
      intro hm s0 b0
      have hm1 : i + (m + 1) ≤ n := by omega
      have h1 := ihm hm1 s0 b0
      unfold suffPairI64 at h1 ⊢
      rw [Nat.fold_succ (m + 1), h1, Nat.fold_succ m]
      have helem : elem (i + (m + 1)) (by omega) = elem (i + 1 + m) (by omega) := by
        congr 1; omega
      rw [helem]
  have hlen : ∀ len i s b, (hlen : len = n - i) → (hi : i ≤ n) →
      worker i s b = (suffPairI64 n elem i len (by omega) s b).2 := by
    intro len
    induction len with
    | zero =>
      intro i s b hlen hi
      have hieq : i = n := by omega
      subst hieq
      rw [hstep i s b]
      simp [suffPairI64]
    | succ len ih =>
      intro i s b hlen hi
      have hlt : i < n := by omega
      rw [hstep i s b]
      simp only [hlt, ↓reduceDIte]
      rw [hpick,
        ih (i + 1) (s + elem i hlt) (pickMaxI64 (s + elem i hlt) b) (by omega) (by omega),
        hshift i len (by omega) s b]
  intro i s b hi
  exact hlen (n - i) i s b rfl hi

/-! ## Direct end-to-end bridges and comparator normalizers for `SegmentScan` -/

theorem list_range_eq_fold {β : Type u} (n : Nat) (f : β → Nat → β) (b0 : β) :
    (List.range n).foldl f b0 = n.fold (fun i _ b => f b i) b0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Nat.fold_succ]; rfl

theorem array_range_eq_fold {β : Type u} (n : Nat) (f : β → Nat → β) (b0 : β) :
    (Array.range n).foldl f b0 = n.fold (fun i _ b => f b i) b0 := by
  rw [← Array.foldl_toList, Array.toList_range, list_range_eq_fold]

theorem uint32_toInt64_bounded (x : UInt32) :
    (-4294967296 : Int) ≤ x.toUInt64.toInt64.toInt ∧ x.toUInt64.toInt64.toInt ≤ 4294967296 := by
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  have hto : x.toUInt64.toInt64.toInt = (x.toNat : Int) := by
    have h1 : x.toUInt64.toInt64.toInt = x.toUInt64.toBitVec.toInt := rfl
    have h2 : x.toUInt64.toBitVec.toNat = x.toNat := by
      show x.toUInt64.toNat = x.toNat
      rw [UInt32.toNat_toUInt64]
    rw [h1, BitVec.toInt, h2]
    have hlt : 2 * x.toNat < 2 ^ 64 := by omega
    simp [hlt]
  rw [hto]; omega

theorem uint16_toInt64_bounded (x : UInt16) :
    (-4294967296 : Int) ≤ x.toUInt64.toInt64.toInt ∧ x.toUInt64.toInt64.toInt ≤ 4294967296 := by
  have hx : x.toNat < 65536 := x.toBitVec.isLt
  have hto : x.toUInt64.toInt64.toInt = (x.toNat : Int) := by
    have h1 : x.toUInt64.toInt64.toInt = x.toUInt64.toBitVec.toInt := rfl
    have h2 : x.toUInt64.toBitVec.toNat = x.toNat := by
      show x.toUInt64.toNat = x.toNat
      rw [UInt16.toNat_toUInt64]
    rw [h1, BitVec.toInt, h2]
    have hlt : 2 * x.toNat < 2 ^ 64 := by omega
    simp [hlt]
  rw [hto]; omega

theorem uint8_toInt64_bounded (x : UInt8) :
    (-4294967296 : Int) ≤ x.toUInt64.toInt64.toInt ∧ x.toUInt64.toInt64.toInt ≤ 4294967296 := by
  have hx : x.toNat < 256 := x.toBitVec.isLt
  have hto : x.toUInt64.toInt64.toInt = (x.toNat : Int) := by
    have h1 : x.toUInt64.toInt64.toInt = x.toUInt64.toBitVec.toInt := rfl
    have h2 : x.toUInt64.toBitVec.toNat = x.toNat := by
      show x.toUInt64.toNat = x.toNat
      rw [UInt8.toNat_toUInt64]
    rw [h1, BitVec.toInt, h2]
    have hlt : 2 * x.toNat < 2 ^ 64 := by omega
    simp [hlt]
  rw [hto]; omega

theorem pickMaxI64_gt (x b : Int64) : (if x > b then x else b) = pickMaxI64 x b := rfl
theorem pickMaxI64_lt_swap (x b : Int64) : (if x < b then b else x) = pickMaxI64 x b := by
  unfold pickMaxI64
  have h1 : (x < b) ↔ (x.toInt < b.toInt) := Int64.lt_iff_toInt_lt
  have h2 : (b < x) ↔ (b.toInt < x.toInt) := Int64.lt_iff_toInt_lt
  by_cases ha : x < b <;> by_cases hb : b < x
  · have := h1.mp ha; have := h2.mp hb; omega
  · simp [ha, hb]
  · simp [ha, hb]
  · have hna : ¬ x.toInt < b.toInt := fun hc => ha (h1.mpr hc)
    have hnb : ¬ b.toInt < x.toInt := fun hc => hb (h2.mpr hc)
    have heq : x = b := Int64.toInt_inj.mp (by omega)
    subst heq; simp

theorem pickMaxI64_ge (x b : Int64) : (if x ≥ b then x else b) = pickMaxI64 x b := by
  unfold pickMaxI64
  have h1 : (b ≤ x) ↔ (b.toInt ≤ x.toInt) := Int64.le_iff_toInt_le
  have h2 : (b < x) ↔ (b.toInt < x.toInt) := Int64.lt_iff_toInt_lt
  by_cases ha : b ≤ x <;> by_cases hb : b < x
  · simp [GE.ge, ha, hb]
  · have hle := h1.mp ha
    have hnlt : ¬ b.toInt < x.toInt := fun hc => hb (h2.mpr hc)
    have heq : x = b := Int64.toInt_inj.mp (by omega)
    subst heq; simp
  · have := h2.mp hb; have : ¬ b.toInt ≤ x.toInt := fun hc => ha (h1.mpr hc); omega
  · simp [GE.ge, ha, hb]

theorem pickMaxI64_le (x b : Int64) : (if b ≤ x then x else b) = pickMaxI64 x b :=
  pickMaxI64_ge x b

theorem pickMaxI64_le_swap (x b : Int64) : (if x ≤ b then b else x) = pickMaxI64 x b := by
  unfold pickMaxI64
  have h1 : (x ≤ b) ↔ (x.toInt ≤ b.toInt) := Int64.le_iff_toInt_le
  have h2 : (b < x) ↔ (b.toInt < x.toInt) := Int64.lt_iff_toInt_lt
  by_cases ha : x ≤ b <;> by_cases hb : b < x
  · have := h1.mp ha; have := h2.mp hb; omega
  · simp [ha, hb]
  · simp [ha, hb]
  · have : ¬ x.toInt ≤ b.toInt := fun hc => ha (h1.mpr hc)
    have : ¬ b.toInt < x.toInt := fun hc => hb (h2.mpr hc)
    omega

theorem pickMaxInt_gt (x b : Int) : (if x > b then x else b) = pickMaxInt x b := rfl
theorem pickMaxInt_lt_swap (x b : Int) : (if x < b then b else x) = pickMaxInt x b := by
  unfold pickMaxInt; by_cases h1 : x < b <;> by_cases h2 : b < x <;> simp_all <;> omega
theorem pickMaxInt_ge (x b : Int) : (if x ≥ b then x else b) = pickMaxInt x b := by
  unfold pickMaxInt; by_cases h1 : b ≤ x <;> by_cases h2 : b < x <;> simp_all [GE.ge] <;> omega
theorem pickMaxInt_le (x b : Int) : (if b ≤ x then x else b) = pickMaxInt x b :=
  pickMaxInt_ge x b
theorem pickMaxInt_le_swap (x b : Int) : (if x ≤ b then b else x) = pickMaxInt x b := by
  unfold pickMaxInt; by_cases h1 : x ≤ b <;> by_cases h2 : b < x <;> simp_all <;> omega
theorem pickMaxInt_max (x b : Int) : max x b = pickMaxInt x b := by
  simp only [Int.max_def]; exact pickMaxInt_le_swap x b
theorem pickMaxInt_max_swap (x b : Int) : max b x = pickMaxInt x b := by
  simp only [Int.max_def]; exact pickMaxInt_le x b

theorem pickMinInt_gt (x b : Int) : (if b > x then x else b) = pickMinInt x b := rfl
theorem pickMinInt_gt_swap (x b : Int) : (if x > b then b else x) = pickMinInt x b := by
  unfold pickMinInt; by_cases h1 : b < x <;> by_cases h2 : x < b <;> simp_all [GT.gt] <;> omega
theorem pickMinInt_le (x b : Int) : (if x ≤ b then x else b) = pickMinInt x b := by
  unfold pickMinInt; by_cases h1 : x ≤ b <;> by_cases h2 : x < b <;> simp_all <;> omega
theorem pickMinInt_ge_swap (x b : Int) : (if x ≥ b then b else x) = pickMinInt x b := by
  unfold pickMinInt; by_cases h1 : b ≤ x <;> by_cases h2 : x < b <;> simp_all [GE.ge] <;> omega
theorem pickMinInt_min (x b : Int) : min x b = pickMinInt x b := by
  simp only [Int.min_def]; exact pickMinInt_le x b
theorem pickMinInt_min_swap (x b : Int) : min b x = pickMinInt x b := by
  simp only [Int.min_def]; exact pickMinInt_ge_swap x b

/-- End-to-end bounded `Int64` worker-to-Kadane bridge (zero pre-scan). -/
theorem worker_to_bounded_max_i64 (n : Nat) (elem : (k : Nat) → k < n → Int64)
    (worker : Nat → Int64 → Int64 → Int64) (pick : Int64 → Int64 → Int64)
    (hpick : ∀ x b, pick x b = pickMaxI64 x b)
    (hstep : ∀ j s b, worker j s b =
      if h : j < n then worker (j + 1) (s + elem j h) (pick (s + elem j h) b) else b)
    (hbnd : ∀ k (hk : k < n), (-4294967296 : Int) ≤ (elem k hk).toInt ∧ (elem k hk).toInt ≤ 4294967296)
    (b0 : Int64) (outerStep : (i : Nat) → i < n → Int64 → Int64)
    (houter : ∀ i hi b, outerStep i hi b = worker i 0 b) :
    n.fold outerStep b0 = fastBoundedMaxI64 n elem b0 := by
  have hw := worker_max_i64_eq n elem worker pick hpick hstep
  have hfold : n.fold outerStep b0 = slowMaxI64 n elem b0 := by
    unfold slowMaxI64
    congr 1
    funext i hi b
    rw [houter i hi b, hw i 0 b (Nat.le_of_lt hi)]
  rw [hfold]
  exact slowMaxI64_eq_fastBoundedMaxI64 n elem b0 hbnd

/-- End-to-end general `Int64` worker-to-Kadane bridge (1-pass `absSumFitsI64` precheck). -/
theorem worker_to_general_max_i64 (n : Nat) (elem : (k : Nat) → k < n → Int64)
    (worker : Nat → Int64 → Int64 → Int64) (pick : Int64 → Int64 → Int64)
    (hpick : ∀ x b, pick x b = pickMaxI64 x b)
    (hstep : ∀ j s b, worker j s b =
      if h : j < n then worker (j + 1) (s + elem j h) (pick (s + elem j h) b) else b)
    (b0 : Int64) (outerStep : (i : Nat) → i < n → Int64 → Int64)
    (houter : ∀ i hi b, outerStep i hi b = worker i 0 b) :
    n.fold outerStep b0 = fastGeneralMaxI64 n elem b0 := by
  have hw := worker_max_i64_eq n elem worker pick hpick hstep
  have hfold : n.fold outerStep b0 = slowMaxI64 n elem b0 := by
    unfold slowMaxI64
    congr 1
    funext i hi b
    rw [houter i hi b, hw i 0 b (Nat.le_of_lt hi)]
  rw [hfold]
  exact slowMaxI64_eq_fastGeneralMaxI64 n elem b0

def kadaneMaxIntDep (n : Nat) (elem : (k : Nat) → k < n → Int) (b0 : Int) : Int :=
  (n.fold (fun j hj (p : Int × Int) =>
    (pickMaxInt p.1 0 + elem j hj, pickMaxInt (pickMaxInt p.1 0 + elem j hj) p.2)) (0, b0)).2

def kadaneMinIntDep (n : Nat) (elem : (k : Nat) → k < n → Int) (b0 : Int) : Int :=
  (n.fold (fun j hj (p : Int × Int) =>
    (pickMinInt p.1 0 + elem j hj, pickMinInt (pickMinInt p.1 0 + elem j hj) p.2)) (0, b0)).2

theorem worker_to_max_int (n : Nat) (elem : (k : Nat) → k < n → Int)
    (worker : Nat → Int → Int → Int) (pick : Int → Int → Int)
    (hpick : ∀ x b, pick x b = pickMaxInt x b)
    (hstep : ∀ j s b, worker j s b =
      if h : j < n then worker (j + 1) (s + elem j h) (pick (s + elem j h) b) else b)
    (b0 : Int) (outerStep : (i : Nat) → i < n → Int → Int)
    (houter : ∀ i hi b, outerStep i hi b = worker i 0 b) :
    n.fold outerStep b0 = kadaneMaxIntDep n elem b0 := by
  let v : Nat → Int := fun k => if hk : k < n then elem k hk else 0
  have hstepV : ∀ j s b, worker j s b = if j < n then worker (j + 1) (s + v j) (pick (s + v j) b) else b := by
    intro j s b
    rw [hstep j s b]
    by_cases hj : j < n
    · simp only [hj, ↓reduceDIte, ↓reduceIte, v]
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
  have hw := worker_max_int_eq n v worker pick hpick hstepV
  have hfold : n.fold outerStep b0 = slowMaxInt n v b0 := by
    unfold slowMaxInt
    congr 1
    funext i hi b
    rw [houter i hi b, hw i 0 b (Nat.le_of_lt hi)]
  have hdep : kadaneMaxInt n v b0 = kadaneMaxIntDep n elem b0 := by
    unfold kadaneMaxInt kadanePairInt kadaneMaxIntDep
    have hpre : ∀ (k : Nat) (hk : k ≤ n),
        k.fold (fun j _ (p : Int × Int) => (pickMaxInt p.1 0 + v j, pickMaxInt (pickMaxInt p.1 0 + v j) p.2)) (0, b0) =
        k.fold (fun j hj (p : Int × Int) =>
          (pickMaxInt p.1 0 + elem j (Nat.lt_of_lt_of_le hj hk),
           pickMaxInt (pickMaxInt p.1 0 + elem j (Nat.lt_of_lt_of_le hj hk)) p.2)) (0, b0) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.fold_succ, Nat.fold_succ, ih (Nat.le_of_succ_le hk)]
        have hlt : k < n := by omega
        have hv : v k = elem k hlt := by simp [v, hlt]
        rw [hv]
    rw [hpre n (Nat.le_refl n)]
  rw [hfold, slowMaxInt_eq_kadaneMaxInt, hdep]

theorem worker_to_min_int (n : Nat) (elem : (k : Nat) → k < n → Int)
    (worker : Nat → Int → Int → Int) (pick : Int → Int → Int)
    (hpick : ∀ x b, pick x b = pickMinInt x b)
    (hstep : ∀ j s b, worker j s b =
      if h : j < n then worker (j + 1) (s + elem j h) (pick (s + elem j h) b) else b)
    (b0 : Int) (outerStep : (i : Nat) → i < n → Int → Int)
    (houter : ∀ i hi b, outerStep i hi b = worker i 0 b) :
    n.fold outerStep b0 = kadaneMinIntDep n elem b0 := by
  let v : Nat → Int := fun k => if hk : k < n then elem k hk else 0
  have hstepV : ∀ j s b, worker j s b = if j < n then worker (j + 1) (s + v j) (pick (s + v j) b) else b := by
    intro j s b
    rw [hstep j s b]
    by_cases hj : j < n
    · simp only [hj, ↓reduceDIte, ↓reduceIte, v]
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
  have hw := worker_min_int_eq n v worker pick hpick hstepV
  have hfold : n.fold outerStep b0 = slowMinInt n v b0 := by
    unfold slowMinInt
    congr 1
    funext i hi b
    rw [houter i hi b, hw i 0 b (Nat.le_of_lt hi)]
  have hdep : kadaneMinInt n v b0 = kadaneMinIntDep n elem b0 := by
    unfold kadaneMinInt kadaneMinIntDep
    have hpre : ∀ (k : Nat) (hk : k ≤ n),
        k.fold (fun j _ (p : Int × Int) => (pickMinInt p.1 0 + v j, pickMinInt (pickMinInt p.1 0 + v j) p.2)) (0, b0) =
        k.fold (fun j hj (p : Int × Int) =>
          (pickMinInt p.1 0 + elem j (Nat.lt_of_lt_of_le hj hk),
           pickMinInt (pickMinInt p.1 0 + elem j (Nat.lt_of_lt_of_le hj hk)) p.2)) (0, b0) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.fold_succ, Nat.fold_succ, ih (Nat.le_of_succ_le hk)]
        have hlt : k < n := by omega
        have hv : v k = elem k hlt := by simp [v, hlt]
        rw [hv]
    rw [hpre n (Nat.le_refl n)]
  rw [hfold, slowMinInt_eq_kadaneMinInt, hdep]

/-- Nested non-recursive `Nat.fold` bridges (`i` outer `0..n`, `d` inner `0..n-i`). -/
theorem nested_to_bounded_max_i64 (n : Nat) (elem : (k : Nat) → k < n → Int64)
    (pick : Int64 → Int64 → Int64) (hpick : ∀ x b, pick x b = pickMaxI64 x b)
    (hbnd : ∀ k (hk : k < n), (-4294967296 : Int) ≤ (elem k hk).toInt ∧ (elem k hk).toInt ≤ 4294967296)
    (b0 : Int64) (outerStep : (i : Nat) → i < n → Int64 → Int64)
    (houter : ∀ i (hi : i < n) b,
      outerStep i hi b =
        ((n - i).fold (fun d (hd : d < n - i) (p : Int64 × Int64) =>
          let x := elem (i + d) (by omega)
          (p.1 + x, pick (p.1 + x) p.2)) (0, b)).2) :
    n.fold outerStep b0 = fastBoundedMaxI64 n elem b0 := by
  have hfold : n.fold outerStep b0 = slowMaxI64 n elem b0 := by
    unfold slowMaxI64 suffPairI64
    congr 1
    funext i hi b
    rw [houter i hi b]
    congr 1; congr 1
    funext d hd p
    dsimp only
    rw [hpick]
  rw [hfold]
  exact slowMaxI64_eq_fastBoundedMaxI64 n elem b0 hbnd

theorem nested_to_general_max_i64 (n : Nat) (elem : (k : Nat) → k < n → Int64)
    (pick : Int64 → Int64 → Int64) (hpick : ∀ x b, pick x b = pickMaxI64 x b)
    (b0 : Int64) (outerStep : (i : Nat) → i < n → Int64 → Int64)
    (houter : ∀ i (hi : i < n) b,
      outerStep i hi b =
        ((n - i).fold (fun d (hd : d < n - i) (p : Int64 × Int64) =>
          let x := elem (i + d) (by omega)
          (p.1 + x, pick (p.1 + x) p.2)) (0, b)).2) :
    n.fold outerStep b0 = fastGeneralMaxI64 n elem b0 := by
  have hfold : n.fold outerStep b0 = slowMaxI64 n elem b0 := by
    unfold slowMaxI64 suffPairI64
    congr 1
    funext i hi b
    rw [houter i hi b]
    congr 1; congr 1
    funext d hd p
    dsimp only
    rw [hpick]
  rw [hfold]
  exact slowMaxI64_eq_fastGeneralMaxI64 n elem b0

theorem nested_to_max_int (n : Nat) (elem : (k : Nat) → k < n → Int)
    (pick : Int → Int → Int) (hpick : ∀ x b, pick x b = pickMaxInt x b)
    (b0 : Int) (outerStep : (i : Nat) → i < n → Int → Int)
    (houter : ∀ i (hi : i < n) b,
      outerStep i hi b =
        ((n - i).fold (fun d (hd : d < n - i) (p : Int × Int) =>
          let x := elem (i + d) (by omega)
          (p.1 + x, pick (p.1 + x) p.2)) (0, b)).2) :
    n.fold outerStep b0 = kadaneMaxIntDep n elem b0 := by
  let v : Nat → Int := fun k => if hk : k < n then elem k hk else 0
  have hfold : n.fold outerStep b0 = slowMaxInt n v b0 := by
    unfold slowMaxInt suffPairInt
    congr 1
    funext i hi b
    rw [houter i hi b]
    have hinner : ∀ (m : Nat) (hm : i + m ≤ n),
        m.fold (fun d (hd : d < m) (p : Int × Int) =>
          let x := elem (i + d) (by omega)
          (p.1 + x, pick (p.1 + x) p.2)) (0, b) =
        m.fold (fun d _ (p : Int × Int) =>
          (p.1 + v (i + d), pickMaxInt (p.1 + v (i + d)) p.2)) (0, b) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Nat.fold_succ, Nat.fold_succ, ih (by omega)]
        dsimp only
        have hlt : i + m < n := by omega
        have hv : v (i + m) = elem (i + m) hlt := by simp [v, hlt]
        rw [hv, hpick]
    rw [hinner (n - i) (by omega)]
  have hdep : kadaneMaxInt n v b0 = kadaneMaxIntDep n elem b0 := by
    unfold kadaneMaxInt kadanePairInt kadaneMaxIntDep
    have hpre : ∀ (k : Nat) (hk : k ≤ n),
        k.fold (fun j _ (p : Int × Int) => (pickMaxInt p.1 0 + v j, pickMaxInt (pickMaxInt p.1 0 + v j) p.2)) (0, b0) =
        k.fold (fun j hj (p : Int × Int) =>
          (pickMaxInt p.1 0 + elem j (Nat.lt_of_lt_of_le hj hk),
           pickMaxInt (pickMaxInt p.1 0 + elem j (Nat.lt_of_lt_of_le hj hk)) p.2)) (0, b0) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.fold_succ, Nat.fold_succ, ih (Nat.le_of_succ_le hk)]
        have hlt : k < n := by omega
        have hv : v k = elem k hlt := by simp [v, hlt]
        rw [hv]
    rw [hpre n (Nat.le_refl n)]
  rw [hfold, slowMaxInt_eq_kadaneMaxInt, hdep]

end LeanNative.Driver.SegmentLaws
