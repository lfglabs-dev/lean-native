import LeanNative.Dataflow.DomainPrune
import LeanNative.Proofs.Dataflow.ScheduleSoundness

/-!
# Soundness of Monotone & Involutive Domain-Bound Pruning (`DomainPruneSoundness`)

Pure-kernel proofs (`0 sorry`, `0 bv_decide`, `0 native_decide`) establishing:
1. **`O(n) → O(log n)` Monotone Threshold Bisection & Filter-Count Elimination**:
   - `bisectFirstTrue_eq_linearFirstTrue`: under `MonotoneBoolOn lo hi p` (`lo ≤ hi`), binary
     search returns the exact least `true` index `linearFirstTrue lo hi p`.
   - `monotoneCountTrue_eq_linearCountTrue`: `hi - bisectFirstTrue lo hi p = linearCountTrue lo hi p`.
   - `bisectFirstTrueCosted_fst` & `bisectFirstTrueCosted_probes_le`: exact projection equivalence
     and logarithmic probe upper bound `(bisectFirstTrueCosted lo hi p).2 ≤ Nat.log2 (hi - lo) + 1`
     for `lo < hi`.
2. **`O(n) → O(√n)` Involutive Divisor-Pair Domain Folding**:
   - `divisorFoldSqrt_eq_divisorFoldLinear`: over any `CommMonoidLaw op e`, `f : Nat → α`, and `n`,
     the `O(√n)` involutive paired loop equals the full `O(n)` trial-division fold.
   - `sigma1Sqrt_sound`, `sigma0Sqrt_sound`, and load-bearing `CertifiedGate` theorem
     `checkedDivisorSchedule_raw_sound`.
3. Three two-sided `FALSE_GOAL` refutations (`by decide`) falsifying non-monotone bisection,
   omitted `d == n / d` square fixed-point guards, and non-commutative paired divisor folding.
-/

namespace LeanNative.Dataflow

/-! ## 1. `O(n) → O(log n)` Monotone Threshold Bisection & Tail-Count Soundness -/

theorem monotoneBoolOn_sub {lo hi lo' hi' : Nat} {p : Nat → Bool}
    (hmono : MonotoneBoolOn lo hi p) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    MonotoneBoolOn lo' hi' p :=
  fun i j hi1 hij hj2 hp => hmono i j (Nat.le_trans hlo hi1) hij (Nat.lt_of_lt_of_le hj2 hhi) hp

private theorem linearFirstTrueAux_spec (p : Nat → Bool) :
    ∀ (fuel lo hi : Nat), lo ≤ hi → hi - lo ≤ fuel →
      let t := linearFirstTrueAux fuel lo hi p
      lo ≤ t ∧ t ≤ hi ∧ (∀ i, lo ≤ i → i < t → p i = false) ∧ (t < hi → p t = true)
  | 0, lo, hi, hle, hfuel => by
    have heq : lo = hi := by omega
    subst heq
    dsimp only [linearFirstTrueAux]
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h1 h2 => absurd h2 (by omega),
      fun h => absurd h (Nat.lt_irrefl _)⟩
  | fuel + 1, lo, hi, hle, hfuel => by
    dsimp only [linearFirstTrueAux]
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt]
      cases hp : p lo
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ :=
          linearFirstTrueAux_spec p fuel (lo + 1) hi (by omega) (by omega)
        refine ⟨by omega, h2, fun i hloi hit => ?_, h4⟩
        by_cases heq : i = lo
        · subst heq; exact hp
        · exact h3 i (by omega) hit
      · simp only [↓reduceIte]
        exact ⟨Nat.le_refl lo, by omega, fun _ h1 h2 => absurd h2 (by omega), fun _ => hp⟩
    · rw [ite_eq_right hlt]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h1 h2 => absurd h2 (by omega),
        fun h => absurd h (Nat.lt_irrefl _)⟩

theorem linearFirstTrue_spec (lo hi : Nat) (p : Nat → Bool) (hle : lo ≤ hi) :
    let t := linearFirstTrue lo hi p
    lo ≤ t ∧ t ≤ hi ∧ (∀ i, lo ≤ i → i < t → p i = false) ∧ (t < hi → p t = true) :=
  linearFirstTrueAux_spec p (hi - lo) lo hi hle (Nat.le_refl _)

theorem eq_linearFirstTrue_of_split {lo hi t : Nat} {p : Nat → Bool}
    (hlo : lo ≤ t) (hhi : t ≤ hi)
    (hfalse : ∀ i, lo ≤ i → i < t → p i = false)
    (htrue : t < hi → p t = true) :
    t = linearFirstTrue lo hi p := by
  obtain ⟨l1, l2, lfalse, ltrue⟩ := linearFirstTrue_spec lo hi p (Nat.le_trans hlo hhi)
  by_cases hlt : t < linearFirstTrue lo hi p
  · have ht := htrue (Nat.lt_of_lt_of_le hlt l2)
    have hf := lfalse t hlo hlt
    rw [ht] at hf; cases hf
  · by_cases hgt : linearFirstTrue lo hi p < t
    · have ht := ltrue (Nat.lt_of_lt_of_le hgt hhi)
      have hf := hfalse (linearFirstTrue lo hi p) l1 hgt
      rw [ht] at hf; cases hf
    · omega

private theorem bisectFirstTrueAux_spec (p : Nat → Bool) :
    ∀ (fuel lo hi : Nat), lo ≤ hi → hi - lo ≤ fuel → MonotoneBoolOn lo hi p →
      let t := bisectFirstTrueAux fuel lo hi p
      lo ≤ t ∧ t ≤ hi ∧ (∀ i, lo ≤ i → i < t → p i = false) ∧ (t < hi → p t = true)
  | 0, lo, hi, hle, hfuel, _ => by
    have heq : lo = hi := by omega
    subst heq
    dsimp only [bisectFirstTrueAux]
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h1 h2 => absurd h2 (by omega),
      fun h => absurd h (Nat.lt_irrefl _)⟩
  | fuel + 1, lo, hi, hle, hfuel, hmono => by
    dsimp only [bisectFirstTrueAux]
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt]
      have hmid_lo : lo ≤ lo + (hi - lo) / 2 := by omega
      have hmid_hi : lo + (hi - lo) / 2 < hi := by omega
      cases hpm : p (lo + (hi - lo) / 2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub := monotoneBoolOn_sub hmono
          (show lo ≤ lo + (hi - lo) / 2 + 1 by omega) (Nat.le_refl hi)
        obtain ⟨b1, b2, bfalse, btrue⟩ :=
          bisectFirstTrueAux_spec p fuel (lo + (hi - lo) / 2 + 1) hi (by omega) (by omega) hsub
        refine ⟨by omega, b2, fun i hloi hit => ?_, btrue⟩
        by_cases him : i ≤ lo + (hi - lo) / 2
        · cases hpi : p i
          · rfl
          · have := hmono i (lo + (hi - lo) / 2) hloi him hmid_hi hpi
            rw [hpm] at this; cases this
        · exact bfalse i (by omega) hit
      · simp only [↓reduceIte]
        have hsub := monotoneBoolOn_sub hmono (Nat.le_refl lo) (Nat.le_of_lt hmid_hi)
        obtain ⟨b1, b2, bfalse, btrue⟩ :=
          bisectFirstTrueAux_spec p fuel lo (lo + (hi - lo) / 2) hmid_lo (by omega) hsub
        refine ⟨b1, by omega, bfalse, fun _ => ?_⟩
        by_cases hbm : bisectFirstTrueAux fuel lo (lo + (hi - lo) / 2) p < lo + (hi - lo) / 2
        · exact btrue hbm
        · have heq : bisectFirstTrueAux fuel lo (lo + (hi - lo) / 2) p = lo + (hi - lo) / 2 := by
            omega
          rw [heq]; exact hpm
    · rw [ite_eq_right hlt]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ h1 h2 => absurd h2 (by omega),
        fun h => absurd h (Nat.lt_irrefl _)⟩

/-- **`O(n) → O(log n)` Monotone Threshold Bisection Theorem**:
Under `MonotoneBoolOn lo hi p` (`lo ≤ hi`), `bisectFirstTrue` returns the exact least `true` index
found by sequential `linearFirstTrue`. -/
theorem bisectFirstTrue_eq_linearFirstTrue (lo hi : Nat) (p : Nat → Bool)
    (hle : lo ≤ hi) (hmono : MonotoneBoolOn lo hi p) :
    bisectFirstTrue lo hi p = linearFirstTrue lo hi p := by
  unfold bisectFirstTrue
  obtain ⟨b1, b2, b3, b4⟩ := bisectFirstTrueAux_spec p (hi - lo) lo hi hle (Nat.le_refl _) hmono
  exact eq_linearFirstTrue_of_split b1 b2 b3 b4

private theorem linearCountTrueAux_allTrue (p : Nat → Bool) :
    ∀ (fuel lo hi : Nat), lo ≤ hi → hi - lo ≤ fuel →
      (∀ i, lo ≤ i → i < hi → p i = true) →
      linearCountTrueAux fuel lo hi p = hi - lo
  | 0, lo, hi, hle, hfuel, _ => by dsimp [linearCountTrueAux]; omega
  | fuel + 1, lo, hi, hle, hfuel, hall => by
    dsimp only [linearCountTrueAux]
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt, hall lo (Nat.le_refl lo) hlt]
      simp only [↓reduceIte]
      rw [linearCountTrueAux_allTrue p fuel (lo + 1) hi (by omega) (by omega)
        (fun i h1 h2 => hall i (by omega) h2)]
      omega
    · rw [ite_eq_right hlt]; omega

private theorem linearCountTrueAux_eq_sub (p : Nat → Bool) :
    ∀ (fuel lo hi : Nat), lo ≤ hi → hi - lo ≤ fuel → MonotoneBoolOn lo hi p →
      hi - linearFirstTrueAux fuel lo hi p = linearCountTrueAux fuel lo hi p
  | 0, lo, hi, hle, hfuel, _ => by dsimp [linearFirstTrueAux, linearCountTrueAux]; omega
  | fuel + 1, lo, hi, hle, hfuel, hmono => by
    dsimp only [linearFirstTrueAux, linearCountTrueAux]
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      cases hplo : p lo
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact linearCountTrueAux_eq_sub p fuel (lo + 1) hi (by omega) (by omega)
          (monotoneBoolOn_sub hmono (by omega) (Nat.le_refl hi))
      · simp only [↓reduceIte]
        rw [linearCountTrueAux_allTrue p fuel (lo + 1) hi (by omega) (by omega)
          (fun i h1 h2 => hmono lo i (Nat.le_refl lo) (by omega) h2 hplo)]
        omega
    · rw [ite_eq_right hlt, ite_eq_right hlt]; omega

/-- **`O(n) → O(log n)` Monotone Filter-Count Theorem**:
Under `MonotoneBoolOn lo hi p` (`lo ≤ hi`), `monotoneCountTrue lo hi p` computes the exact linear
filter count `linearCountTrue lo hi p` in `O(log(hi - lo))` probes. -/
theorem monotoneCountTrue_eq_linearCountTrue (lo hi : Nat) (p : Nat → Bool)
    (hle : lo ≤ hi) (hmono : MonotoneBoolOn lo hi p) :
    monotoneCountTrue lo hi p = linearCountTrue lo hi p := by
  unfold monotoneCountTrue linearCountTrue
  rw [bisectFirstTrue_eq_linearFirstTrue lo hi p hle hmono]
  unfold linearFirstTrue
  exact linearCountTrueAux_eq_sub p (hi - lo) lo hi hle (Nat.le_refl _) hmono

private theorem bisectFirstTrueCostedAux_fst (p : Nat → Bool) :
    ∀ (fuel lo hi : Nat),
      (bisectFirstTrueCostedAux fuel lo hi p).1 = bisectFirstTrueAux fuel lo hi p
  | 0, _, _ => rfl
  | fuel + 1, lo, hi => by
    dsimp only [bisectFirstTrueCostedAux, bisectFirstTrueAux]
    split
    · split
      · exact bisectFirstTrueCostedAux_fst p fuel lo (lo + (hi - lo) / 2)
      · exact bisectFirstTrueCostedAux_fst p fuel (lo + (hi - lo) / 2 + 1) hi
    · rfl

/-- Costed `bisectFirstTrueCosted` returns the exact threshold `bisectFirstTrue`. -/
theorem bisectFirstTrueCosted_fst (lo hi : Nat) (p : Nat → Bool) :
    (bisectFirstTrueCosted lo hi p).1 = bisectFirstTrue lo hi p :=
  bisectFirstTrueCostedAux_fst p (hi - lo) lo hi

private theorem bisectFirstTrueCostedAux_probes_le (p : Nat → Bool) :
    ∀ (fuel lo hi : Nat), lo < hi →
      (bisectFirstTrueCostedAux fuel lo hi p).2 ≤ Nat.log2 (hi - lo) + 1
  | 0, _, _, _ => by dsimp [bisectFirstTrueCostedAux]; omega
  | fuel + 1, lo, hi, hlt => by
    dsimp only [bisectFirstTrueCostedAux]
    rw [ite_eq_left hlt]
    by_cases hlen1 : hi - lo = 1
    · have hmid_eq : lo + (hi - lo) / 2 = lo := by omega
      have hmid1_eq : lo + (hi - lo) / 2 + 1 = hi := by omega
      cases p (lo + (hi - lo) / 2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hmid1_eq]
        cases fuel <;> simp [bisectFirstTrueCostedAux]
      · simp only [↓reduceIte]
        rw [hmid_eq]
        cases fuel <;> simp [bisectFirstTrueCostedAux]
    · have hlen2 : 2 ≤ hi - lo := by omega
      have hlog_step : ∀ half : Nat, 0 < half → half ≤ (hi - lo) / 2 →
          Nat.log2 half + 1 ≤ Nat.log2 (hi - lo) := by
        intro half hpos hle_half
        have h2half : 2 * half ≤ hi - lo := by omega
        have hlog1 : Nat.log2 (2 * half) ≤ Nat.log2 (hi - lo) :=
          (Nat.le_log2 (by omega)).mpr
            (Nat.le_trans ((Nat.le_log2 (by omega)).mp (Nat.le_refl _)) h2half)
        have hlog2 : Nat.log2 (2 * half) = Nat.log2 half + 1 :=
          Nat.log2_two_mul (by omega)
        omega
      cases p (lo + (hi - lo) / 2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlt_r : lo + (hi - lo) / 2 + 1 < hi
        · have ih := bisectFirstTrueCostedAux_probes_le p fuel (lo + (hi - lo) / 2 + 1) hi hlt_r
          have hstep := hlog_step (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (by omega)
          omega
        · have heq : lo + (hi - lo) / 2 + 1 = hi := by omega
          rw [heq]
          have h0 : (bisectFirstTrueCostedAux fuel hi hi p).2 = 0 := by
            cases fuel <;> simp [bisectFirstTrueCostedAux]
          rw [h0]; omega
      · simp only [↓reduceIte]
        have ih := bisectFirstTrueCostedAux_probes_le p fuel lo (lo + (hi - lo) / 2) (by omega)
        have hdiff : lo + (hi - lo) / 2 - lo = (hi - lo) / 2 := by omega
        rw [hdiff] at ih
        have hstep := hlog_step ((hi - lo) / 2) (by omega) (Nat.le_refl _)
        omega

/-- Logarithmic probe-count bound: `bisectFirstTrueCosted` makes at most `⌊log₂(hi - lo)⌋ + 1`
predicate evaluations on any non-empty range `lo < hi`. -/
theorem bisectFirstTrueCosted_probes_le (lo hi : Nat) (p : Nat → Bool) (hlt : lo < hi) :
    (bisectFirstTrueCosted lo hi p).2 ≤ Nat.log2 (hi - lo) + 1 :=
  bisectFirstTrueCostedAux_probes_le p (hi - lo) lo hi hlt

private theorem range'_filter_allFalse (p : Nat → Bool) :
    ∀ (len start : Nat), (∀ i, start ≤ i → i < start + len → p i = false) →
      (List.range' start len).filter p = []
  | 0, _, _ => rfl
  | len + 1, start, hfalse => by
    dsimp only [List.range', List.filter]
    rw [hfalse start (Nat.le_refl _) (by omega)]
    exact range'_filter_allFalse p len (start + 1) (fun i h1 h2 => hfalse i (by omega) (by omega))

private theorem range'_filter_allTrue (p : Nat → Bool) :
    ∀ (len start : Nat), (∀ i, start ≤ i → i < start + len → p i = true) →
      (List.range' start len).filter p = List.range' start len
  | 0, _, _ => rfl
  | len + 1, start, htrue => by
    dsimp only [List.range', List.filter]
    rw [htrue start (Nat.le_refl _) (by omega)]
    exact congrArg (start :: ·)
      (range'_filter_allTrue p len (start + 1) (fun i h1 h2 => htrue i (by omega) (by omega)))

/-- Under `MonotoneBoolOn lo hi p` (`lo ≤ hi`), filtering `[lo, hi)` by `p` equals the contiguous
unfiltered suffix `[bisectFirstTrue lo hi p, hi)`. -/
theorem range'_filter_eq_of_monotone (lo hi : Nat) (p : Nat → Bool)
    (hle : lo ≤ hi) (hmono : MonotoneBoolOn lo hi p) :
    (List.range' lo (hi - lo)).filter p =
      List.range' (bisectFirstTrue lo hi p) (hi - bisectFirstTrue lo hi p) := by
  rw [bisectFirstTrue_eq_linearFirstTrue lo hi p hle hmono]
  obtain ⟨h1, h2, hfalse, htrue⟩ := linearFirstTrue_spec lo hi p hle
  let t := linearFirstTrue lo hi p
  change (List.range' lo (hi - lo)).filter p = List.range' t (hi - t)
  have hsplit : hi - lo = (t - lo) + (hi - t) := by omega
  have hstart : lo + 1 * (t - lo) = t := by omega
  rw [hsplit, ← List.range'_append, hstart, List.filter_append]
  have hpre : (List.range' lo (t - lo)).filter p = [] :=
    range'_filter_allFalse p (t - lo) lo (fun i ha hb => hfalse i ha (by omega))
  have hsuf : (List.range' t (hi - t)).filter p = List.range' t (hi - t) :=
    range'_filter_allTrue p (hi - t) t (fun i ha hb =>
      hmono t i h1 ha (by omega) (htrue (by omega)))
  rw [hpre, hsuf, List.nil_append]

/-- **`O(n)` Filter-Branch & Dead-Prefix Elimination for Arbitrary `Dataflow.ReduceOp` Streams**:
Under `MonotoneBoolOn lo hi p` (`lo ≤ hi`), `monotoneFilterMapReduce` equals `linearFilterMapReduce`
for EVERY `ReduceOp` (associativity/commutativity not required). -/
theorem monotoneFilterMapReduce_sound (lo hi : Nat) (p : Nat → Bool) (f : Nat → UInt64)
    (op : ReduceOp) (init : UInt64) (hle : lo ≤ hi) (hmono : MonotoneBoolOn lo hi p) :
    monotoneFilterMapReduce lo hi p f op init = linearFilterMapReduce lo hi p f op init := by
  unfold monotoneFilterMapReduce linearFilterMapReduce
  dsimp only
  rw [range'_filter_eq_of_monotone lo hi p hle hmono]

/-! ## 2. `O(n) → O(√n)` Involutive Divisor-Pair Domain Folding Soundness -/

section DivisorBijection

variable {α : Type} {op : α → α → α} {e : α}

private def divStep (op : α → α → α) (f : Nat → α) (n : Nat) (acc : α) (d : Nat) : α :=
  if n % d == 0 then op acc (f d) else acc

private theorem foldl_divStep_seed (law : MonoidLaw op e) (f : Nat → α) (n : Nat)
    (xs : List Nat) (z : α) :
    xs.foldl (divStep op f n) z = op z (xs.foldl (divStep op f n) e) := by
  induction xs generalizing z with
  | nil => exact (law.identity.2 z).symm
  | cons d ds ih =>
    simp only [List.foldl_cons, divStep]
    cases hdiv : n % d == 0
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih z
    · simp only [↓reduceIte]
      rw [law.identity.1 (f d), ih (op z (f d)), law.assoc, ← ih (f d)]

private theorem closedDivisorFold_empty (f : Nat → α) (n lo hi : Nat) (hgt : hi < lo) :
    closedDivisorFold op e f n lo hi = e := by
  unfold closedDivisorFold
  rw [ite_eq_right (by omega)]
  rfl

private theorem closedDivisorFold_singleton (law : MonoidLaw op e) (f : Nat → α) (n d : Nat) :
    closedDivisorFold op e f n d d = if n % d == 0 then f d else e := by
  unfold closedDivisorFold
  rw [ite_eq_left (Nat.le_refl d)]
  have hsub : d + 1 - d = 1 := by omega
  rw [hsub]
  dsimp only [List.range', List.foldl]
  cases h : n % d == 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]; exact law.identity.1 (f d)

private theorem closedDivisorFold_split (law : MonoidLaw op e) (f : Nat → α)
    (n lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid < hi) :
    closedDivisorFold op e f n lo hi =
      op (closedDivisorFold op e f n lo mid) (closedDivisorFold op e f n (mid + 1) hi) := by
  unfold closedDivisorFold
  rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left (by omega)]
  have hlen : hi + 1 - lo = (mid + 1 - lo) + (hi + 1 - (mid + 1)) := by omega
  have hstart : lo + (mid + 1 - lo) = mid + 1 := by omega
  change (List.range' lo (hi + 1 - lo)).foldl (divStep op f n) e =
    op ((List.range' lo (mid + 1 - lo)).foldl (divStep op f n) e)
       ((List.range' (mid + 1) (hi + 1 - (mid + 1))).foldl (divStep op f n) e)
  rw [hlen, ← List.range'_append, Nat.one_mul, hstart, List.foldl_append]
  exact foldl_divStep_seed law f n _ _

private theorem foldl_divStep_no_divisors (f : Nat → α) (n : Nat) :
    ∀ (xs : List Nat) (acc : α),
      (∀ m ∈ xs, n % m ≠ 0) →
      xs.foldl (divStep op f n) acc = acc
  | [], acc, _ => rfl
  | x :: xs, acc, hno => by
    simp only [List.foldl_cons, divStep]
    have hx : (n % x == 0) = false := beq_false_of_ne (hno x (.head _))
    rw [hx]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact foldl_divStep_no_divisors f n xs acc (fun m hm => hno m (.tail _ hm))

private theorem closedDivisorFold_no_divisors (f : Nat → α) (n lo hi : Nat)
    (hno : ∀ m, lo ≤ m → m ≤ hi → n % m ≠ 0) :
    closedDivisorFold op e f n lo hi = e := by
  unfold closedDivisorFold
  by_cases hle : lo ≤ hi
  · rw [ite_eq_left hle]
    apply foldl_divStep_no_divisors f n
    intro m hm
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hm
    exact hno (lo + 1 * i) (by omega) (by omega)
  · rw [ite_eq_right hle]; rfl

/-- Key number-theoretic shell uniqueness lemma: if `m` divides `n` and lies in the upper shell
`n / (d + 1) < m ≤ n / d` (`d ≥ 1`), then the quotient `n / m` equals `d`, so `d` divides `n`
and `m = n / d`. -/
theorem shell_divisor_unique {n d m : Nat} (hd : 1 ≤ d)
    (hlo : n / (d + 1) < m) (hhi : m ≤ n / d) (hdiv : n % m = 0) :
    n % d = 0 ∧ m = n / d := by
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
  have hnm : m * (n / m) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
  have hmd_le : m * d ≤ n := by
    have h1 : d * m ≤ d * (n / d) := Nat.mul_le_mul_left d hhi
    have h2 : d * (n / d) ≤ n := Nat.mul_div_le n d
    rw [Nat.mul_comm]; exact Nat.le_trans h1 h2
  have hd_le_q : d ≤ n / m := by
    rw [← hnm] at hmd_le
    exact Nat.le_of_mul_le_mul_left hmd_le hm_pos
  have h_gt : n < m * (d + 1) := by
    apply Classical.byContradiction
    intro hnot
    have hle : m * (d + 1) ≤ n := Nat.not_lt.mp hnot
    have hdiv_le : m ≤ n / (d + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hle
    omega
  have hq_lt : n / m < d + 1 := by
    rw [← hnm] at h_gt
    exact Nat.lt_of_mul_lt_mul_left h_gt
  have hq_eq : n / m = d := by omega
  rw [hq_eq] at hnm
  have hd_dvd : n % d = 0 := by
    rw [← hnm, Nat.mul_mod_left]
  have hm_eq : m = n / d := by
    rw [← hnm, Nat.mul_div_cancel _ (by omega)]
  exact ⟨hd_dvd, hm_eq⟩

private theorem closedDivisorFold_upper_shell (law : MonoidLaw op e) (f : Nat → α)
    {n d : Nat} (hd : 1 ≤ d) (hd2 : d * (d + 1) ≤ n) :
    closedDivisorFold op e f n (n / (d + 1) + 1) (n / d) =
      if n % d == 0 then f (n / d) else e := by
  cases hbeq : n % d == 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hdiv : n % d ≠ 0 := by intro h0; rw [beq_iff_eq.mpr h0] at hbeq; cases hbeq
    apply closedDivisorFold_no_divisors
    intro m h1 h2 hm_div
    obtain ⟨hd_div, _⟩ := shell_divisor_unique hd (by omega) h2 hm_div
    exact hdiv hd_div
  · simp only [↓reduceIte]
    have hdiv : n % d = 0 := beq_iff_eq.mp hbeq
    have hd_mul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
    let q := n / d
    have hq_ge : d + 1 ≤ q :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hd2)
    have hq_gt_prev : n / (d + 1) < q := by
      apply Nat.div_lt_of_lt_mul
      calc n = d * q := hd_mul.symm
        _ < (d + 1) * q := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hq_div : (n % q == 0) = true := by
      apply beq_iff_eq.mpr
      have : n = q * d := by rw [Nat.mul_comm]; exact hd_mul.symm
      rw [this, Nat.mul_mod_right]
    by_cases hsingle : n / (d + 1) + 1 = q
    · rw [hsingle, closedDivisorFold_singleton law f n q, hq_div]; simp [q]
    · have hlt_q : n / (d + 1) + 1 ≤ q - 1 := by omega
      have hq_pos : q - 1 < q := by omega
      rw [closedDivisorFold_split law f n (n / (d + 1) + 1) (q - 1) q hlt_q hq_pos]
      have hno : closedDivisorFold op e f n (n / (d + 1) + 1) (q - 1) = e := by
        apply closedDivisorFold_no_divisors
        intro m h1 h2 hm_div
        obtain ⟨_, hm_eq⟩ := shell_divisor_unique hd (by omega) (by omega) hm_div
        omega
      have hend : q - 1 + 1 = q := by omega
      rw [hno, law.identity.1, hend, closedDivisorFold_singleton law f n q, hq_div]; simp [q]

private theorem divisorFoldSqrtAux_annulus_inv (law : CommMonoidLaw op e) (f : Nat → α) (n : Nat) :
    ∀ (fuel d : Nat) (acc : α),
      1 ≤ d → n < fuel + d →
      divisorFoldSqrtAux op f n fuel d acc =
        op acc (closedDivisorFold op e f n d (n / d))
  | 0, d, acc, hd, hfuel => by
    have hgt : n / d < d := Nat.div_lt_of_lt_mul (by
      have : n < d := by omega
      have : d ≤ d * d := Nat.le_mul_of_pos_left d (by omega)
      omega)
    rw [closedDivisorFold_empty f n d (n / d) hgt, law.identity.2]
    rfl
  | fuel + 1, d, acc, hd, hfuel => by
    unfold divisorFoldSqrtAux
    by_cases hsq : d * d ≤ n
    · rw [ite_eq_left hsq]
      dsimp only
      by_cases hrect : d * (d + 1) ≤ n
      · have hd_le_mid : d ≤ n / (d + 1) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hrect
        have hq_ge : d + 1 ≤ n / d :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hrect)
        have hmid_lt_q : n / (d + 1) < n / d := by
          apply Classical.byContradiction
          intro hnot
          have hge : n / d ≤ n / (d + 1) := Nat.not_lt.mp hnot
          have hmul1 : (d + 1) * (n / d) ≤ (d + 1) * (n / (d + 1)) := Nat.mul_le_mul_left _ hge
          have hmul2 : (d + 1) * (n / (d + 1)) ≤ n := Nat.mul_div_le n (d + 1)
          have hrem : n < d * (n / d) + d := by
            have := Nat.div_add_mod n d
            have := Nat.mod_lt n (show 0 < d by omega)
            omega
          rw [Nat.add_mul, Nat.one_mul] at hmul1
          omega
        rw [divisorFoldSqrtAux_annulus_inv law f n fuel (d + 1) _ (by omega) (by omega)]
        have hsplit1 : closedDivisorFold op e f n d (n / d) =
            op (closedDivisorFold op e f n d (n / (d + 1)))
               (closedDivisorFold op e f n (n / (d + 1) + 1) (n / d)) :=
          closedDivisorFold_split law.toMonoidLaw f n d (n / (d + 1)) (n / d) hd_le_mid hmid_lt_q
        have hsplit2 : closedDivisorFold op e f n d (n / (d + 1)) =
            op (closedDivisorFold op e f n d d)
               (closedDivisorFold op e f n (d + 1) (n / (d + 1))) := by
          by_cases heq : d = n / (d + 1)
          · rw [← heq, closedDivisorFold_empty f n (d + 1) d (by omega), law.identity.2]
          · exact closedDivisorFold_split law.toMonoidLaw f n d d (n / (d + 1))
              (Nat.le_refl d) (by omega)
        rw [hsplit1, hsplit2, closedDivisorFold_singleton law.toMonoidLaw f n d,
            closedDivisorFold_upper_shell law.toMonoidLaw f hd hrect]
        cases hdiv : n % d == 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [law.identity.1, law.identity.2]
        · have hd_ne_q : (d == n / d) = false := beq_false_of_ne (by omega)
          simp only [↓reduceIte, hd_ne_q, Bool.false_eq_true]
          let inner := closedDivisorFold op e f n (d + 1) (n / (d + 1))
          change op (op acc (op (f d) (f (n / d)))) inner =
            op acc (op (op (f d) inner) (f (n / d)))
          rw [law.assoc acc, law.assoc (f d), law.comm (f (n / d)) inner, ← law.assoc (f d)]
      · have hq_eq : n / d = d := by
          have hge : d ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr hsq
          have hlt : n / d < d + 1 := Nat.div_lt_of_lt_mul (Nat.not_le.mp hrect)
          omega
        have hnext_lt : n / (d + 1) < d + 1 := Nat.div_lt_of_lt_mul (by
          have : d * (d + 1) < (d + 1) * (d + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega)
        rw [divisorFoldSqrtAux_annulus_inv law f n fuel (d + 1) _ (by omega) (by omega),
            closedDivisorFold_empty f n (d + 1) (n / (d + 1)) hnext_lt,
            law.identity.2, hq_eq, closedDivisorFold_singleton law.toMonoidLaw f n d]
        cases hdiv : n % d == 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [law.identity.2]
        · simp only [↓reduceIte, beq_self_eq_true]
    · rw [ite_eq_right hsq]
      have hgt : n / d < d := Nat.div_lt_of_lt_mul (Nat.not_le.mp hsq)
      rw [closedDivisorFold_empty f n d (n / d) hgt, law.identity.2]

/-- **`O(n) → O(√n)` Involutive Divisor-Pair Domain-Folding Theorem**:
For every commutative monoid `(op, e)` (`CommMonoidLaw op e`), weight map `f : Nat → α`, and
`n : Nat`, the `O(√n)` paired divisor loop computes the exact `O(n)` full-range divisor fold. -/
theorem divisorFoldSqrt_eq_divisorFoldLinear (law : CommMonoidLaw op e)
    (f : Nat → α) (n : Nat) :
    divisorFoldSqrt op e f n = divisorFoldLinear op e f n := by
  unfold divisorFoldSqrt divisorFoldLinear
  by_cases hn0 : n = 0
  · subst hn0
    simp [closedDivisorFold_empty]
  · rw [beq_false_of_ne hn0]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [divisorFoldSqrtAux_annulus_inv law f n n 1 e (Nat.le_refl 1) (by omega),
        law.identity.1, Nat.div_one]

end DivisorBijection

/-! ## 3. Live Consumers, Load-Bearing `CertifiedGate` & Two-Sided `FALSE_GOAL` Mutants -/

/-- Consumer #1 soundness: `O(√n)` arithmetic function `σ₁(n)` matches `O(n)` trial division. -/
theorem sigma1Sqrt_sound (n : Nat) :
    sigma1Sqrt n = sigma1Linear n :=
  divisorFoldSqrt_eq_divisorFoldLinear addCommLaw UInt64.ofNat n

/-- Consumer #2 soundness: `O(√n)` arithmetic function `σ₀(n)` matches `O(n)` trial division. -/
theorem sigma0Sqrt_sound (n : Nat) :
    sigma0Sqrt n = sigma0Linear n :=
  divisorFoldSqrt_eq_divisorFoldLinear addCommLaw (fun _ => 1) n

/-- Load-bearing `CertifiedGate` theorem: `execDivisorRaw` trusts `checkedDivisorSchedule` without
re-checking `lookupComm` or square fixed-point guards. -/
theorem checkedDivisorSchedule_raw_sound (op : ReduceOp)
    (lookupComm : (o : ReduceOp) → Option {e // CommMonoidLaw o.eval e})
    (e : UInt64)
    (he : ∀ w : {e0 // CommMonoidLaw op.eval e0}, lookupComm op = some w → w.val = e)
    (f : Nat → UInt64) (n : Nat) (cand : DivisorSchedule) :
    execDivisorRaw op e f n (checkedDivisorSchedule op lookupComm cand) =
      divisorFoldLinear op.eval e f n := by
  change execDivisorRaw op e f n
    ((if checkDivisorSchedule op lookupComm cand then some cand else none).getD .linearTrial) = _
  by_cases hok : checkDivisorSchedule op lookupComm cand = true
  · rw [ite_eq_left hok]
    dsimp only [Option.getD]
    cases cand with
    | linearTrial => rfl
    | sqrtInvolutivePaired =>
      simp only [checkDivisorSchedule] at hok
      rcases hlk : lookupComm op with _ | w
      · simp [hlk] at hok
      · have hw := he w hlk
        subst hw
        exact divisorFoldSqrt_eq_divisorFoldLinear w.property f n
    | unsoundNoFixedPtGuard =>
      simp [checkDivisorSchedule] at hok
  · rw [ite_eq_right hok]; rfl

/-- **`FALSE_GOAL` Refutation #1**: On a non-monotone predicate `p i = (i == 1)` over `[0, 4)`,
`bisectFirstTrue` inspects `mid = 2` (`false`), moves right to `[3, 4)`, and misses `i = 1`
(`4 ≠ 1`). -/
theorem false_goal_nonMonotone_bisect_refuted :
    let p : Nat → Bool := fun i => i == 1
    bisectFirstTrue 0 4 p ≠ linearFirstTrue 0 4 p := by
  decide

/-- **`FALSE_GOAL` Refutation #2**: Omitting the fixed-point guard `d == n / d` at a perfect square
(`n = 9`, divisors `{1, 3, 9}`) double-counts `d = 3` (`16 ≠ 13`), while `checkedDivisorSchedule`
rejects `.unsoundNoFixedPtGuard`. -/
theorem false_goal_divisorFold_doubleCounts_square_refuted :
    execDivisorRaw .u64Add 0 UInt64.ofNat 9 .unsoundNoFixedPtGuard ≠
      divisorFoldLinear ReduceOp.u64Add.eval 0 UInt64.ofNat 9 ∧
    execDivisorRaw .u64Add 0 UInt64.ofNat 9
      (checkedDivisorSchedule .u64Add ReduceOp.commEvidence .unsoundNoFixedPtGuard) =
      divisorFoldLinear ReduceOp.u64Add.eval 0 UInt64.ofNat 9 := by
  decide

/-- **`FALSE_GOAL` Refutation #3**: Applying `divisorFoldSqrt` to a non-commutative operator
(`2 * acc + x`) on `n = 6` (emitting `(1, 6)` then `(2, 3)` instead of `1, 2, 3, 6`) diverges from
`divisorFoldLinear`, while `checkedDivisorSchedule` rejects `.sqrtInvolutivePaired` on `nonCommOp`. -/
theorem false_goal_divisorFold_nonComm_refuted :
    let nonCommOp : ReduceOp := .custom ⟨fun a x => 2 * a + x⟩
    execDivisorRaw nonCommOp 0 UInt64.ofNat 6 .sqrtInvolutivePaired ≠
      divisorFoldLinear nonCommOp.eval 0 UInt64.ofNat 6 ∧
    execDivisorRaw nonCommOp 0 UInt64.ofNat 6
      (checkedDivisorSchedule nonCommOp ReduceOp.commEvidence .sqrtInvolutivePaired) =
      divisorFoldLinear nonCommOp.eval 0 UInt64.ofNat 6 := by
  decide

end LeanNative.Dataflow
