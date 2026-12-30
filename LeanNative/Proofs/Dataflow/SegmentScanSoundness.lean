import LeanNative.Dataflow.SegmentScan
import LeanNative.Proofs.Dataflow.ScheduleSoundness

/-!
# Soundness of Semiring Contiguous-Segment & Upper-Pair Homomorphism Lifting (`SegmentScanSoundness`)

Pure-kernel proofs (`0 sorry`, `0 bv_decide`, `0 native_decide`) establishing:
1. `SegSummary.monoidLaw` & `segSummary_append`: contiguous-segment 4-tuple summaries form an
   associative monoid homomorphism over list concatenation for every `Lean.Grind.Semiring S`.
2. `segmentScan_eq_allSegmentsSpec` & `segSummary_total_eq_allSegmentsSpec`: both the single-pass
   `O(n)` 2-register Horner scan and the divide-and-conquer parallel `SegSummary` equal the
   quadratic `O(n²)` `allSegmentsSpec`.
3. `kadaneLinear_sound` & `kadaneParallelSummary_sound`: Kadane's signed `O(n)` and parallel
   Maximum Contiguous Subarray algorithms follow as corollaries over `TropMaxInt`.
4. `pairPrefixScan_eq_upperPairsSpec`: single-pass `O(n)` prefix accumulation equals the quadratic
   `O(n²)` upper-triangular bilinear sum `⊕_{0 ≤ i < j < n} f(x_i) ⊗ g(x_j)`.
5. Load-bearing `CertifiedGate` theorem `checkedSegmentSchedule_raw_sound` and two-sided
   `FALSE_GOAL` refutations falsifying non-distributive operators and prefix-only schedules.
-/

namespace LeanNative.Dataflow

open Lean.Grind

section SemiringHelpers

variable {S : Type} [Semiring S]

private theorem sr_zero_add (a : S) : 0 + a = a := by
  rw [Semiring.add_comm, Semiring.add_zero]

private theorem sr_add_left_comm (a b c : S) : a + (b + c) = b + (a + c) := by
  rw [← Semiring.add_assoc, Semiring.add_comm a b, Semiring.add_assoc]

/-! ## 1. `SegSummary` Parallel Monoid Homomorphism & `O(n²) → O(n)` Horner Scan -/

theorem SegSummary.monoidLaw :
    MonoidLaw (SegSummary.combine (S := S)) SegSummary.empty := by
  refine ⟨fun a b c => ?_, ⟨fun b => ?_, fun a => ?_⟩⟩
  · cases a with | mk ta pa sa ma =>
    cases b with | mk tb pb sb mb =>
    cases c with | mk tc pc sc mc =>
    simp only [SegSummary.combine, SegSummary.mk.injEq]
    refine ⟨?_, ?_, ?_, Semiring.mul_assoc ma mb mc⟩
    · rw [Semiring.right_distrib, Semiring.left_distrib, Semiring.mul_assoc]
      simp only [Semiring.add_assoc]
      congr 1; congr 1
      rw [sr_add_left_comm (sa * pb)]
      congr 1
      rw [← Semiring.add_assoc, Semiring.add_comm _ (sb * pc)]
    · rw [Semiring.left_distrib, Semiring.mul_assoc, Semiring.add_assoc]
    · rw [Semiring.right_distrib, Semiring.mul_assoc, Semiring.add_assoc]
  · cases b with | mk tb pb sb mb =>
    simp [SegSummary.combine, SegSummary.empty, sr_zero_add, Semiring.add_zero,
      Semiring.zero_mul, Semiring.one_mul]
  · cases a with | mk ta pa sa ma =>
    simp [SegSummary.combine, SegSummary.empty, Semiring.add_zero,
      Semiring.mul_zero, Semiring.mul_one]

/-- `segSummary` is a monoid homomorphism from `(List S, ++)` to `(SegSummary S, combine)`. -/
theorem segSummary_append (xs ys : List S) :
    segSummary (xs ++ ys) = SegSummary.combine (segSummary xs) (segSummary ys) := by
  simp only [segSummary, List.map_append, List.foldl_append]
  exact foldl_seed_comm SegSummary.monoidLaw (ys.map SegSummary.singleton) _

theorem segSummary_cons (x : S) (xs : List S) :
    segSummary (x :: xs) = SegSummary.combine (SegSummary.singleton x) (segSummary xs) := by
  simpa [segSummary, SegSummary.monoidLaw.identity.1] using segSummary_append [x] xs

theorem segSummary_prefix_and_total (xs : List S) :
    (segSummary xs).prefixSum = nonEmptyPrefixesSpec xs ∧
      (segSummary xs).total = allSegmentsSpec xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [segSummary_cons]
    simp only [SegSummary.combine, SegSummary.singleton, ih.1, ih.2,
      nonEmptyPrefixesSpec, allSegmentsSpec]
    refine ⟨trivial, ?_⟩
    rw [Semiring.add_assoc, Semiring.add_comm (allSegmentsSpec xs), ← Semiring.add_assoc]

/-- Divide-and-conquer parallel `SegSummary` total equals quadratic `allSegmentsSpec`. -/
theorem segSummary_total_eq_allSegmentsSpec (xs : List S) :
    (segSummary xs).total = allSegmentsSpec xs :=
  (segSummary_prefix_and_total xs).2

private theorem foldl_segmentScanStep_eq (xs : List S) (acc : SegSummary S) :
    xs.foldl segmentScanStep (acc.suffixSum, acc.total) =
      let res := (xs.map SegSummary.singleton).foldl SegSummary.combine acc
      (res.suffixSum, res.total) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    have hstep : segmentScanStep (acc.suffixSum, acc.total) x =
        ((SegSummary.combine acc (SegSummary.singleton x)).suffixSum,
         (SegSummary.combine acc (SegSummary.singleton x)).total) := by
      simp only [segmentScanStep, SegSummary.combine, SegSummary.singleton]
      refine Prod.ext rfl ?_
      rw [Semiring.add_assoc, Semiring.add_comm x (acc.suffixSum * x)]
    rw [hstep, ih (SegSummary.combine acc (SegSummary.singleton x))]

/-- **`O(n²) → O(n)` Semiring Segment-Lifting Theorem**:
Single-pass 2-register `segmentScan` computes the exact quadratic `allSegmentsSpec` over any
`Lean.Grind.Semiring S`. -/
theorem segmentScan_eq_allSegmentsSpec (xs : List S) :
    segmentScan xs = allSegmentsSpec xs := by
  unfold segmentScan segmentScanState
  have h := congrArg Prod.snd (foldl_segmentScanStep_eq xs (SegSummary.empty (S := S)))
  dsimp only [SegSummary.empty] at h
  rw [h]
  exact segSummary_total_eq_allSegmentsSpec xs

/-! ## 2. `O(n²) → O(n)` Upper-Triangular Pairwise Prefix Lifting Soundness -/

private structure PairSummary (S : Type) where
  total : S
  sumF : S
  sumG : S

private def PairSummary.empty [Semiring S] : PairSummary S := ⟨0, 0, 0⟩

private def PairSummary.singleton {α : Type} [Semiring S] (f g : α → S) (x : α) : PairSummary S :=
  ⟨0, f x, g x⟩

private def PairSummary.combine [Semiring S] (a b : PairSummary S) : PairSummary S :=
  ⟨(a.total + b.total) + a.sumF * b.sumG, a.sumF + b.sumF, a.sumG + b.sumG⟩

private theorem PairSummary.monoidLaw :
    MonoidLaw (PairSummary.combine (S := S)) PairSummary.empty := by
  refine ⟨fun a b c => ?_, ⟨fun b => ?_, fun a => ?_⟩⟩
  · cases a with | mk ta fa ga =>
    cases b with | mk tb fb gb =>
    cases c with | mk tc fc gc =>
    simp only [PairSummary.combine, PairSummary.mk.injEq]
    refine ⟨?_, Semiring.add_assoc fa fb fc, Semiring.add_assoc ga gb gc⟩
    rw [Semiring.right_distrib, Semiring.left_distrib]
    simp only [Semiring.add_assoc]
    congr 1; congr 1
    rw [sr_add_left_comm (fa * gb)]
    congr 1
    rw [← Semiring.add_assoc, Semiring.add_comm _ (fb * gc)]
  · cases b; simp [PairSummary.combine, PairSummary.empty, sr_zero_add, Semiring.add_zero,
      Semiring.zero_mul]
  · cases a; simp [PairSummary.combine, PairSummary.empty, Semiring.add_zero,
      Semiring.mul_zero]

private def pairSummary {α : Type} (f g : α → S) (xs : List α) : PairSummary S :=
  (xs.map (PairSummary.singleton f g)).foldl PairSummary.combine PairSummary.empty

private theorem pairSummary_cons {α : Type} (f g : α → S) (x : α) (xs : List α) :
    pairSummary f g (x :: xs) =
      PairSummary.combine (PairSummary.singleton f g x) (pairSummary f g xs) := by
  simp only [pairSummary, List.map_cons, List.foldl_cons]
  rw [PairSummary.monoidLaw.identity.1]
  exact foldl_seed_comm PairSummary.monoidLaw _ _

private theorem pairSummary_spec {α : Type} (f g : α → S) (xs : List α) :
    (∀ a : α, f a * (pairSummary f g xs).sumG = pairWithTail f g a xs) ∧
      (pairSummary f g xs).total = upperPairsSpec f g xs := by
  induction xs with
  | nil =>
    exact ⟨fun a => by simp [pairSummary, PairSummary.empty, pairWithTail, Semiring.mul_zero], rfl⟩
  | cons y ys ih =>
    rw [pairSummary_cons]
    refine ⟨fun a => ?_, ?_⟩
    · simp only [PairSummary.combine, PairSummary.singleton, pairWithTail,
        Semiring.left_distrib, ih.1 a]
    · simp only [PairSummary.combine, PairSummary.singleton, upperPairsSpec,
        sr_zero_add, ih.1 y, ih.2]
      exact Semiring.add_comm _ _

private theorem foldl_pairPrefix_eq {α : Type} (f g : α → S) (xs : List α) (acc : PairSummary S) :
    xs.foldl (fun (pref, tot) x => (pref + f x, tot + pref * g x)) (acc.sumF, acc.total) =
      let res := (xs.map (PairSummary.singleton f g)).foldl PairSummary.combine acc
      (res.sumF, res.total) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    have hstep : (acc.sumF + f x, acc.total + acc.sumF * g x) =
        ((PairSummary.combine acc (PairSummary.singleton f g x)).sumF,
         (PairSummary.combine acc (PairSummary.singleton f g x)).total) := by
      simp [PairSummary.combine, PairSummary.singleton, Semiring.add_zero]
    rw [hstep, ih (PairSummary.combine acc (PairSummary.singleton f g x))]

/-- **`O(n²) → O(n)` Upper-Triangular Bilinear Prefix-Lifting Theorem**:
Single-pass `pairPrefixScan f g xs` equals quadratic `upperPairsSpec f g xs`. -/
theorem pairPrefixScan_eq_upperPairsSpec {α : Type} (f g : α → S) (xs : List α) :
    pairPrefixScan f g xs = upperPairsSpec f g xs := by
  unfold pairPrefixScan
  have h := congrArg Prod.snd (foldl_pairPrefix_eq f g xs (PairSummary.empty (S := S)))
  dsimp only [PairSummary.empty] at h
  rw [h]
  exact (pairSummary_spec f g xs).2

end SemiringHelpers

/-! ## 3. Kadane Instantiations, `CertifiedGate` Soundness & Two-Sided `FALSE_GOAL` Mutants -/

/-- Parallel divide-and-conquer `ScheduleSoundness.canonicalFold` over `SegSummary` chunks
computes the exact quadratic `allSegmentsSpec` for any tree depth `d` and worker budget `w`. -/
theorem segSummary_canonicalFold_eq_allSegmentsSpec {S : Type} [Semiring S]
    (d w : Nat) (xs : List S) :
    (canonicalFold SegSummary.combine SegSummary.empty d w
      (xs.map SegSummary.singleton)).total = allSegmentsSpec xs := by
  rw [canonicalSound SegSummary.monoidLaw]
  exact segSummary_total_eq_allSegmentsSpec xs

/-- Kadane's signed `O(n)` single-pass scan equals the quadratic `O(n²)` maximum subarray sum. -/
theorem kadaneLinear_sound (xs : List Int) :
    kadaneLinear xs = kadaneQuadraticSpec xs :=
  congrArg TropMaxInt.val (segmentScan_eq_allSegmentsSpec _)

/-- Parallel divide-and-conquer `SegSummary` Kadane equals the quadratic `O(n²)` specification. -/
theorem kadaneParallelSummary_sound (xs : List Int) :
    kadaneParallelSummary xs = kadaneQuadraticSpec xs :=
  congrArg TropMaxInt.val (segSummary_total_eq_allSegmentsSpec _)

/-- Load-bearing `CertifiedGate` theorem: `execSegmentRaw` does NOT re-check schedule legality,
so `checkedSegmentSchedule` is required to reject `.unsoundPrefixOnly`. -/
theorem checkedSegmentSchedule_raw_sound {S : Type} [Semiring S]
    (cand : SegmentSchedule) (xs : List S) :
    execSegmentRaw (checkedSegmentSchedule cand) xs = allSegmentsSpec xs := by
  cases cand with
  | quadraticNested => rfl
  | linearHornerScan => exact segmentScan_eq_allSegmentsSpec xs
  | parallelSummary => exact segSummary_total_eq_allSegmentsSpec xs
  | unsoundPrefixOnly => rfl

/-- **`FALSE_GOAL` Refutation #1**: Without semiring distributivity (using `⊕ = +` and `⊗ = max`
on `Nat`, where `max(a + b, c) ≠ max(a, c) + max(b, c)`), the Horner scan recurrence
`(suf ⊗ x) ⊕ x` diverges from the quadratic all-segments sum on `[1, 2]` (`6 ≠ 5`). -/
theorem false_goal_nonDistributive_segmentScan_refuted :
    let nonDistScan : List Nat → Nat := fun xs =>
      (xs.foldl (fun (suf, tot) x =>
        let suf' := max suf x + x
        (suf', tot + suf')) (0, 0)).2
    let nonDistSpec : List Nat → Nat :=
      -- Segments of [1, 2] under (⊕ = +, ⊗ = max): [1] -> 1, [1,2] -> max 1 2 = 2, [2] -> 2; sum = 5
      fun
        | [a, b] => a + max a b + b
        | _ => 0
    nonDistScan [1, 2] ≠ nonDistSpec [1, 2] := by
  decide

/-- **`FALSE_GOAL` Refutation #2**: `execSegmentRaw .unsoundPrefixOnly` fails on signed arrays
whose maximum contiguous subarray lies strictly in the interior (`[-5, 4, 3, -2]`: prefix max is
`2`, true subarray max is `7`), while `checkedSegmentSchedule` rejects `.unsoundPrefixOnly`. -/
theorem false_goal_unsoundPrefixOnly_kadane_refuted :
    let xs : List TropMaxInt := [⟨some (-5)⟩, ⟨some 4⟩, ⟨some 3⟩, ⟨some (-2)⟩]
    execSegmentRaw .unsoundPrefixOnly xs ≠ allSegmentsSpec xs ∧
      execSegmentRaw (checkedSegmentSchedule .unsoundPrefixOnly) xs = allSegmentsSpec xs := by
  decide

end LeanNative.Dataflow
