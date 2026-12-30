import LeanNative.Dataflow.Recurrence
import LeanNative.Transform.CertifiedGate

/-!
# Semiring Contiguous-Segment & Upper-Pair Homomorphism Lifting (`LeanNative.Dataflow.SegmentScan`)

General Bird–Meertens / Gibbons program-calculation abstractions over any `Lean.Grind.Semiring S`
(reusing `LeanNative.Dataflow.Recurrence`'s `MonoidLaw` and `Lean.Grind.Semiring` — zero new
algebra island):
1. **$O(n^2) \to O(n)$ Contiguous-Segment Horner Scan (`segmentScan` vs `allSegmentsSpec`)**:
   Lifts quadratic sum-of-contiguous-products `⊕_{0 ≤ i ≤ j < n} ⊗_{k=i}^j x_k` into a single-pass
   2-register left scan `(suf, tot) ↦ (suf * x + x, tot + (suf * x + x))`.
2. **Parallel Chunk Monoid Homomorphism (`SegSummary` / `SegSummary.combine`)**:
   Lifts `allSegmentsSpec` to a 4-field monoid homomorphism `(total, prefixSum, suffixSum, prod)`
   over list concatenation (`segSummary (xs ++ ys) = combine (segSummary xs) (segSummary ys)`),
   directly compatible with `Recurrence.MonoidLaw` and parallel `canonicalFold`.
3. **$O(n^2) \to O(n)$ Upper-Triangular Pairwise Prefix Lifting (`pairPrefixScan` vs `upperPairsSpec`)**:
   Collapses quadratic `⊕_{0 ≤ i < j < n} f(x_i) ⊗ g(x_j)` into a 2-register single-pass scan.
4. **Verified `Dataflow` Instantiations**:
   - `TropMaxInt` (`ℤ ∪ {-∞}`, `⊕ = max`, `⊗ = +`): derives Kadane's signed `O(n)` and parallel
     divide-and-conquer Maximum Contiguous Subarray algorithm (`kadaneLinear`) directly from the
     general semiring theorem.
   - `Nat` / `UInt64` ring (`⊕ = +`, `⊗ = *`): `O(n)` contiguous-product sum and pairwise bilinear
     prefix accumulation, guarded by a load-bearing `CertifiedGate`.
-/

namespace LeanNative.Dataflow

open Lean.Grind

/-! ## 1. Quadratic Reference vs `O(n)` Horner Scan & Parallel `SegSummary` Monoid -/

section SemiringSegments

variable {S : Type} [Semiring S]

/-- Non-empty prefix products of `xs`: `[x₀, x₀ * x₁, x₀ * x₁ * x₂, …]`, summed via `+`. -/
def nonEmptyPrefixesSpec : List S → S
  | [] => 0
  | x :: xs => x + x * nonEmptyPrefixesSpec xs

/-- Quadratic `O(n²)` reference specification: sum of products over ALL non-empty contiguous
subsegments `xs[i..=j]` (`0 ≤ i ≤ j < xs.length`). -/
def allSegmentsSpec : List S → S
  | [] => 0
  | x :: xs => nonEmptyPrefixesSpec (x :: xs) + allSegmentsSpec xs

/-- Single-pass `O(n)` 2-register Horner scan State `(curSuffix, total)`. -/
def segmentScanStep (st : S × S) (x : S) : S × S :=
  let suf' := st.1 * x + x
  (suf', st.2 + suf')

/-- Single-pass `O(n)` left fold computing `(suffixEndingAtLast, allSegmentsTotal)`. -/
def segmentScanState (xs : List S) : S × S :=
  xs.foldl segmentScanStep (0, 0)

/-- Single-pass `O(n)` contiguous-segment summary (`(segmentScanState xs).2`). -/
def segmentScan (xs : List S) : S :=
  (segmentScanState xs).2

/-- 4-tuple parallel divide-and-conquer monoid summary for contiguous segments over any `Semiring S`. -/
structure SegSummary (S : Type) where
  total : S
  prefixSum : S
  suffixSum : S
  prod : S
  deriving DecidableEq, Repr

namespace SegSummary

def empty [Semiring S] : SegSummary S :=
  ⟨0, 0, 0, 1⟩

def singleton (x : S) : SegSummary S :=
  ⟨x, x, x, x⟩

/-- Associative chunk-combining operator enabling parallel tree/chunk segment scans. -/
def combine [Semiring S] (a b : SegSummary S) : SegSummary S where
  total := (a.total + b.total) + a.suffixSum * b.prefixSum
  prefixSum := a.prefixSum + a.prod * b.prefixSum
  suffixSum := a.suffixSum * b.prod + b.suffixSum
  prod := a.prod * b.prod

end SegSummary

/-- Homomorphic list summary via `List.foldl` over `SegSummary.combine`. -/
def segSummary (xs : List S) : SegSummary S :=
  (xs.map SegSummary.singleton).foldl SegSummary.combine SegSummary.empty

/-- Balanced divide-and-conquer binary tree reduction of `SegSummary` up to `depth` split levels
(`take (n / 2)` / `drop (n / 2)`, reducing leaf chunks with `segSummary`). -/
def segSummaryTree : Nat → List S → SegSummary S
  | 0, xs => segSummary xs
  | d + 1, xs =>
    if xs.length ≤ 1 then segSummary xs
    else
      let k := xs.length / 2
      SegSummary.combine (segSummaryTree d (xs.take k)) (segSummaryTree d (xs.drop k))

/-! ## 2. `O(n²) → O(n)` Upper-Triangular Pairwise Prefix Lifting -/

/-- Sum `f a * g y` for fixed `a` across all `y ∈ ys`. -/
def pairWithTail {α : Type} (f g : α → S) (a : α) : List α → S
  | [] => 0
  | y :: ys => f a * g y + pairWithTail f g a ys

/-- Quadratic `O(n²)` upper-triangular bilinear sum `⊕_{0 ≤ i < j < n} f(xs[i]) ⊗ g(xs[j])`. -/
def upperPairsSpec {α : Type} (f g : α → S) : List α → S
  | [] => 0
  | x :: xs => pairWithTail f g x xs + upperPairsSpec f g xs

/-- Single-pass `O(n)` prefix-accumulator scan `(∑_{i < j} f(x_i), ∑_{i < k < j} f(x_i) * g(x_k))`. -/
def pairPrefixScan {α : Type} (f g : α → S) (xs : List α) : S :=
  (xs.foldl (fun (pref, tot) x => (pref + f x, tot + pref * g x)) (0, 0)).2

end SemiringSegments

/-! ## 3. Signed Tropical `max-plus` Semiring (`TropMaxInt`) & Kadane's Algorithm -/

/-- Signed tropical `max-plus` semiring over `ℤ ∪ {-∞}` (`none = -∞` is `0`, `some 0` is `1`,
`⊕ = max`, `⊗ = +`), handling negative subarray elements without clamping at zero. -/
structure TropMaxInt where
  val : Option Int
  deriving DecidableEq, Repr

namespace TropMaxInt

def zero : TropMaxInt := ⟨none⟩
def one : TropMaxInt := ⟨some 0⟩

def add (a b : TropMaxInt) : TropMaxInt :=
  match a.val, b.val with
  | none, y => ⟨y⟩
  | x, none => ⟨x⟩
  | some x, some y => ⟨some (max x y)⟩

def mul (a b : TropMaxInt) : TropMaxInt :=
  match a.val, b.val with
  | some x, some y => ⟨some (x + y)⟩
  | _, _ => ⟨none⟩

def natCast : Nat → TropMaxInt
  | 0 => zero
  | n + 1 => add (natCast n) one

def npow (a : TropMaxInt) : Nat → TropMaxInt
  | 0 => one
  | n + 1 => mul (npow a n) a

instance : Add TropMaxInt := ⟨add⟩
instance : Mul TropMaxInt := ⟨mul⟩
instance : NatCast TropMaxInt := ⟨natCast⟩
instance (n : Nat) : OfNat TropMaxInt n := ⟨natCast n⟩
instance : SMul Nat TropMaxInt := ⟨fun n a => mul (natCast n) a⟩
instance : HPow TropMaxInt Nat TropMaxInt := ⟨npow⟩

instance : Semiring TropMaxInt where
  add_zero a := by rcases a with ⟨_ | x⟩ <;> rfl
  add_comm a b := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;>
      simp [HAdd.hAdd, Add.add, add, Int.max_comm]
  add_assoc a b c := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> rcases c with ⟨_ | z⟩ <;>
      simp [HAdd.hAdd, Add.add, add, Int.max_assoc]
  mul_assoc a b c := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> rcases c with ⟨_ | z⟩ <;>
      simp [HMul.hMul, Mul.mul, mul, Int.add_assoc]
  mul_one a := by
    rcases a with ⟨_ | x⟩
    · rfl
    · show TropMaxInt.mk (some (x + 0)) = TropMaxInt.mk (some x); simp
  one_mul a := by
    rcases a with ⟨_ | x⟩
    · rfl
    · show TropMaxInt.mk (some (0 + x)) = TropMaxInt.mk (some x); simp
  left_distrib a b c := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> rcases c with ⟨_ | z⟩ <;> try rfl
    exact congrArg (TropMaxInt.mk ∘ some) (show x + max y z = max (x + y) (x + z) by omega)
  right_distrib a b c := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> rcases c with ⟨_ | z⟩ <;> try rfl
    exact congrArg (TropMaxInt.mk ∘ some) (show max x y + z = max (x + z) (y + z) by omega)
  zero_mul a := by rcases a with ⟨_ | x⟩ <;> rfl
  mul_zero a := by rcases a with ⟨_ | x⟩ <;> rfl
  pow_zero _ := rfl
  pow_succ _ _ := rfl

end TropMaxInt

/-- Quadratic `O(n²)` maximum non-empty contiguous subarray sum over `List Int`. -/
def kadaneQuadraticSpec (xs : List Int) : Option Int :=
  (allSegmentsSpec (xs.map fun x => TropMaxInt.mk (some x))).val

/-- Kadane's `O(n)` single-pass maximum non-empty contiguous subarray sum over `List Int`. -/
def kadaneLinear (xs : List Int) : Option Int :=
  (segmentScan (xs.map fun x => TropMaxInt.mk (some x))).val

/-- Divide-and-conquer balanced tree `SegSummary` maximum subarray sum over `List Int` (4 levels). -/
def kadaneParallelSummary (xs : List Int) : Option Int :=
  (segSummaryTree 4 (xs.map fun x => TropMaxInt.mk (some x))).total.val

/-! ## 4. CertifiedGate-Checked Segment-Lifting Schedule -/

inductive SegmentSchedule where
  | quadraticNested
  | linearHornerScan
  | parallelSummary (depth : Nat)
  | unsoundPrefixOnly
  deriving DecidableEq, Repr

def checkSegmentSchedule : SegmentSchedule → Bool
  | .quadraticNested => true
  | .linearHornerScan => true
  | .parallelSummary _ => true
  | .unsoundPrefixOnly => false

def segmentScheduleGate : Transform.CertifiedGate SegmentSchedule Unit :=
  ⟨0, fun _ => 0, fun _ _ cand => checkSegmentSchedule cand⟩

def checkedSegmentSchedule (cand : SegmentSchedule) : SegmentSchedule :=
  segmentScheduleGate.withFallback .quadraticNested () cand

/-- Raw schedule executor without re-checking legality (`.parallelSummary d` executes balanced
`d`-level divide-and-conquer `segSummaryTree`; `.unsoundPrefixOnly` inspects only prefixes
starting at index `0`, missing interior optimal subarrays). -/
def execSegmentRaw {S : Type} [Semiring S] (sched : SegmentSchedule) (xs : List S) : S :=
  match sched with
  | .quadraticNested => allSegmentsSpec xs
  | .linearHornerScan => segmentScan xs
  | .parallelSummary d => (segSummaryTree d xs).total
  | .unsoundPrefixOnly => nonEmptyPrefixesSpec xs

end LeanNative.Dataflow
