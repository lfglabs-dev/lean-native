import LeanNative.Dataflow.Recurrence
import LeanNative.Transform.CertifiedGate

/-!
# Certified Monotone & Involutive Domain-Bound Pruning (`LeanNative.Dataflow.DomainPrune`)

General domain-reduction transformations turning linear `O(n)` search/aggregation loops into
sublinear `O(log n)` or `O(√n)` loops under structural domain invariants:
1. **`O(n) → O(log n)` Monotone Threshold Bisection & Tail-Count Elimination**:
   Under `MonotoneBoolOn lo hi p`, `bisectFirstTrue lo hi p` finds the exact first `true` index in
   `[lo, hi)` (matching `linearFirstTrue lo hi p`) in at most `⌊log₂(hi - lo)⌋ + 1` predicate
   evaluations, and `monotoneCountTrue lo hi p := hi - bisectFirstTrue lo hi p` computes the exact
   filter-count `linearCountTrue lo hi p` without scanning `[lo, hi)`.
2. **`O(n) → O(√n)` Involutive Divisor-Pair Domain Folding**:
   For any commutative monoid `(op, e)` (`CommMonoidLaw op e`) and weight map `f : Nat → α`,
   `divisorFoldSqrt op e f n` folds over `1 ≤ d ≤ ⌊√n⌋` (`d * d ≤ n`), pairing each divisor `d`
   with its involutive quotient `n / d` (and guarding the fixed point `d == n / d` at perfect
   squares), computing the exact `O(n)` full-range trial-division fold `divisorFoldLinear op e f n`.
3. **Verified `Dataflow` Specializations & `CertifiedGate`**:
   - `sigma1Sqrt` / `sigma0Sqrt` and `monotoneCountTrue` / `monotoneFilterMapReduce`
   - Witness-bounded `DivisorSchedule` gate rejecting unverified domain leaps.
-/

namespace LeanNative.Dataflow

/-! ## 1. `O(n) → O(log n)` Monotone Threshold Bisection & Tail-Count Elimination -/

/-- Boolean predicate `p` is monotone (upward-closed) on `[lo, hi)`. -/
def MonotoneBoolOn (lo hi : Nat) (p : Nat → Bool) : Prop :=
  ∀ i j : Nat, lo ≤ i → i ≤ j → j < hi → p i = true → p j = true

/-- Structural-fuel reference linear scan over `[lo, hi)` (`fuel ≥ hi - lo`). -/
def linearFirstTrueAux : Nat → Nat → Nat → (Nat → Bool) → Nat
  | 0, _, hi, _ => hi
  | fuel + 1, lo, hi, p =>
    if lo < hi then
      if p lo then lo else linearFirstTrueAux fuel (lo + 1) hi p
    else hi

/-- Reference `O(hi - lo)` linear scan returning the least `i ∈ [lo, hi)` with `p i = true`,
or `hi` if none exists. -/
def linearFirstTrue (lo hi : Nat) (p : Nat → Bool) : Nat :=
  linearFirstTrueAux (hi - lo) lo hi p

/-- Structural-fuel reference linear filter-count over `[lo, hi)` (`fuel ≥ hi - lo`). -/
def linearCountTrueAux : Nat → Nat → Nat → (Nat → Bool) → Nat
  | 0, _, _, _ => 0
  | fuel + 1, lo, hi, p =>
    if lo < hi then
      (if p lo then 1 else 0) + linearCountTrueAux fuel (lo + 1) hi p
    else 0

/-- Reference `O(hi - lo)` linear filter-count of `{i ∈ [lo, hi) | p i = true}`. -/
def linearCountTrue (lo hi : Nat) (p : Nat → Bool) : Nat :=
  linearCountTrueAux (hi - lo) lo hi p

/-- Structural-fuel binary search over `[lo, hi)` (`fuel ≥ hi - lo`). -/
def bisectFirstTrueAux : Nat → Nat → Nat → (Nat → Bool) → Nat
  | 0, _, hi, _ => hi
  | fuel + 1, lo, hi, p =>
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      if p mid then bisectFirstTrueAux fuel lo mid p
      else bisectFirstTrueAux fuel (mid + 1) hi p
    else hi

/-- Sublinear `O(log(hi - lo))` binary search for the first `true` index in `[lo, hi)`. -/
def bisectFirstTrue (lo hi : Nat) (p : Nat → Bool) : Nat :=
  bisectFirstTrueAux (hi - lo) lo hi p

/-- Structural-fuel costed binary search returning `(threshold, probeCount)`. -/
def bisectFirstTrueCostedAux : Nat → Nat → Nat → (Nat → Bool) → Nat × Nat
  | 0, _, hi, _ => (hi, 0)
  | fuel + 1, lo, hi, p =>
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      if p mid then
        let (res, c) := bisectFirstTrueCostedAux fuel lo mid p
        (res, c + 1)
      else
        let (res, c) := bisectFirstTrueCostedAux fuel (mid + 1) hi p
        (res, c + 1)
    else (hi, 0)

/-- Costed `bisectFirstTrue` returning `(threshold, probeCount)` for complexity certification. -/
def bisectFirstTrueCosted (lo hi : Nat) (p : Nat → Bool) : Nat × Nat :=
  bisectFirstTrueCostedAux (hi - lo) lo hi p

/-- `O(log(hi - lo))` monotone filter-count over `[lo, hi)` (`lo ≤ hi`). -/
def monotoneCountTrue (lo hi : Nat) (p : Nat → Bool) : Nat :=
  hi - bisectFirstTrue lo hi p

/-- Reference `O(hi - lo)` filtered `ReduceOp` map-reduce over `[lo, hi)`. -/
def linearFilterMapReduce (lo hi : Nat) (p : Nat → Bool) (f : Nat → UInt64)
    (op : ReduceOp) (init : UInt64) : UInt64 :=
  (((List.range' lo (hi - lo)).filter p).map f).foldl op.eval init

/-- Domain-pruned `ReduceOp` map-reduce: locates the threshold `t = bisectFirstTrue lo hi p` in
`O(log(hi - lo))` probes and folds unconditionally over the live suffix `[t, hi)` with zero
per-element filter branches. -/
def monotoneFilterMapReduce (lo hi : Nat) (p : Nat → Bool) (f : Nat → UInt64)
    (op : ReduceOp) (init : UInt64) : UInt64 :=
  let t := bisectFirstTrue lo hi p
  ((List.range' t (hi - t)).map f).foldl op.eval init

/-! ## 2. `O(n) → O(√n)` Involutive Divisor-Pair Domain Folding -/

/-- Fold `f d` over `d ∈ [lo, hi]` satisfying `n % d == 0` (closed interval `[lo, hi]`). -/
def closedDivisorFold {α : Type} (op : α → α → α) (e : α) (f : Nat → α)
    (n lo hi : Nat) : α :=
  (List.range' lo (if lo ≤ hi then hi + 1 - lo else 0)).foldl
    (fun acc d => if n % d == 0 then op acc (f d) else acc) e

/-- Reference `O(n)` trial-division fold over all positive divisors `d ∈ [1, n]` of `n`. -/
def divisorFoldLinear {α : Type} (op : α → α → α) (e : α) (f : Nat → α) (n : Nat) : α :=
  closedDivisorFold op e f n 1 n

/-- Auxiliary `O(√n)` loop with explicit fuel `fuel ≥ n + 1 - d`, terminating as soon as `n < d * d`. -/
def divisorFoldSqrtAux {α : Type} (op : α → α → α) (f : Nat → α) (n : Nat) :
    Nat → Nat → α → α
  | 0, _, acc => acc
  | fuel + 1, d, acc =>
    if d * d ≤ n then
      let acc' :=
        if n % d == 0 then
          let q := n / d
          if d == q then op acc (f d)
          else op acc (op (f d) (f q))
        else acc
      divisorFoldSqrtAux op f n fuel (d + 1) acc'
    else acc

/-- `O(√n)` involutive divisor-pair fold over any commutative monoid `(op, e)`. -/
def divisorFoldSqrt {α : Type} (op : α → α → α) (e : α) (f : Nat → α) (n : Nat) : α :=
  if n == 0 then e else divisorFoldSqrtAux op f n n 1 e

/-- Unsound `O(√n)` mutant omitting the `d == n / d` fixed-point guard (double-counts `√n` on squares). -/
def divisorFoldSqrtUncheckedFixedPt {α : Type} (op : α → α → α) (e : α) (f : Nat → α) (n : Nat) : α :=
  if n == 0 then e else go n 1 e
where
  go : Nat → Nat → α → α
    | 0, _, acc => acc
    | fuel + 1, d, acc =>
      if d * d ≤ n then
        let acc' := if n % d == 0 then op acc (op (f d) (f (n / d))) else acc
        go fuel (d + 1) acc'
      else acc

/-- Specialization #1: `O(√n)` sum-of-divisors arithmetic function `σ₁(n)` on `UInt64`. -/
def sigma1Linear (n : Nat) : UInt64 :=
  divisorFoldLinear ReduceOp.u64Add.eval 0 UInt64.ofNat n

def sigma1Sqrt (n : Nat) : UInt64 :=
  divisorFoldSqrt ReduceOp.u64Add.eval 0 UInt64.ofNat n

/-- Specialization #2: `O(√n)` divisor-count arithmetic function `σ₀(n)` on `UInt64`. -/
def sigma0Linear (n : Nat) : UInt64 :=
  divisorFoldLinear ReduceOp.u64Add.eval 0 (fun _ => 1) n

def sigma0Sqrt (n : Nat) : UInt64 :=
  divisorFoldSqrt ReduceOp.u64Add.eval 0 (fun _ => 1) n

/-! ## 3. CertifiedGate-Checked Divisor-Folding Schedule -/

inductive DivisorSchedule where
  | linearTrial
  | sqrtInvolutivePaired
  | unsoundNoFixedPtGuard
  deriving DecidableEq, Repr

def checkDivisorSchedule (op : ReduceOp) (e : UInt64)
    (lookupComm : (o : ReduceOp) → Option {e0 // CommMonoidLaw o.eval e0}) :
    DivisorSchedule → Bool
  | .linearTrial => true
  | .sqrtInvolutivePaired =>
    match lookupComm op with
    | some w => w.val == e
    | none => false
  | .unsoundNoFixedPtGuard => false

def divisorScheduleGate (op : ReduceOp) (e : UInt64)
    (lookupComm : (o : ReduceOp) → Option {e0 // CommMonoidLaw o.eval e0}) :
    Transform.CertifiedGate DivisorSchedule Unit :=
  ⟨0, fun _ => 0, fun _ _ cand => checkDivisorSchedule op e lookupComm cand⟩

def checkedDivisorSchedule (op : ReduceOp) (e : UInt64)
    (lookupComm : (o : ReduceOp) → Option {e0 // CommMonoidLaw o.eval e0})
    (cand : DivisorSchedule) : DivisorSchedule :=
  (divisorScheduleGate op e lookupComm).withFallback .linearTrial () cand

/-- Raw schedule executor trusting `sched` without re-checking `lookupComm` or fixed-point guards. -/
def execDivisorRaw (op : ReduceOp) (e : UInt64) (f : Nat → UInt64) (n : Nat)
    (sched : DivisorSchedule) : UInt64 :=
  match sched with
  | .linearTrial => divisorFoldLinear op.eval e f n
  | .sqrtInvolutivePaired => divisorFoldSqrt op.eval e f n
  | .unsoundNoFixedPtGuard => divisorFoldSqrtUncheckedFixedPt op.eval e f n

end LeanNative.Dataflow
