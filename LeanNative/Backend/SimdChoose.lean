import LeanNative.IR.Types

/-!
# SIMD Lane Choice (`LeanNative.Backend.SimdChoose`)

Step 1 of the SIMD shape only: the arithmetic of *when* a vector op is worth
emitting, and branch-free lane helpers for a future F2Simd-shaped lowering.
This module emits nothing.
-/

namespace LeanNative.Backend.SimdChoose

open LeanNative.IR

/-- Scalar ops saved by running `ops` operations in groups of `n` lanes: one
vector op replaces `n` scalar ops, saving `n - 1` per op. -/
def expectedPayoff (ops n : Nat) : Nat := ops * (n - 1)

/-- First saturation-bounded prefix count whose payoff reaches `threshold`,
or `saturation` when no prefix does. The search stops at `saturation`. -/
def chooseLanes (saturation threshold count lanes : Nat) : Nat :=
  if saturation ≤ count then saturation
  else if threshold ≤ expectedPayoff count lanes then count
  else chooseLanes saturation threshold (count + 1) lanes
termination_by saturation - count

theorem simdChoice_le_saturation (saturation threshold count lanes : Nat) :
    chooseLanes saturation threshold count lanes ≤ saturation := by
  unfold chooseLanes
  split
  · exact Nat.le_refl _
  · split
    · omega
    · exact simdChoice_le_saturation saturation threshold (count + 1) lanes
termination_by saturation - count

theorem simdPayoff_mono_ops {ops₁ ops₂ n : Nat} (h : ops₁ ≤ ops₂) :
    expectedPayoff ops₁ n ≤ expectedPayoff ops₂ n :=
  Nat.mul_le_mul_right _ h

/-- Broadcast `v` to every lane (total, branch-free over lane lists). -/
def splat (v : BitVec 64) (n : Nat) : List (BitVec 64) := List.replicate n v

/-- `Bool`-indexed lane choice: `select true = xs`, `select false = ys`.
Evaluated without a runtime branch on the lane payload. -/
def select (b : Bool) (xs ys : List (BitVec 64)) : List (BitVec 64) :=
  cond b xs ys

/-- Swap the two halves of a lane list. -/
def swap (xs : List (BitVec 64)) : List (BitVec 64) :=
  xs.drop (xs.length / 2) ++ xs.take (xs.length / 2)

/-- Decidable branch-free check: `mask` is the byte-reverse permutation at
every 16-byte alignment (`vpshufb` bswap control), so an emitter can select
the bswap sequence without branching. -/
def select_bswap_vpshufb (mask : List Nat) : Bool :=
  mask.length % 16 == 0 &&
  (List.range mask.length).all fun i => mask.getD i 0 == (i / 16 * 16 + (15 - i % 16))

/-! ## Wave 3 Hardware-Calibrated Vector Cost Selectors (Zen 5 AVX2/AVX-512 & ARM64 NEON) -/

/-- Steady-state vector ops per block for a universal AND-nibble `vpshufb`/`tbl` classifier:
`lo = x & 0x0F`, `hi = (x >> 4) & 0x0F`, `pshufb(loTbl, lo)`, `pshufb(hiTbl, hi)`, `and`. -/
def nibbleLutVectorOps : Nat := 5

/-- Steady-state vector ops per block for a `numRanges`-clause range/equality chain:
`2` vector ops per range (`sub`/`cmp`) plus `numRanges - 1` `or` merges (`0` when `numRanges = 0`). -/
def rangeChainVectorOps (numRanges : Nat) : Nat :=
  if numRanges == 0 then 0 else 2 * numRanges + (numRanges - 1)

theorem rangeChainVectorOps_mono {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    rangeChainVectorOps r₁ ≤ rangeChainVectorOps r₂ := by
  unfold rangeChainVectorOps
  by_cases h1 : r₁ == 0 <;> by_cases h2 : r₂ == 0 <;> simp_all <;> omega

/-- Select the 2-table AND-nibble `vpshufb`/`tbl` classifier over explicit range-comparison chains
when amortizing table-hoist setup across `≥ 2` vector blocks and saving steady-state vector ops
(`numRanges ≥ 3`, where `rangeChainVectorOps ≥ 8 > 5`). -/
def preferNibbleLut (numRanges vectorBlocks : Nat) : Bool :=
  decide (2 ≤ vectorBlocks ∧ nibbleLutVectorOps < rangeChainVectorOps numRanges)

theorem preferNibbleLut_sound {numRanges vectorBlocks : Nat}
    (h : preferNibbleLut numRanges vectorBlocks = true) :
    2 ≤ vectorBlocks ∧ nibbleLutVectorOps < rangeChainVectorOps numRanges ∧ 3 ≤ numRanges := by
  simp only [preferNibbleLut, decide_eq_true_eq] at h
  refine ⟨h.1, h.2, ?_⟩
  unfold nibbleLutVectorOps rangeChainVectorOps at h
  by_cases hr : numRanges == 0 <;> simp_all <;> omega

/-- Harley–Seal CSA tree popcount amortizes leaf `vpshufb` popcount expansion once a loop processes
at least `8` vector blocks (`5` cheap bitwise ops replace `2` leaf `vpshufb`s + `vpaddb` per reduced vector). -/
def preferHarleySealCsa (vectorBlocks : Nat) : Bool :=
  decide (8 ≤ vectorBlocks)

theorem preferHarleySealCsa_mono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂)
    (h : preferHarleySealCsa b₁ = true) : preferHarleySealCsa b₂ = true := by
  simp only [preferHarleySealCsa, decide_eq_true_eq] at h ⊢
  omega

end LeanNative.Backend.SimdChoose
