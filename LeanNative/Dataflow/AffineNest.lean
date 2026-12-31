import LeanNative.Dataflow.TiledMatmul

/-!
# Certified N-Dimensional Affine Bounds Hoisting, Strip-Mining, Loop Interchange & Tiling
(`LeanNative.Dataflow.AffineNest`)

General, dimension- and width-parametric loop-nest transformation and hoisted bounds-checking
algebra unifying `LeanNative.Dataflow.Partition`, `LeanNative.Dataflow.Recurrence`, and
`LeanNative.Dataflow.TiledMatmul`:

1. **Sharp N-Dimensional & Wraparound-Free `UInt64` Affine Bounds Hoisting
   (`Dims`, `DimsU64`, `AffineIdx2D`, `checkBounds`, `checkBoundsU64`)**:
   - Models an arbitrary-dimension affine address `base + ∑ₖ sₖ * iₖ` over `0 ≤ iₖ < nₖ`.
   - `checkBounds base ds len` verifies `ds.any (·.2 == 0) || base + reach ds < len` once at loop
     entry (proved **iff** in `AffineNestSoundness.checkBounds_iff`).
   - `checkBoundsU64 base ds len` performs division-based remaining-room checks in `UInt64`
     arithmetic with **zero unsigned `2^64` wraparound** (`checkBoundsU64_eq`,
     `checkBoundsU64_noWrap`), refuting naive wrapping `base + s * (n - 1) < len` guards.

2. **Order-Preserving Fixed-Width Strip-Mining & Commutative N-D Permutation Tiling
   (`stripBounds`, `TilePlan`, `planOk`, `tileGate`)**:
   - `stripBounds B N` partitions `[0, N)` into fixed-width `B` tiles plus the exact `N % B` tail
     remainder (`stripCoverage`, `stripMine_sound` — requiring **no algebraic law** because visit
     order is preserved).
   - `TilePlan` (`List (List (List Nat))`), `coversAxis`, `planOk`, `tiledCart`, and witness-bounded
     `tileGate : Transform.CertifiedGate TilePlan TilePlan` certify arbitrary multi-axis strip-mine
     + loop-interchange schedules under `RightComm` / `CommMonoidLaw`.

3. **Two Distinct Verified Consumers (Rule-of-Two)**:
   - **Consumer 1 (`evalTiledBuffer2D?` / `evalGatedBuffer2D?`)**: Hoists a single `UInt64` entry
     bounds check `AffineIdx2D.checkU64` over a flat `Array UInt64` buffer and executes a
     2D rectangular (`tile2DFold`, normalizing zero tile widths to `1`) or `tileGate`-checked
     `TilePlan` reduction with total `buf.getD` inner reads, proved equal to the per-element
     checked `refBuffer2D?` (including exact `none` failure equivalence!).
   - **Consumer 2 (`gemmMatrixGated` & `evalFlatGemmU64?`)**: Bridges `tileGate`-checked K-axis
     tiling and hoisted `UInt64` row-major buffer checks directly to `TiledMatmul.matmulRef`.
-/

namespace LeanNative.Dataflow

/-! ## 1. N-Dimensional & Wraparound-Free `UInt64` Affine Bounds Hoisting -/

/-- `(stride, extent)` pairs specifying an N-dimensional box `∏ₖ [0, nₖ)` with affine strides `sₖ`. -/
abbrev Dims := List (Nat × Nat)

/-- Word-level `(stride, extent)` pairs in `UInt64`. -/
abbrev DimsU64 := List (UInt64 × UInt64)

def dimsOfU64 (ds : DimsU64) : Dims :=
  ds.map fun p => (p.1.toNat, p.2.toNat)

/-- Maximum offset `∑ₖ sₖ * (nₖ - 1)` reached inside a non-empty box `ds`. -/
def reach : Dims → Nat
  | [] => 0
  | (s, n) :: ds => s * (n - 1) + reach ds

/-- Affine dot product `∑ₖ sₖ * iₖ`. -/
def dot : Dims → List Nat → Nat
  | [], _ | _, [] => 0
  | (s, _) :: ds, i :: is => s * i + dot ds is

/-- Pointwise membership `is ∈ ∏ₖ [0, nₖ)` matching dimension arity. -/
def InBox : Dims → List Nat → Prop
  | [], [] => True
  | (_, n) :: ds, i :: is => i < n ∧ InBox ds is
  | _, _ => False

/-- Sharp N-dimensional entry bounds guard: holds iff either some axis is empty (`0` iterations)
or the corner offset `base + reach ds` lies strictly below `len`. -/
def checkBounds (base : Nat) (ds : Dims) (len : Nat) : Bool :=
  ds.any (·.2 == 0) || decide (base + reach ds < len)

/-- Overflow-free `UInt64` remaining-room check: verifies `s * (n - 1) ≤ room` via `n - 1 ≤ room / s`
before subtracting `s * (n - 1)` from `room`. Assumes `n ≥ 1` on every axis (empty axes are
short-circuited by `checkBoundsU64`). -/
def fitsU64 : DimsU64 → UInt64 → Bool
  | [], _ => true
  | (s, n) :: ds, room =>
    (if s == 0 then true else decide (n - (1 : UInt64) ≤ room / s)) &&
      fitsU64 ds (room - s * (n - (1 : UInt64)))

/-- Wraparound-free `UInt64` affine bounds guard equivalent to `checkBounds` over `Nat`. -/
def checkBoundsU64 (base : UInt64) (ds : DimsU64) (len : UInt64) : Bool :=
  ds.any (·.2 == 0) || (decide (base < len) && fitsU64 ds (len - (1 : UInt64) - base))

/-- Word-level affine dot product `∑ₖ sₖ * iₖ` in `UInt64`. -/
def dotU64 : DimsU64 → List UInt64 → UInt64
  | [], _ | _, [] => 0
  | (s, _) :: ds, i :: is => s * i + dotU64 ds is

/-- Buggy `UInt64` bounds guard that multiplies in modular `2^64` arithmetic without division-room
checks (`FALSE_GOAL` mutant refuted in `AffineNestSoundness`). -/
def buggyWrappingBoundsU64 (base stride extent len : UInt64) : Bool :=
  extent == 0 || decide (base + stride * (extent - 1) < len)

/-- 2D affine index descriptor `base + strideI * i + strideJ * j`. -/
structure AffineIdx2D where
  base    : UInt64
  strideI : UInt64
  strideJ : UInt64
  deriving Repr, DecidableEq, Inhabited

def AffineIdx2D.idxNat (x : AffineIdx2D) (i j : Nat) : Nat :=
  x.base.toNat + (x.strideI.toNat * i + x.strideJ.toNat * j)

def AffineIdx2D.idxU64 (x : AffineIdx2D) (i j : UInt64) : UInt64 :=
  x.base + (x.strideI * i + x.strideJ * j)

def AffineIdx2D.dimsU64 (x : AffineIdx2D) (M N : UInt64) : DimsU64 :=
  [(x.strideI, M), (x.strideJ, N)]

def AffineIdx2D.checkNat (x : AffineIdx2D) (M N len : Nat) : Bool :=
  checkBounds x.base.toNat [(x.strideI.toNat, M), (x.strideJ.toNat, N)] len

def AffineIdx2D.checkU64 (x : AffineIdx2D) (M N len : UInt64) : Bool :=
  checkBoundsU64 x.base (x.dimsU64 M N) len

/-! ## 2. Fixed-Width Strip-Mining, 2D Interchange & N-D Permutation Tiling -/

/-- Fixed-width `B` strip bounds partitioning `[0, N)` into `(N + B - 1) / B` contiguous tiles
`[t * B, min N ((t + 1) * B))`, preserving the exact `N % B` tail remainder. -/
def stripBounds (B N : Nat) : List (Nat × Nat) :=
  (List.range ((N + B - 1) / B)).map fun t => (t * B, min N ((t + 1) * B))

/-- Fixed-width `B` 1D strip-mined fold over `[0, N)` (order-preserving, no monoid law required). -/
def stripMineFold {β : Type} (B N : Nat) (step : β → Nat → β) (init : β) : β :=
  (stripBounds B N).foldl (fun acc b => (rangeChunk b).foldl step acc) init

/-- Buggy 1D strip-mining that drops the non-divisible `N % B` tail tile (`FALSE_GOAL` mutant). -/
def buggyDropTailStripFold {β : Type} (B N : Nat) (step : β → Nat → β) (init : β) : β :=
  (List.range (N / B)).foldl (fun acc t => (List.range' (t * B) B).foldl step acc) init

/-- Reference row-major 2D fold `for i in 0..M: for j in 0..N: acc := op acc (f i j)`. -/
def rowMajorFold {α : Type} (M N : Nat) (op : α → α → α) (init : α)
    (f : Nat → Nat → α) : α :=
  (List.range M).foldl (fun acc i =>
    (List.range N).foldl (fun accInner j => op accInner (f i j)) acc) init

/-- Interchanged column-major 2D fold `for j in 0..N: for i in 0..M: acc := op acc (f i j)`. -/
def interchange2DFold {α : Type} (M N : Nat) (op : α → α → α) (init : α)
    (f : Nat → Nat → α) : α :=
  (List.range N).foldl (fun acc j =>
    (List.range M).foldl (fun accInner i => op accInner (f i j)) acc) init

/-- N-dimensional Cartesian product of coordinate lists (`∏ₖ xsₖ` in lexicographic order). -/
def cart {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (cart rest).map (x :: ·)

/-- Canonical untiled lexicographic coordinate schedule for box `ns = [n₀, n₁, …]`. -/
def boxOrder (ns : List Nat) : List (List Nat) :=
  cart (ns.map List.range)

/-- Tiled N-dimensional schedule: outer Cartesian product over per-axis tile lists, inner Cartesian
product over coordinates within each tile (`for tile in ∏ axisTiles: for pt in ∏ tile`). -/
def tiledCart {α : Type} (css : List (List (List α))) : List (List α) :=
  (cart css).flatMap cart

/-- An untrusted multi-axis tile schedule: for each axis, a list of coordinate strips. -/
abbrev TilePlan := List (List (List Nat))

/-- Verify that the flattened strips of one axis equal `List.range n` exactly (no dropped or
duplicated indices). -/
def coversAxis (n : Nat) (strips : List (List Nat)) : Bool :=
  strips.flatten == List.range n

/-- Decidable certificate validator for an N-dimensional `TilePlan` against extents `ns`. -/
def planOk : List Nat → TilePlan → Bool
  | [], [] => true
  | n :: ns, strips :: rest => coversAxis n strips && planOk ns rest
  | _, _ => false

/-- Canonical fixed-width `TilePlan` using tile widths `bs` across extents `ns`. -/
def canonicalTilePlan (bs ns : List Nat) : TilePlan :=
  (bs.zip ns).map fun (b, n) =>
    let w := if b == 0 then 1 else b
    (stripBounds w n).map rangeChunk

/-- Fallback untiled `TilePlan` (one full strip `List.range n` per axis). -/
def untiledPlan (ns : List Nat) : TilePlan :=
  ns.map fun n => [List.range n]

/-- Total witness size of a `TilePlan` (bounding untrusted solver proposals). -/
def tilePlanSize (p : TilePlan) : Nat :=
  p.foldl (fun acc axis => acc + 1 + axis.foldl (fun a s => a + 1 + s.length) 0) 0

/-- Witness-size-bounded `CertifiedGate` validating an untrusted `TilePlan` against box `ns`. -/
def tileGate (ns : List Nat) (budget : Nat) : Transform.CertifiedGate TilePlan TilePlan where
  maxWitnessSize := budget
  witnessSize := tilePlanSize
  check _ w cand := cand == w && planOk ns cand

/-- Execute a `TilePlan` left-fold over step `step : β → List Nat → β`. -/
def evalTilePlan {β : Type} (p : TilePlan) (step : β → List Nat → β) (init : β) : β :=
  (tiledCart p).foldl step init

/-- Execute an untrusted `cand : TilePlan` behind `tileGate` with automatic fallback to `untiledPlan ns`. -/
def evalGatedTilePlan {β : Type} (ns : List Nat) (budget : Nat) (cand : TilePlan)
    (step : β → List Nat → β) (init : β) : β :=
  let checked := (tileGate ns budget).withFallback (untiledPlan ns) cand cand
  evalTilePlan checked step init

/-- 2D rectangular `(BM × BN)` tiled reduction over `[0, M) × [0, N)`. -/
def tile2DFold {α : Type} (BM BN M N : Nat) (op : α → α → α) (init : α)
    (f : Nat → Nat → α) : α :=
  (stripBounds BM M).foldl (fun acc bi =>
    (stripBounds BN N).foldl (fun accT bj =>
      (rangeChunk bi).foldl (fun accI i =>
        (rangeChunk bj).foldl (fun accJ j => op accJ (f i j)) accI) accT) acc) init

/-! ## 3. Consumer 1 & Consumer 2 (Hoisted-Bounds 2D Tiled Buffer Reader & Gated 3D/Flat GEMM) -/

/-- Reference 2D buffer reduction performing a bounds check `buf[x.idxNat i j]?` on **every**
iteration `(i, j) ∈ [0, M) × [0, N)`. -/
def refBuffer2D? (buf : Array UInt64) (x : AffineIdx2D) (M N : UInt64)
    (op : UInt64 → UInt64 → UInt64) (init : UInt64) : Option UInt64 :=
  (List.range M.toNat).foldlM (fun acc i =>
    (List.range N.toNat).foldlM (fun accJ j => do
      let v ← buf[x.idxNat i j]?
      pure (op accJ v)) acc) init

/-- **Consumer 1a (`evalTiledBuffer2D?`)**: Hoists a single wraparound-free `UInt64` bounds check
`x.checkU64 M N (UInt64.ofNat buf.size)` to loop entry (when `buf.size < UInt64.size`), normalizes
zero tile widths (`BM = 0` or `BN = 0`) to `1` just like `canonicalTilePlan`, and runs
`tile2DFold wM wN` with total `buf.getD` reads inside the inner tile loop (`0` per-iteration `Option`
branches). -/
def evalTiledBuffer2D? (BM BN : Nat) (buf : Array UInt64) (x : AffineIdx2D) (M N : UInt64)
    (op : UInt64 → UInt64 → UInt64) (init : UInt64) : Option UInt64 :=
  let wM := if BM == 0 then 1 else BM
  let wN := if BN == 0 then 1 else BN
  if buf.size < UInt64.size then
    if x.checkU64 M N (UInt64.ofNat buf.size) then
      some (tile2DFold wM wN M.toNat N.toNat op init fun i j => buf.getD (x.idxNat i j) 0)
    else none
  else
    if x.checkNat M.toNat N.toNat buf.size then
      some (tile2DFold wM wN M.toNat N.toNat op init fun i j => buf.getD (x.idxNat i j) 0)
    else none

/-- **Consumer 1b (`evalGatedBuffer2D?`)**: Combines hoisted `UInt64` bounds checking with
`tileGate`-checked untrusted 2D `TilePlan` scheduling over a flat `Array UInt64` buffer. -/
def evalGatedBuffer2D? (budget : Nat) (cand : TilePlan) (buf : Array UInt64) (x : AffineIdx2D)
    (M N : UInt64) (op : UInt64 → UInt64 → UInt64) (init : UInt64) : Option UInt64 :=
  let ok :=
    if buf.size < UInt64.size then x.checkU64 M N (UInt64.ofNat buf.size)
    else x.checkNat M.toNat N.toNat buf.size
  if ok then
    some (evalGatedTilePlan [M.toNat, N.toNat] budget cand
      (fun acc coords =>
        match coords with
        | [i, j] => op acc (buf.getD (x.idxNat i j) 0)
        | _ => acc)
      init)
  else none

/-- **Consumer 2a (`gemmCellGated` / `gemmMatrixGated`)**: `tileGate`-checked K-axis tiled matrix
multiplication bridging directly to `TiledMatmul.matmulRef`. -/
def gemmCellGated (budget K : Nat) (candK : TilePlan) (A B : Matrix) (i j : Nat) : UInt64 :=
  evalGatedTilePlan [K] budget candK
    (fun acc coords =>
      match coords with
      | [k] => acc + A i k * B k j
      | _ => acc)
    0

def gemmMatrixGated (budget M N K : Nat) (candK : TilePlan) (A B : Matrix) : List (List UInt64) :=
  (List.range M).map fun i => (List.range N).map (gemmCellGated budget K candK A B i)

/-- **Consumer 2b (`evalFlatGemmU64?`)**: Flat 1D row-major `Array UInt64` GEMM hoisting wraparound-free
`UInt64` bounds checks for both `A` (`M × K`, stride `(K, 1)`) and `B` (`K × N`, stride `(N, 1)`)
once at entry and running `gemmMatrixGated` with `tileGate`-checked K-strips. -/
def evalFlatGemmU64? (budget : Nat) (candK : TilePlan) (bufA bufB : Array UInt64)
    (M N K : UInt64) : Option (List (List UInt64)) :=
  if bufA.size < UInt64.size && bufB.size < UInt64.size then
    let idxA : AffineIdx2D := { base := 0, strideI := K, strideJ := 1 }
    let idxB : AffineIdx2D := { base := 0, strideI := N, strideJ := 1 }
    let okA := K == 0 || idxA.checkU64 M K (UInt64.ofNat bufA.size)
    let okB := K == 0 || idxB.checkU64 K N (UInt64.ofNat bufB.size)
    if okA && okB then
      let matA : Matrix := fun i k => bufA.getD (idxA.idxNat i k) 0
      let matB : Matrix := fun k j => bufB.getD (idxB.idxNat k j) 0
      some (gemmMatrixGated budget M.toNat N.toNat K.toNat candK matA matB)
    else none
  else none

end LeanNative.Dataflow
