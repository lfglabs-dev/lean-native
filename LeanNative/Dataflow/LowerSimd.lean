import LeanNative.Dataflow.Lower
import LeanNative.Certs.F2Simd

namespace LeanNative.Dataflow

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.SimdChoose LeanNative.Backend.SimdLower
open LeanNative.Certs.F2Simd

/-- Policy in saved scalar multiplies, independent of the profile and proposal.
Only the square is vectorized. The reduction and incomplete tail stay scalar. -/
def payoffThreshold : Nat := 6

def squareSize : DataflowPlan → Nat
  | .fusedMapReduce n _ .square .u64Add => n.toNat
  | _ => 0

/-- Search full blocks for the first profitable prefix. One past the available
blocks denotes exhaustion, including when there are no complete blocks. -/
def payoffPrefix (n : Nat) : Nat :=
  chooseLanes (n / 4 + 1) payoffThreshold 1 4

/-- The only certified shape is four lanes. Zero declines specialization.
Profile-only calls query the minimum profitable workload (two blocks).
Lowering always supplies the actual plan size. -/
def chosenWidth (h : HardwareProfile) (n : Nat := 8) : Nat :=
  if 4 ≤ h.simdLanes && payoffPrefix n ≤ n / 4 then 4 else 0

def lanesAgree (h : HardwareProfile) (requested : Nat) (n : Nat := 8) : Bool :=
  requested == chosenWidth h n && payoffThreshold ≤ expectedPayoff (n / 4) requested &&
    requested == 4 && requested ≤ h.simdLanes

def chooseScheduleLanes (h : HardwareProfile) (requested : Nat) (n : Nat := 8) : Option Nat :=
  if lanesAgree h requested n then some requested else none

def identityRoute := packLanes 2 4 id

/-- Exhaust the two-bit selector domain. Multiplication itself is verified
separately by the LLVM instruction semantics for arbitrary 64-bit inputs. -/
def f2LaneCert (route : Nat) : Bool := checkUniformSimdLanes 2 (getLane 2 route) id

def specialize (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat) : Lowered :=
  let fallback := Lowered.sequential (reify df (some p))
  if checkScheduleLegal p facts s && s == .seq && lanesAgree h requested (squareSize p) && f2LaneCert route then
    match p with
    | .fusedMapReduce n z .square .u64Add =>
      .simd (squareBody 0 n z) ⟨n, z, requested, route, lanewiseInstrs .mul .i64 requested⟩
    | _ => fallback
  else fallback

def lowerSimd (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (requested : Nat) : Lowered :=
  specialize df p facts h .seq requested identityRoute

def VectorLoop.block (v : VectorLoop) (xs : List UInt64) : Option (List UInt64) := do
  let args := (List.range v.lanes).map fun i => (xs[getLane 2 v.route i]?.getD 0).toBitVec
  let st ← runSeq (binInitial .i64 args args) v.instrs
  return (← readVec .i64 st).map UInt64.ofBitVec

def VectorLoop.run (v : VectorLoop) : List UInt64 → UInt64 → Option UInt64
  | a :: b :: c :: d :: rest, z => do
    let ys ← v.block [a,b,c,d]
    v.run rest (ys.foldl (· + ·) z)
  | tail, z => some (tail.foldl (fun acc i => acc + i*i) z)

def VectorLoop.eval (v : VectorLoop) : Option UInt64 :=
  v.run ((List.range v.n.toNat).map UInt64.ofNat) v.init

/-! ## Wave 3 Closed-Loop `LNIR0` Patterns & Plan-to-`df` Certified SIMD Lowerers -/

/-- Exhaustively certify on all 256 byte inputs (`2^8` single-lane basis reduction) that the
synthesized 128-bit `(loTbl, hiTbl)` AND-nibble lookup tables classify `targetPred` (`!= 0 ↔ pred`). -/
def f2NibblePredCert (loTbl hiTbl : Nat) (targetPred : Nat → Bool) : Bool :=
  checkUniformSimdLanes 8
    (fun b => if andNibbleByte loTbl hiTbl b != 0 then 1 else 0)
    (fun b => if targetPred b then 1 else 0)

/-- Execute certified 128-bit (`16`-byte) or 256-bit (`32`-byte) parallel AND-nibble byte
classification when `SimdChoose.preferNibbleLut` and `f2NibblePredCert` both pass; otherwise fall
back to exact per-byte `mapLanes` evaluation of `targetPred`. -/
def execCheckedNibbleClassify (use256 : Bool) (numRanges vectorBlocks : Nat)
    (loTbl hiTbl : Nat) (targetPred : Nat → Bool) (x : Nat) : Nat :=
  let numBytes := if use256 then 32 else 16
  if preferNibbleLut numRanges vectorBlocks && f2NibblePredCert loTbl hiTbl targetPred then
    let raw := if use256 then andNibbleClassify256 loTbl hiTbl x else andNibbleClassify128 loTbl hiTbl x
    mapLanes 8 numBytes (fun v => if v != 0 then 1 else 0) raw
  else
    mapLanes 8 numBytes (fun b => if targetPred b then 1 else 0) x

/-! ### 1. Borrow-Free SWAR Zero-Byte Scan (`swarZeroRefBody` → `swarZeroOptBody` + `<4 x i64>` SIMD) -/

/-- Emit 8 unrolled byte-zero MSB checks on var `0` (`i`), accumulating the 64-bit MSB mask into `accVar`. -/
def emitUnrolledByteZeroGo (ffVar zeroVar : VarId) : Nat → Nat → VarId → (VarId → Code) → Code
  | 0, _, accVar, k => k accVar
  | rem + 1, byteIdx, accVar, k =>
    let base := 20 + 6 * byteIdx
    litWord base (UInt64.ofNat (8 * byteIdx)) <|
    .letOp (base + 1) (.scalar .i64) (.lshr .i64) [0, base] <|
    .letOp (base + 2) (.scalar .i64) (.band .i64) [base + 1, ffVar] <|
    .letOp (base + 3) (.scalar .i1) (.eq .i64) [base + 2, zeroVar] <|
    litWord (base + 4) (UInt64.ofNat (1 <<< (8 * byteIdx + 7))) <|
    .letOp (base + 5) (.scalar .i64) (.select .i64) [base + 3, base + 4, zeroVar] <|
    let nextAcc := 80 + byteIdx
    .letOp nextAcc (.scalar .i64) (.bor .i64) [accVar, base + 5] <|
      emitUnrolledByteZeroGo ffVar zeroVar rem (byteIdx + 1) nextAcc k

/-- Reference scalar loop scanning `i ∈ [0, hi)` and computing the 8-lane per-byte zero-MSB mask
of `i` by testing all 8 bytes individually (61 taken-arm `letLit`/`letOp` bindings per iteration). -/
def swarZeroRefLoop (hi : UInt64) : Code :=
  litWord 2 hi <|
    .guard (.wordUlt .i64 0 2)
      (litWord 10 0xFF <|
       litWord 11 0 <|
       emitUnrolledByteZeroGo 10 11 8 0 11 fun maskVar =>
         .letOp 90 (.scalar .i64) (.add .i64) [1, maskVar] <|
         litWord 91 1 <|
         .letOp 92 (.scalar .i64) (.add .i64) [0, 91] (.jmp 0 [92, 90]))
      (.ret 1)

def swarZeroRefBody (hi init : UInt64) : Code :=
  .jp 0 loopParams (swarZeroRefLoop hi) (litWord 7 0 (litWord 8 init (.jmp 0 [7, 8])))

/-- Borrow-free SWAR loop computing `swarZeroByteMask64 i` across all 8 bytes in parallel
(`~~~((((i &&& 0x7F..7F) + 0x7F..7F) ||| i) ||| 0x7F..7F)`, 9 taken-arm `letLit`/`letOp` bindings per iteration). -/
def swarZeroOptLoop (hi : UInt64) : Code :=
  litWord 2 hi <|
    .guard (.wordUlt .i64 0 2)
      (litWord 3 0x7F7F7F7F7F7F7F7F <|
       .letOp 4 (.scalar .i64) (.band .i64) [0, 3] <|
       .letOp 5 (.scalar .i64) (.add .i64) [4, 3] <|
       .letOp 6 (.scalar .i64) (.bor .i64) [5, 0] <|
       .letOp 9 (.scalar .i64) (.bor .i64) [6, 3] <|
       .letOp 10 (.scalar .i64) (.not .i64) [9] <|
       .letOp 11 (.scalar .i64) (.add .i64) [1, 10] <|
       litWord 12 1 <|
       .letOp 13 (.scalar .i64) (.add .i64) [0, 12] (.jmp 0 [13, 11]))
      (.ret 1)

def swarZeroOptBody (hi init : UInt64) : Code :=
  .jp 0 loopParams (swarZeroOptLoop hi) (litWord 7 0 (litWord 8 init (.jmp 0 [7, 8])))

/-- Constructor-only header extractor for `swarZeroRefBody` (zero value `decEq`s before `exactEq`). -/
def extractSwarZeroHeader? : Code → Option (UInt64 × UInt64)
  | .jp _ _ (.letLit _ _ (.word _ hiBv) _)
      (.letLit _ _ (.word _ _)
        (.letLit _ _ (.word _ initBv) _)) =>
    some (UInt64.ofBitVec hiBv, UInt64.ofBitVec initBv)
  | _ => none

/-- Exact structural recognizer tying `df` to `swarZeroRefBody hi init` (rejects unrelated `df`). -/
def matchSwarZeroRef? (df : Code) : Option (UInt64 × UInt64) :=
  match extractSwarZeroHeader? df with
  | some (hi, init) =>
    if Code.exactEq df (swarZeroRefBody hi init) then some (hi, init) else none
  | none => none

/-- Lower a recognized `swarZeroRefBody hi init` declaration body `df` to `.simd (swarZeroOptBody hi init) v`
carrying `<4 x i64>` `swarZeroByteInstrs 4` when hardware lane width and payoff gates pass;
rejects any non-matching `df` (e.g. `.ret 0`) or unprofitable shape to `.sequential df`. -/
def lowerSwarZeroSimd (df : Code) (h : HardwareProfile) (requested : Nat := 4) : Lowered :=
  match matchSwarZeroRef? df with
  | none => .sequential df
  | some (hi, init) =>
    if lanesAgree h requested hi.toNat && f2LaneCert identityRoute then
      .simd (swarZeroOptBody hi init) ⟨hi, init, requested, identityRoute, swarZeroByteInstrs requested⟩
    else
      .sequential df

/-- Execute one `<lanes x i64>` `VectorLoop` block of `lowerSwarZeroSimd` through the real LLVM
vector interpreter (`SimdLower.runSeq (unaryInitial .i64 ...)`). -/
def VectorLoop.swarZeroBlock (v : VectorLoop) (xs : List UInt64) : Option (List UInt64) := do
  let args := (List.range v.lanes).map fun i => (xs[getLane 2 v.route i]?.getD 0).toBitVec
  let st ← runSeq (unaryInitial .i64 args) v.instrs
  return (← readVec .i64 st).map UInt64.ofBitVec

def VectorLoop.runSwarZero (v : VectorLoop) : List UInt64 → UInt64 → Option UInt64
  | [], z => some z
  | a :: b :: c :: d :: rest, z => do
    let ys ← v.swarZeroBlock [a, b, c, d]
    v.runSwarZero rest (ys.foldl (· + ·) z)
  | tail, z => do
    let padded := tail ++ List.replicate (4 - tail.length) 0
    let ys ← v.swarZeroBlock padded
    return (ys.take tail.length).foldl (· + ·) z

/-- Evaluate every iteration `[0 .. v.n)` of a lowered SWAR `VectorLoop` exclusively through `v.instrs`. -/
def VectorLoop.evalSwarZero (v : VectorLoop) : Option UInt64 :=
  v.runSwarZero ((List.range v.n.toNat).map UInt64.ofNat) v.init

/-! ### 2. Universal AND-Nibble Byte Classifier (`nibbleClassifyRefBody` → `nibbleClassifyOptBody` + `<N x i8>` SIMD) -/

/-- Emit OR-chained byte-equality comparisons `(bVar == c)` across `allowedBytes`. -/
def emitAllowedBytesOrGo (bVar oneVar : VarId) : List UInt8 → Nat → VarId → (VarId → Code) → Code
  | [], _, accVar, k => k accVar
  | c :: rest, idx, accVar, k =>
    let base := 20 + 3 * idx
    litWord base (UInt64.ofNat c.toNat) <|
    .letOp (base + 1) (.scalar .i1) (.eq .i64) [bVar, base] <|
    .letOp (base + 2) (.scalar .i64) (.select .i64) [base + 1, oneVar, accVar] <|
      emitAllowedBytesOrGo bVar oneVar rest (idx + 1) (base + 2) k

/-- Extract the byte literal list from an `emitAllowedBytesOrGo` chain. -/
def extractAllowedBytesGo : Code → List UInt8
  | .letLit _ (.scalar .i64) (.word .i64 cBv)
      (.letOp _ (.scalar .i1) (.eq .i64) _
        (.letOp _ (.scalar .i64) (.select .i64) _ rest)) =>
    if cBv.toNat < 256 then UInt8.ofNat cBv.toNat :: extractAllowedBytesGo rest else []
  | _ => []

/-- Reference scalar byte-predicate loop scanning `i ∈ [0, hi)` and testing `(i &&& 0xFF) ∈ allowedBytes`
via `|allowedBytes|` sequential equality comparisons per iteration. -/
def nibbleClassifyRefLoop (hi : UInt64) (allowedBytes : List UInt8) : Code :=
  litWord 2 hi <|
    .guard (.wordUlt .i64 0 2)
      (litWord 10 0xFF <|
       .letOp 11 (.scalar .i64) (.band .i64) [0, 10] <|
       litWord 12 0 <|
       litWord 13 1 <|
       emitAllowedBytesOrGo 11 13 allowedBytes 0 12 fun hitVar =>
         let tailBase := 20 + 3 * allowedBytes.length
         .letOp tailBase (.scalar .i64) (.add .i64) [1, hitVar] <|
         .letOp (tailBase + 1) (.scalar .i64) (.add .i64) [0, 13]
           (.jmp 0 [tailBase + 1, tailBase]))
      (.ret 1)

def nibbleClassifyRefBody (hi init : UInt64) (allowedBytes : List UInt8) : Code :=
  .jp 0 loopParams (nibbleClassifyRefLoop hi allowedBytes)
    (litWord 7 0 (litWord 8 init (.jmp 0 [7, 8])))

/-- Constant-time 2-table AND-nibble `LNIR0` loop body (splitting each 128-bit table into low/high
64-bit words indexed by `nib &&& 7` and selected by `nib &&& 8`). -/
def nibbleClassifyOptLoop (hi : UInt64) (loTbl hiTbl : Nat) : Code :=
  let loLo := UInt64.ofNat (loTbl &&& ((1 <<< 64) - 1))
  let loHi := UInt64.ofNat ((loTbl >>> 64) &&& ((1 <<< 64) - 1))
  let hiLo := UInt64.ofNat (hiTbl &&& ((1 <<< 64) - 1))
  let hiHi := UInt64.ofNat ((hiTbl >>> 64) &&& ((1 <<< 64) - 1))
  litWord 2 hi <|
    .guard (.wordUlt .i64 0 2)
      (litWord 10 0x0F <|
       litWord 11 4 <|
       litWord 12 7 <|
       litWord 13 8 <|
       litWord 14 3 <|
       litWord 15 0xFF <|
       litWord 16 0 <|
       litWord 17 loLo <|
       litWord 18 loHi <|
       litWord 19 hiLo <|
       litWord 20 hiHi <|
       -- Low nibble lookup: `loNib = i & 0x0F`
       .letOp 21 (.scalar .i64) (.band .i64) [0, 10] <|
       .letOp 22 (.scalar .i64) (.band .i64) [21, 12] <|
       .letOp 23 (.scalar .i64) (.shl .i64) [22, 14] <|
       .letOp 24 (.scalar .i64) (.band .i64) [21, 13] <|
       .letOp 25 (.scalar .i64) (.select .i64) [24, 18, 17] <|
       .letOp 26 (.scalar .i64) (.lshr .i64) [25, 23] <|
       -- High nibble lookup: `hiNib = (i >> 4) & 0x0F`
       .letOp 27 (.scalar .i64) (.lshr .i64) [0, 11] <|
       .letOp 28 (.scalar .i64) (.band .i64) [27, 10] <|
       .letOp 29 (.scalar .i64) (.band .i64) [28, 12] <|
       .letOp 30 (.scalar .i64) (.shl .i64) [29, 14] <|
       .letOp 31 (.scalar .i64) (.band .i64) [28, 13] <|
       .letOp 32 (.scalar .i64) (.select .i64) [31, 20, 19] <|
       .letOp 33 (.scalar .i64) (.lshr .i64) [32, 30] <|
       -- Intersect bitplanes and collapse `!= 0 -> 1`
       litWord 38 1 <|
       .letOp 34 (.scalar .i64) (.band .i64) [26, 33] <|
       .letOp 35 (.scalar .i64) (.band .i64) [34, 15] <|
       .letOp 36 (.scalar .i64) (.select .i64) [35, 38, 16] <|
       .letOp 37 (.scalar .i64) (.add .i64) [1, 36] <|
       .letOp 39 (.scalar .i64) (.add .i64) [0, 38] (.jmp 0 [39, 37]))
      (.ret 1)

def nibbleClassifyOptBody (hi init : UInt64) (loTbl hiTbl : Nat) : Code :=
  .jp 0 loopParams (nibbleClassifyOptLoop hi loTbl hiTbl)
    (litWord 7 0 (litWord 8 init (.jmp 0 [7, 8])))

/-- Constructor-only header extractor for `nibbleClassifyRefBody`. -/
def extractNibbleClassifyHeader? : Code → Option (UInt64 × UInt64 × Code)
  | .jp _ _
      (.letLit _ _ (.word _ hiBv)
        (.guard _
          (.letLit _ _ _ (.letOp _ _ _ _ (.letLit _ _ _ (.letLit _ _ _ chain)))) _))
      (.letLit _ _ (.word _ _)
        (.letLit _ _ (.word _ initBv) _)) =>
    some (UInt64.ofBitVec hiBv, UInt64.ofBitVec initBv, chain)
  | _ => none

/-- Exact structural recognizer tying `df` to `nibbleClassifyRefBody hi init allowedBytes`. -/
def matchNibbleClassifyRef? (df : Code) : Option (UInt64 × UInt64 × List UInt8) :=
  match extractNibbleClassifyHeader? df with
  | some (hi, init, chain) =>
    let bs := extractAllowedBytesGo chain
    if !bs.isEmpty && Code.exactEq df (nibbleClassifyRefBody hi init bs) then
      some (hi, init, bs)
    else none
  | none => none

/-- Byte-set membership predicate for `allowedBytes`. -/
def allowedBytesPred (allowedBytes : List UInt8) (b : Nat) : Bool :=
  allowedBytes.any fun c => (b &&& 0xFF) == c.toNat

/-- Synthesize 128-bit `(loTbl, hiTbl)` by partitioning distinct high nibbles across up to 8 bitplanes. -/
def synthNibbleTables? (allowedBytes : List UInt8) : Option (Nat × Nat) :=
  let hiNibs := (allowedBytes.map fun c => c.toNat >>> 4).eraseDups
  if hiNibs.length ≤ 8 then
    let loPred (plane nib : Nat) : Bool :=
      match hiNibs[plane]? with
      | some h => allowedBytes.any fun c => (c.toNat >>> 4) == h && (c.toNat &&& 0x0F) == nib
      | none => false
    let hiPred (plane nib : Nat) : Bool :=
      match hiNibs[plane]? with
      | some h => nib == h
      | none => false
    some (synthNibbleTbl128 loPred, synthNibbleTbl128 hiPred)
  else none

/-- Lower a recognized `nibbleClassifyRefBody hi init allowedBytes` body `df` to
`.simd (nibbleClassifyOptBody hi init loTbl hiTbl) v` carrying `SimdLower.nibbleClassifyInstrs`
(with full `<16 x i8>` `(loTbl, hiTbl)` table lookup, bitplane `AND`, and `!= 0 -> 1` normalization
in the emitted `LLVMInstr`s!) when `preferNibbleLut` and the 256-byte `f2NibblePredCert` both pass;
rejects any non-matching `df` (e.g. `.ret 0`) or uncertified table to `.sequential df`. -/
def lowerNibbleClassifySimd (df : Code) (use256 : Bool) : Lowered :=
  match matchNibbleClassifyRef? df with
  | none => .sequential df
  | some (hi, init, allowedBytes) =>
    match synthNibbleTables? allowedBytes with
    | none => .sequential df
    | some (loTbl, hiTbl) =>
      let numBytes := if use256 then 32 else 16
      let vectorBlocks := hi.toNat / numBytes
      let pred := allowedBytesPred allowedBytes
      if 0 < numBytes && preferNibbleLut allowedBytes.length vectorBlocks &&
          f2NibblePredCert loTbl hiTbl pred then
        .simd (nibbleClassifyOptBody hi init loTbl hiTbl)
          ⟨hi, init, numBytes, identityRoute, nibbleClassifyInstrs numBytes loTbl hiTbl⟩
      else
        .sequential df

/-- Execute one `<lanes x i8>` block of a lowered nibble-classifier `VectorLoop` exclusively
through `LLVMAst.Eval.execInstrsBy` on `v.instrs` (zero external table arguments). -/
def VectorLoop.nibbleBlock (v : VectorLoop) (xs : List (BitVec 64)) : Option (List UInt64) := do
  let st ← runSeq (unaryInitial .i8 xs) v.instrs
  return (← readVec .i8 st).map UInt64.ofBitVec

def VectorLoop.runNibbleGo (v : VectorLoop) : Nat → List (BitVec 64) → UInt64 → Option UInt64
  | 0, _, z => some z
  | _ + 1, [], z => some z
  | fuel + 1, xs, z =>
    if v.lanes == 0 then none
    else if v.lanes ≤ xs.length then do
      let chunk := xs.take v.lanes
      let ys ← v.nibbleBlock chunk
      v.runNibbleGo fuel (xs.drop v.lanes) (ys.foldl (· + ·) z)
    else do
      let padded := xs ++ List.replicate (v.lanes - xs.length) 0#64
      let ys ← v.nibbleBlock padded
      return (ys.take xs.length).foldl (· + ·) z

/-- Evaluate every iteration `[0 .. v.n)` of a lowered nibble-classifier `VectorLoop` exclusively
through `v.instrs` (with embedded `<16 x i8>` lookup tables). -/
def VectorLoop.evalNibbleClassify (v : VectorLoop) : Option UInt64 :=
  let bytes := (List.range v.n.toNat).map fun i => BitVec.ofNat 64 (i &&& 0xFF)
  v.runNibbleGo (v.n.toNat + 1) bytes v.init

/-! ### 3. Cost-Gated Harley–Seal CSA 3-Operand Vector Addition (`triAddRefBody` → `lowerTriAddSimd`) -/

/-- Closed 3-stream scalar accumulator loop `acc += (i + (i ^^^ 1)) + (i &&& 3)` over `i ∈ [0, hi)`. -/
def triAddRefLoop (hi : UInt64) : Code :=
  litWord 2 hi <|
    .guard (.wordUlt .i64 0 2)
      (litWord 3 1 <|
       litWord 4 3 <|
       .letOp 5 (.scalar .i64) (.bxor .i64) [0, 3] <|
       .letOp 6 (.scalar .i64) (.band .i64) [0, 4] <|
       .letOp 9 (.scalar .i64) (.add .i64) [0, 5] <|
       .letOp 10 (.scalar .i64) (.add .i64) [9, 6] <|
       .letOp 11 (.scalar .i64) (.add .i64) [1, 10] <|
       .letOp 12 (.scalar .i64) (.add .i64) [0, 3] (.jmp 0 [12, 11]))
      (.ret 1)

def triAddRefBody (hi init : UInt64) : Code :=
  .jp 0 loopParams (triAddRefLoop hi) (litWord 7 0 (litWord 8 init (.jmp 0 [7, 8])))

def matchTriAddRef? (df : Code) : Option (UInt64 × UInt64) :=
  match extractSwarZeroHeader? df with
  | some (hi, init) =>
    if Code.exactEq df (triAddRefBody hi init) then some (hi, init) else none
  | none => none

/-- Lower a recognized `triAddRefBody hi init` body `df` to `.simd (triAddRefBody hi init) v`
carrying `lowerTriAddInstrs (hi.toNat / 4) .i64 4` (selecting 7-op `csaFoldAddInstrs` when
`hi / 4 ≥ 8` and `twoAddInstrs` otherwise via `SimdChoose.preferHarleySealCsa`); rejects any
non-matching `df` (e.g. `.ret 0`) to `.sequential df`. -/
def lowerTriAddSimd (df : Code) (h : HardwareProfile) (requested : Nat := 4) : Lowered :=
  match matchTriAddRef? df with
  | none => .sequential df
  | some (hi, init) =>
    if lanesAgree h requested hi.toNat && f2LaneCert identityRoute then
      .simd (triAddRefBody hi init)
        ⟨hi, init, requested, identityRoute, lowerTriAddInstrs (hi.toNat / requested) .i64 requested⟩
    else
      .sequential df

def VectorLoop.triAddBlock (v : VectorLoop) (xs : List UInt64) : Option (List UInt64) := do
  let aArgs := (List.range v.lanes).map fun i => (xs[getLane 2 v.route i]?.getD 0).toBitVec
  let bArgs := aArgs.map (· ^^^ 1#64)
  let cArgs := aArgs.map (· &&& 3#64)
  let st ← runSeq (triInitial .i64 aArgs bArgs cArgs) v.instrs
  return (← readVec .i64 st).map UInt64.ofBitVec

def VectorLoop.runTriAdd (v : VectorLoop) : List UInt64 → UInt64 → Option UInt64
  | [], z => some z
  | a :: b :: c :: d :: rest, z => do
    let ys ← v.triAddBlock [a, b, c, d]
    v.runTriAdd rest (ys.foldl (· + ·) z)
  | tail, z => do
    let padded := tail ++ List.replicate (4 - tail.length) 0
    let ys ← v.triAddBlock padded
    return (ys.take tail.length).foldl (· + ·) z

def VectorLoop.evalTriAdd (v : VectorLoop) : Option UInt64 :=
  v.runTriAdd ((List.range v.n.toNat).map UInt64.ofNat) v.init

end LeanNative.Dataflow
