import LeanNative.IR.Types
import LeanNative.Backend.SimdChoose
import LeanNative.Backend.LLVMAst.Syntax
import LeanNative.Backend.LLVMAst.Eval

/-!
# S1 SIMD Lowering (`LeanNative.Backend.SimdLower`)

Lowers the portable S1 shapes (`v2i64 v4i64 v4i32 v8i32 v16i8 v32i8`) to real
LLVM vector instructions (`LLVMInstr.vbin`, `insertelement`,
`extractelement`, `shufflevector` plus scalar ops for reductions) and runs
them through the LLVM evaluator. This core module imports no
`LeanNative.Semantics` module (layering lint): emitters are indexed by the
LLVM `VBinOp`. The candidates offered to the frozen `Wave2Specs` contracts
(`lanewiseCand`, `shiftCand`, `extractCand`, `insertCand`, `shuffleCand`,
`reduceCand`) are these runners composed with the spec-op → `VBinOp` maps in
`LeanNative.Proofs.SimdCandidates`; agreement theorems live in
`LeanNative.Proofs.SimdLoweringProofs`.

Vector entry: operands are bound to `<N x iW>` registers in the initial
state; the shift-mask splat is built in-sequence with `insertelement` +
zero-mask `shufflevector` (no vector constants). Results are read back from
the register file with `lanesOfVal`. No `LNIRType` and no `LLVMLower` path
produce `vbin` yet.
-/

namespace LeanNative.Backend.SimdLower

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-! ## Shapes and the agg ↔ lanes bridge -/

/-- The LLVM integer width of a portable element. -/
def elemWidth : ScalarTy → Option IntWidth
  | .i8 => some .i8
  | .i32 => some .i32
  | .i64 => some .i64
  | _ => none

/-- Clamped 64-bit lane → width-`w` lane value. -/
def laneVal (w : IntWidth) (x : BitVec 64) : LLVMVal :=
  .bits w (BitVec.ofNat w.bits x.toNat)

/-- Lane list → vector value (`agg` of per-lane `bits`). -/
def vecVal (w : IntWidth) (xs : List (BitVec 64)) : LLVMVal :=
  LLVMVal.agg (xs.map (laneVal w))

/-- One vector lane back to its clamped 64-bit word. -/
def laneOfVal (_t : ScalarTy) : LLVMVal → Option (BitVec 64)
  | .bits _ v => some (BitVec.ofNat 64 v.toNat)
  | _ => none

/-- Vector value → clamped lane list; `poison` in any position rejects. -/
def lanesOfVal (t : ScalarTy) (v : LLVMVal) : Option (List (BitVec 64)) :=
  v.toList?.bind fun vs => vs.mapM (laneOfVal t)

/-- A single extracted lane (result register holds a scalar). -/
def scalarLaneOfVal (t : ScalarTy) (v : LLVMVal) : Option (BitVec 64) :=
  laneOfVal t v

/-- Lane `x` as a scalar operand at width `w`. -/
def laneOp (w : IntWidth) (x : BitVec 64) : Operand :=
  .constInt w (BitVec.ofNat w.bits x.toNat)

/-! ## Register supply and vector entry -/

/-- Temporary register names: a long fixed prefix plus `n + 1` filler
characters, so distinct indices give distinct names (by length) and no
temporary ever collides with a fixed register below (also by length). -/
def tmpName (n : Nat) : RegName :=
  "ln.simd.tmpname." ++ String.ofList (List.replicate (n + 1) 'x')

def aReg : RegName := "ln.simd.a"
def bReg : RegName := "ln.simd.b"
def cReg : RegName := "ln.simd.c"
def outReg : RegName := "ln.simd.out"
def carryReg : RegName := "ln.simd.carry"
def splatReg : RegName := "ln.simd.splat"
def maskedReg : RegName := "ln.simd.masked"
def csaXorReg : RegName := "ln.simd.csaxor"
def csaAnd1Reg : RegName := "ln.simd.csaand1"
def csaAnd2Reg : RegName := "ln.simd.csaand2"
def csaSumTmpReg : RegName := "ln.simd.csasum"
def csaDblReg : RegName := "ln.simd.csadbl"
def twoAddMidReg : RegName := "ln.simd.addmid"
def nibbleShiftReg : RegName := "ln.simd.nibsh4"
def swarOnesReg : RegName := "ln.simd.swar1s"
def swarLowReg : RegName := "ln.simd.swarlo"
def swarAddReg : RegName := "ln.simd.swaradd"
def swarOr1Reg : RegName := "ln.simd.swaror1"
def swarOr2Reg : RegName := "ln.simd.swaror2"
def swarTargetReg : RegName := "ln.simd.swartgt"
def swarXorReg : RegName := "ln.simd.swarxor"
def nibLoTblReg : RegName := "ln.simd.lotbl"
def nibHiTblReg : RegName := "ln.simd.hitbl"
def nibLoVecReg : RegName := "ln.simd.lovec"
def nibHiVecReg : RegName := "ln.simd.hivec"
def nibLoOutReg : RegName := "ln.simd.loout"
def nibHiOutReg : RegName := "ln.simd.hiout"
def nibRawReg : RegName := "ln.simd.nbraw"
def nibSh2Reg : RegName := "ln.simd.nbsh2"
def nibOneReg : RegName := "ln.simd.nbone"

/-- Splat scalar `x` into register `dst` using temporary index `tmpIdx` (`tmpName tmpIdx`) so
multi-splat instruction sequences keep strictly distinct SSA destination registers (`Nodup`). -/
def splatInstrsAt (tmpIdx : Nat) (dst : RegName) (w : IntWidth) (n : Nat) (x : BitVec 64) :
    List LLVMInstr :=
  [ .insertelement (tmpName tmpIdx) n (.int w) .constZero (laneOp w x) .i64 (.constInt .i64 0#64)
  , .shufflevector dst n n (.int w) (.reg (tmpName tmpIdx)) (.reg (tmpName tmpIdx)) (List.replicate n 0) ]

/-- Splat scalar `x` into register `dst` with the standard LLVM idiom:
`insertelement zeroinitializer, x, 0` into `tmpName 0`, then `shufflevector`
with the all-zero mask. Never a vector constant. -/
def splatInstrs (dst : RegName) (w : IntWidth) (n : Nat) (x : BitVec 64) : List LLVMInstr :=
  [ .insertelement (tmpName 0) n (.int w) .constZero (laneOp w x) .i64 (.constInt .i64 0#64)
  , .shufflevector dst n n (.int w) (.reg (tmpName 0)) (.reg (tmpName 0)) (List.replicate n 0) ]

/-! ## S1 instruction sequences -/

/-- One real vector binop: `%out = <op> <N x iW> %a, %b`. -/
def lanewiseInstrs (op : VBinOp) (w : IntWidth) (n : Nat) : List LLVMInstr :=
  [.vbin outReg op n w (.reg aReg) (.reg bReg)]

/-- Masked shift: `vbin and` with the `bits-1` splat, then the vector shift.
An unmasked amount `≥ W` would be `poison`; the masked amount never is. -/
def shiftInstrs (op : VBinOp) (t : ScalarTy) (w : IntWidth) (n : Nat) : List LLVMInstr :=
  splatInstrs splatReg w n t.shiftMask64 ++
  [ .vbin maskedReg .and_ n w (.reg bReg) (.reg splatReg)
  , .vbin outReg op n w (.reg aReg) (.reg maskedReg) ]

def extractInstr (w : IntWidth) (n i : Nat) : List LLVMInstr :=
  [.extractelement outReg n (.int w) (.reg aReg) .i64 (.constInt .i64 (BitVec.ofNat 64 i))]

def insertInstrs (w : IntWidth) (n i : Nat) (v : BitVec 64) : List LLVMInstr :=
  [.insertelement outReg n (.int w) (.reg aReg) (laneOp w v) .i64
     (.constInt .i64 (BitVec.ofNat 64 i))]

/-- Shuffle masks are printed as `i32` constants; LLVM truncates an entry
`≥ 2^32` (e.g. `i32 4294967297` reads as `1`), so such a mask has no faithful
encoding and is refused before emission. -/
def shuffleInstr (w : IntWidth) (n : Nat) (mask : List Nat) : Option (List LLVMInstr) :=
  if mask.all (fun j => decide (j < 2 ^ 32)) then
    some [.shufflevector outReg n n (.int w) (.reg aReg) (.reg bReg) mask]
  else none

/-- Scalar op for the left-fold reduction chain. Shift ops are not
reductions; they map to the scalar shift for totality and are never emitted
by `SimdCandidates.reduceCand`. -/
def reduceScalarInstr (op : VBinOp) (dst : RegName) (w : IntWidth) (a b : Operand) :
    LLVMInstr :=
  match op with
  | .add => .add dst .none w a b
  | .sub => .sub dst .none w a b
  | .mul => .mul dst .none w a b
  | .and_ => .and_ dst w a b
  | .or_ => .or_ dst w a b
  | .xor => .xor dst w a b
  | .shl => .shl dst .none w a b
  | .lshr => .lshr dst false w a b
  | .ashr => .ashr dst false w a b

/-- Register holding lane `k` after `extractelement`. -/
def extReg (k : Nat) : RegName := tmpName (2 * k)

/-- Register holding the running accumulator after lanes `0..k`. -/
def accReg (k : Nat) : RegName := tmpName (2 * k + 1)

/-- Fold lanes `k, k+1, …, k+m-1` into the accumulator: per lane one
`extractelement` and one scalar op. -/
def reduceGo (op : VBinOp) (w : IntWidth) (n : Nat) : Nat → Nat → List LLVMInstr
  | _, 0 => []
  | k, m + 1 =>
    .extractelement (extReg k) n (.int w) (.reg aReg) .i64 (.constInt .i64 (BitVec.ofNat 64 k)) ::
    reduceScalarInstr op (accReg k) w (.reg (accReg (k - 1))) (.reg (extReg k)) ::
    reduceGo op w n (k + 1) m

/-- Left-fold reduction seeded with lane `0` (exactly the fold `reduceRef?`
fixes): extract lane `0` into `accReg 0`, then fold lanes `1..n-1`. The
result is in `accReg (n - 1)`. -/
def reduceInstrs (op : VBinOp) (w : IntWidth) (n : Nat) : List LLVMInstr :=
  .extractelement (accReg 0) n (.int w) (.reg aReg) .i64 (.constInt .i64 0#64) ::
    reduceGo op w n 1 (n - 1)

/-! ## Candidate runners (the contract candidates) -/

/-- A `runCall` that never fires: lowered S1 sequences contain no calls. -/
def noCall : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
    List LLVMVal → ExecOutcome ⊕ ExecState :=
  fun _ _ _ _ _ _ => .inl (.ub "simd: unexpected call")

def runSeq (st : ExecState) (ins : List LLVMInstr) : Option ExecState :=
  match execInstrsBy noCall st ins with
  | .inr st' => some st'
  | .inl _ => none

def binInitial (w : IntWidth) (xs ys : List (BitVec 64)) : ExecState :=
  { regs := [(aReg, vecVal w xs), (bReg, vecVal w ys)] }

def unaryInitial (w : IntWidth) (xs : List (BitVec 64)) : ExecState :=
  { regs := [(aReg, vecVal w xs)] }

def readVec (t : ScalarTy) (st : ExecState) : Option (List (BitVec 64)) :=
  (lookupReg st outReg).bind (lanesOfVal t)

def readScalarAt (t : ScalarTy) (r : RegName) (st : ExecState) : Option (BitVec 64) :=
  (lookupReg st r).bind (scalarLaneOfVal t)

def readScalar (t : ScalarTy) (st : ExecState) : Option (BitVec 64) :=
  readScalarAt t outReg st

/-! ## Wave 3 Multi-Instruction Vector Kernels: Harley–Seal `3 → 2` CSA & Borrow-Free SWAR -/

/-- Initial vector state binding 3 `<N x iW>` operands `%a`, `%b`, `%c`. -/
def triInitial (w : IntWidth) (xs ys zs : List (BitVec 64)) : ExecState :=
  { regs := [(aReg, vecVal w xs), (bReg, vecVal w ys), (cReg, vecVal w zs)] }

/-- Read the secondary `carryReg` vector output of a 2-output SIMD kernel. -/
def readCarryVec (t : ScalarTy) (st : ExecState) : Option (List (BitVec 64)) :=
  (lookupReg st carryReg).bind (lanesOfVal t)

/-- Harley–Seal `3 → 2` Carry-Save Adder lowered to 5 real `<N x iW>` `LLVMInstr.vbin` ops:
writes `a ^ b ^ c` to `outReg` and `(a & b) | ((a ^ b) & c)` to `carryReg`. -/
def csaInstrs (w : IntWidth) (n : Nat) : List LLVMInstr :=
  [ .vbin csaXorReg .xor n w (.reg aReg) (.reg bReg)
  , .vbin outReg .xor n w (.reg csaXorReg) (.reg cReg)
  , .vbin csaAnd1Reg .and_ n w (.reg aReg) (.reg bReg)
  , .vbin csaAnd2Reg .and_ n w (.reg csaXorReg) (.reg cReg)
  , .vbin carryReg .or_ n w (.reg csaAnd1Reg) (.reg csaAnd2Reg) ]

/-- Lower and execute `<N x iW>` Harley–Seal `3 → 2` CSA through `LLVMAst.Eval.execInstrsBy`. -/
def runCsa (t : ScalarTy) (n : Nat) (xs ys zs : List (BitVec 64)) :
    Option (List (BitVec 64) × List (BitVec 64)) := do
  let w ← elemWidth t
  let st' ← runSeq (triInitial w xs ys zs) (csaInstrs w n)
  let s ← readVec t st'
  let c ← readCarryVec t st'
  return (s, c)

/-- Extract the SSA destination register defined by an `LLVMInstr` (if any), for SSA `Nodup` checks. -/
def instrDefReg? : LLVMInstr → Option RegName
  | .alloca d .. | .load d .. | .add d .. | .sub d .. | .mul d ..
  | .udiv d .. | .sdiv d .. | .urem d .. | .srem d ..
  | .and_ d .. | .or_ d .. | .xor d .. | .shl d .. | .lshr d .. | .ashr d ..
  | .icmp d .. | .fadd d .. | .fsub d .. | .fmul d .. | .fdiv d .. | .fcmp d ..
  | .zext d .. | .sext d .. | .trunc d .. | .bitcast d ..
  | .inttoptr d .. | .ptrtoint d .. | .getelementptr d .. | .select d ..
  | .atomicrmw d .. | .loadMonotonic d .. | .insertelement d .. | .extractelement d ..
  | .shufflevector d .. | .insertvalue d .. | .extractvalue d .. | .vbin d .. => some d
  | .call d .. => d
  | .store .. | .storeMonotonic .. => none

/-- All SSA registers defined by a lowered vector instruction sequence. -/
def instrDefs (ins : List LLVMInstr) : List RegName :=
  ins.filterMap instrDefReg?

/-- Standard 2-step ripple-carry `<N x iW>` 3-operand vector addition (`(a + b) + c`), used when
`SimdChoose.preferHarleySealCsa vectorBlocks = false` (`vectorBlocks < 8`). -/
def twoAddInstrs (w : IntWidth) (n : Nat) : List LLVMInstr :=
  [ .vbin twoAddMidReg .add n w (.reg aReg) (.reg bReg)
  , .vbin outReg .add n w (.reg twoAddMidReg) (.reg cReg) ]

/-- Harley–Seal `3 → 2` Carry-Save Adder followed by single-carry shift-add fold
(`sum + (carry + carry) = a + b + c`), using 7 strictly distinct SSA destination registers. -/
def csaFoldAddInstrs (w : IntWidth) (n : Nat) : List LLVMInstr :=
  [ .vbin csaXorReg .xor n w (.reg aReg) (.reg bReg)
  , .vbin csaSumTmpReg .xor n w (.reg csaXorReg) (.reg cReg)
  , .vbin csaAnd1Reg .and_ n w (.reg aReg) (.reg bReg)
  , .vbin csaAnd2Reg .and_ n w (.reg csaXorReg) (.reg cReg)
  , .vbin carryReg .or_ n w (.reg csaAnd1Reg) (.reg csaAnd2Reg)
  , .vbin csaDblReg .add n w (.reg carryReg) (.reg carryReg)
  , .vbin outReg .add n w (.reg csaSumTmpReg) (.reg csaDblReg) ]

/-- Cost-gated `<N x iW>` 3-operand vector accumulator lowering (`SimdChoose.preferHarleySealCsa`
consumer): emits `csaFoldAddInstrs` when `vectorBlocks ≥ 8`, else `twoAddInstrs`. -/
def lowerTriAddInstrs (vectorBlocks : Nat) (w : IntWidth) (n : Nat) : List LLVMInstr :=
  if SimdChoose.preferHarleySealCsa vectorBlocks then
    csaFoldAddInstrs w n
  else
    twoAddInstrs w n

/-- Lower and execute cost-gated `<N x iW>` 3-operand vector addition through `execInstrsBy`. -/
def runLowerTriAdd (vectorBlocks : Nat) (t : ScalarTy) (n : Nat)
    (xs ys zs : List (BitVec 64)) : Option (List (BitVec 64)) := do
  let w ← elemWidth t
  let st' ← runSeq (triInitial w xs ys zs) (lowerTriAddInstrs vectorBlocks w n)
  readVec t st'

/-- Borrow-free parallel SWAR zero-byte detector lowered to `<N x i64>` LLVM vector instructions
(`8 * N` bytes classified per vector step with zero cross-byte borrow and strictly distinct SSA
temporaries `tmpName 0` / `tmpName 1`):
`splatAt(0, 0x7F..7F)`, `splatAt(1, 0xFF..FF)`, `and`, `add`, `or`, `or`, `xor`. -/
def swarZeroByteInstrs (n : Nat) : List LLVMInstr :=
  splatInstrsAt 0 splatReg .i64 n 0x7F7F7F7F7F7F7F7F#64 ++
  splatInstrsAt 1 swarOnesReg .i64 n 0xFFFFFFFFFFFFFFFF#64 ++
  [ .vbin swarLowReg .and_ n .i64 (.reg aReg) (.reg splatReg)
  , .vbin swarAddReg .add n .i64 (.reg swarLowReg) (.reg splatReg)
  , .vbin swarOr1Reg .or_ n .i64 (.reg swarAddReg) (.reg aReg)
  , .vbin swarOr2Reg .or_ n .i64 (.reg swarOr1Reg) (.reg splatReg)
  , .vbin outReg .xor n .i64 (.reg swarOr2Reg) (.reg swarOnesReg) ]

/-- Lower and execute `<N x i64>` borrow-free SWAR zero-byte detection through `execInstrsBy`. -/
def runSwarZeroByte (n : Nat) (xs : List (BitVec 64)) : Option (List (BitVec 64)) := do
  let st' ← runSeq (unaryInitial .i64 xs) (swarZeroByteInstrs n)
  readVec .i64 st'

/-- Borrow-free parallel SWAR byte-equality detector (`target : BitVec 8`) lowered to 12 strictly
distinct-SSA `<N x i64>` LLVM vector instructions (`splat(repeatByte64 target)`, `xor`, and SWAR zero-byte). -/
def swarEqByteInstrs (n : Nat) (target : BitVec 8) : List LLVMInstr :=
  splatInstrsAt 2 swarTargetReg .i64 n (BitVec.ofNat 64 target.toNat * 0x0101010101010101#64) ++
  [ .vbin swarXorReg .xor n .i64 (.reg aReg) (.reg swarTargetReg) ] ++
  splatInstrsAt 0 splatReg .i64 n 0x7F7F7F7F7F7F7F7F#64 ++
  splatInstrsAt 1 swarOnesReg .i64 n 0xFFFFFFFFFFFFFFFF#64 ++
  [ .vbin swarLowReg .and_ n .i64 (.reg swarXorReg) (.reg splatReg)
  , .vbin swarAddReg .add n .i64 (.reg swarLowReg) (.reg splatReg)
  , .vbin swarOr1Reg .or_ n .i64 (.reg swarAddReg) (.reg swarXorReg)
  , .vbin swarOr2Reg .or_ n .i64 (.reg swarOr1Reg) (.reg splatReg)
  , .vbin outReg .xor n .i64 (.reg swarOr2Reg) (.reg swarOnesReg) ]

/-- Lower and execute `<N x i64>` borrow-free SWAR byte-equality detection through `execInstrsBy`. -/
def runSwarEqByte (n : Nat) (target : BitVec 8) (xs : List (BitVec 64)) :
    Option (List (BitVec 64)) := do
  let st' ← runSeq (unaryInitial .i64 xs) (swarEqByteInstrs n target)
  readVec .i64 st'

/-- Lower Langdale–Lemire `<N x i8>` nibble decomposition (`lo = x & 0x0F` in `outReg`,
`hi = x >> 4` in `carryReg`) to 6 strictly distinct-SSA `<N x i8>` LLVM vector instructions. -/
def nibbleDecompInstrs (n : Nat) : List LLVMInstr :=
  splatInstrsAt 0 splatReg .i8 n 0x0F#64 ++
  splatInstrsAt 1 nibbleShiftReg .i8 n 4#64 ++
  [ .vbin outReg .and_ n .i8 (.reg aReg) (.reg splatReg)
  , .vbin carryReg .lshr n .i8 (.reg aReg) (.reg nibbleShiftReg) ]

/-- Lower and execute `<N x i8>` nibble decomposition through `LLVMAst.Eval.execInstrsBy`. -/
def runNibbleDecomp (n : Nat) (xs : List (BitVec 64)) :
    Option (List (BitVec 64) × List (BitVec 64)) := do
  let st' ← runSeq (unaryInitial .i8 xs) (nibbleDecompInstrs n)
  let lo ← readVec .i8 st'
  let hi ← readCarryVec .i8 st'
  return (lo, hi)

/-- Materialize lanes `j .. j+rem-1` of a `<16 x i8>` lookup table `tbl` (packed 128-bit `Nat`)
via distinct-SSA `.insertelement` instructions (`tmpName (baseTmp + j)` for `rem > 1`, `dst` at `rem = 1`). -/
def constVec16Go (baseTmp tbl : Nat) (dst : RegName) (prev : Operand) :
    Nat → Nat → List LLVMInstr
  | _, 0 => []
  | j, 1 =>
    [.insertelement dst 16 (.int .i8) prev
       (laneOp .i8 (BitVec.ofNat 64 ((tbl >>> (j * 8)) &&& ((1 <<< 8) - 1)))) .i64
       (.constInt .i64 (BitVec.ofNat 64 j))]
  | j, rem + 2 =>
    let r := tmpName (baseTmp + j)
    .insertelement r 16 (.int .i8) prev
      (laneOp .i8 (BitVec.ofNat 64 ((tbl >>> (j * 8)) &&& ((1 <<< 8) - 1)))) .i64
      (.constInt .i64 (BitVec.ofNat 64 j)) ::
      constVec16Go baseTmp tbl dst (.reg r) (j + 1) (rem + 1)

/-- Build `<16 x i8>` lookup table `tbl` in `dst` using 16 `.insertelement` instructions starting from `.constZero`. -/
def constVec16Instrs (baseTmp : Nat) (dst : RegName) (tbl : Nat) : List LLVMInstr :=
  constVec16Go baseTmp tbl dst .constZero 0 16

/-- Per-lane dynamic `<16 x i8>` table lookup for lanes `j .. j+rem-1` of an `<n x i8>` nibble-index
vector `idxVecReg` against `<16 x i8>` table `tblReg`, writing the `<n x i8>` result to `dst`. -/
def dynLut16Go (baseTmp n : Nat) (tblReg idxVecReg dst : RegName) (prev : Operand) :
    Nat → Nat → List LLVMInstr
  | _, 0 => []
  | j, 1 =>
    let rIdx := tmpName (baseTmp + 3 * j)
    let rVal := tmpName (baseTmp + 3 * j + 1)
    [ .extractelement rIdx n (.int .i8) (.reg idxVecReg) .i64 (.constInt .i64 (BitVec.ofNat 64 j))
    , .extractelement rVal 16 (.int .i8) (.reg tblReg) .i8 (.reg rIdx)
    , .insertelement dst n (.int .i8) prev (.reg rVal) .i64 (.constInt .i64 (BitVec.ofNat 64 j)) ]
  | j, rem + 2 =>
    let rIdx := tmpName (baseTmp + 3 * j)
    let rVal := tmpName (baseTmp + 3 * j + 1)
    let rVec := tmpName (baseTmp + 3 * j + 2)
    .extractelement rIdx n (.int .i8) (.reg idxVecReg) .i64 (.constInt .i64 (BitVec.ofNat 64 j)) ::
    .extractelement rVal 16 (.int .i8) (.reg tblReg) .i8 (.reg rIdx) ::
    .insertelement rVec n (.int .i8) prev (.reg rVal) .i64 (.constInt .i64 (BitVec.ofNat 64 j)) ::
      dynLut16Go baseTmp n tblReg idxVecReg dst (.reg rVec) (j + 1) (rem + 1)

/-- Dynamic `<16 x i8>` lookup across all `n` byte lanes of `idxVecReg` into `dst`. -/
def dynLut16Instrs (baseTmp n : Nat) (tblReg idxVecReg dst : RegName) : List LLVMInstr :=
  dynLut16Go baseTmp n tblReg idxVecReg dst .constZero 0 n

/-- Complete Langdale–Lemire `<n x i8>` AND-nibble byte classifier lowered entirely to strictly
distinct-SSA `LLVMInstr`s (materializing `<16 x i8>` `loTbl` and `hiTbl`, splitting low/high nibbles,
performing dynamic `<16 x i8>` table lookups, intersecting bitplanes via `.vbin .and_`, and collapsing
`raw != 0 → 1#8, 0 → 0#8` into `outReg`). -/
def nibbleClassifyInstrs (n loTbl hiTbl : Nat) : List LLVMInstr :=
  splatInstrsAt 0 splatReg .i8 n 0x0F#64 ++
  splatInstrsAt 1 nibbleShiftReg .i8 n 4#64 ++
  splatInstrsAt 2 nibSh2Reg .i8 n 2#64 ++
  splatInstrsAt 3 nibOneReg .i8 n 1#64 ++
  constVec16Instrs 10 nibLoTblReg loTbl ++
  constVec16Instrs 30 nibHiTblReg hiTbl ++
  [ .vbin nibLoVecReg .and_ n .i8 (.reg aReg) (.reg splatReg)
  , .vbin nibHiVecReg .lshr n .i8 (.reg aReg) (.reg nibbleShiftReg) ] ++
  dynLut16Instrs 100 n nibLoTblReg nibLoVecReg nibLoOutReg ++
  dynLut16Instrs 200 n nibHiTblReg nibHiVecReg nibHiOutReg ++
  [ .vbin nibRawReg .and_ n .i8 (.reg nibLoOutReg) (.reg nibHiOutReg)
  , .vbin (tmpName 300) .lshr n .i8 (.reg nibRawReg) (.reg nibbleShiftReg)
  , .vbin (tmpName 301) .or_ n .i8 (.reg nibRawReg) (.reg (tmpName 300))
  , .vbin (tmpName 302) .lshr n .i8 (.reg (tmpName 301)) (.reg nibSh2Reg)
  , .vbin (tmpName 303) .or_ n .i8 (.reg (tmpName 301)) (.reg (tmpName 302))
  , .vbin (tmpName 304) .lshr n .i8 (.reg (tmpName 303)) (.reg nibOneReg)
  , .vbin (tmpName 305) .or_ n .i8 (.reg (tmpName 303)) (.reg (tmpName 304))
  , .vbin outReg .and_ n .i8 (.reg (tmpName 305)) (.reg nibOneReg) ]

/-- Execute the full `<n x i8>` AND-nibble byte-classifier `LLVMInstr` sequence through
`LLVMAst.Eval.execInstrsBy` (`runSeq` + `readVec .i8`, zero external table lookup). -/
def runNibbleClassify (n loTbl hiTbl : Nat) (xs : List (BitVec 64)) :
    Option (List (BitVec 64)) := do
  let st' ← runSeq (unaryInitial .i8 xs) (nibbleClassifyInstrs n loTbl hiTbl)
  readVec .i8 st'

/-- Parallel `<n x i64>` SWAR 64-bit population-count (`popcount64`) vector kernel lowered entirely
to strictly distinct-SSA `LLVMInstr`s (`splatInstrsAt 60..67` + 12 `<n x i64>` `.vbin` operations),
writing per-lane popcounts `[0..64]` into `outReg`. -/
def swarPopcount64VecInstrs (n : Nat) : List LLVMInstr :=
  splatInstrsAt 60 (tmpName 310) .i64 n 1#64 ++
  splatInstrsAt 61 (tmpName 311) .i64 n 2#64 ++
  splatInstrsAt 62 (tmpName 312) .i64 n 4#64 ++
  splatInstrsAt 63 (tmpName 313) .i64 n 56#64 ++
  splatInstrsAt 64 (tmpName 314) .i64 n 0x5555555555555555#64 ++
  splatInstrsAt 65 (tmpName 315) .i64 n 0x3333333333333333#64 ++
  splatInstrsAt 66 (tmpName 316) .i64 n 0x0F0F0F0F0F0F0F0F#64 ++
  splatInstrsAt 67 (tmpName 317) .i64 n 0x0101010101010101#64 ++
  [ .vbin (tmpName 320) .lshr n .i64 (.reg aReg) (.reg (tmpName 310))
  , .vbin (tmpName 321) .and_ n .i64 (.reg (tmpName 320)) (.reg (tmpName 314))
  , .vbin (tmpName 322) .sub  n .i64 (.reg aReg) (.reg (tmpName 321))
  , .vbin (tmpName 323) .and_ n .i64 (.reg (tmpName 322)) (.reg (tmpName 315))
  , .vbin (tmpName 324) .lshr n .i64 (.reg (tmpName 322)) (.reg (tmpName 311))
  , .vbin (tmpName 325) .and_ n .i64 (.reg (tmpName 324)) (.reg (tmpName 315))
  , .vbin (tmpName 326) .add  n .i64 (.reg (tmpName 323)) (.reg (tmpName 325))
  , .vbin (tmpName 327) .lshr n .i64 (.reg (tmpName 326)) (.reg (tmpName 312))
  , .vbin (tmpName 328) .add  n .i64 (.reg (tmpName 326)) (.reg (tmpName 327))
  , .vbin (tmpName 329) .and_ n .i64 (.reg (tmpName 328)) (.reg (tmpName 316))
  , .vbin (tmpName 330) .mul  n .i64 (.reg (tmpName 329)) (.reg (tmpName 317))
  , .vbin outReg        .lshr n .i64 (.reg (tmpName 330)) (.reg (tmpName 313)) ]

/-- Execute `<n x i64>` vector SWAR popcount through `LLVMAst.Eval.execInstrsBy`. -/
def runSwarPopcount64Vec (n : Nat) (xs : List (BitVec 64)) : Option (List (BitVec 64)) := do
  let st' ← runSeq (unaryInitial .i64 xs) (swarPopcount64VecInstrs n)
  readVec .i64 st'

end LeanNative.Backend.SimdLower
