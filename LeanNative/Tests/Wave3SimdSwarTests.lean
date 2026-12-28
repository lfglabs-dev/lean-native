import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Transform.Pipeline
import LeanNative.Proofs.Passes.SimdLoopSpecializeProofs
import LeanNative.Proofs.Passes.Wave3SimdSwarRules

/-!
# Wave 3: Universal AND-Nibble SIMD Classification, Symbolic `F_2[x]` Prefix-XOR, `deltaSwap` Transpose, Harley–Seal CSA & Borrow-Free SWAR Tests
(`LeanNative.Tests.Wave3SimdSwarTests`)

Executable differential checks, LLVM vector interpreter (`LLVMAst.Eval.execInstrsBy`) tests,
`Dataflow.LowerSimd` certified gate checks, `Loop.Mach` packing checks, two-sided `FALSE_GOAL`
regression pins, and transitive `AxiomCone.auditCone` audit for Wave 3.
-/

namespace LeanNative.Tests.Wave3SimdSwarTests

open LeanNative.IR
open LeanNative.Backend.SimdChoose
open LeanNative.Backend.SimdLower
open LeanNative.Certs.F2Simd
open LeanNative.Dataflow
open LeanNative.Semantics.Wave2Specs
open LeanNative.Proofs.Passes.Wave3SimdSwarRules

-- 1. Langdale–Lemire Universal AND-Nibble 128-bit & 256-bit (`dupLut256`) JSON Structural/WS Classifier
-- Test across ASCII JSON snippet bytes: `{"k": [1, 2]}\n\t ` (mixed structural, whitespace, digits, alpha)
private def sampleJsonBytes32 : List Nat :=
  [ 0x7B, 0x22, 0x6B, 0x22, 0x3A, 0x20, 0x5B, 0x31
  , 0x2C, 0x20, 0x32, 0x5D, 0x7D, 0x0A, 0x09, 0x0D
  , 0x5C, 0x41, 0x7A, 0x30, 0x39, 0x20, 0x7B, 0x7D
  , 0x5B, 0x5D, 0x3A, 0x2C, 0x22, 0x00, 0xFF, 0x80 ]

private def packedJson128 : Nat := packLanes 8 16 (fun i => sampleJsonBytes32.getD i 0)
private def packedJson256 : Nat := packLanes 8 32 (fun i => sampleJsonBytes32.getD i 0)

#guard preferNibbleLut 6 8 == true
#guard preferNibbleLut 2 8 == false
#guard preferNibbleLut 6 1 == false
#guard f2NibblePredCert jsonLoTbl128 jsonHiTbl128 isJsonStructOrWs == true

#guard (List.range 16).all fun i =>
  let b := sampleJsonBytes32.getD i 0
  let out := getLane 8 (execCheckedNibbleClassify false 6 8 jsonLoTbl128 jsonHiTbl128 isJsonStructOrWs packedJson128) i
  out == (if isJsonStructOrWs b then 1 else 0)

#guard (List.range 32).all fun i =>
  let b := sampleJsonBytes32.getD i 0
  let out := getLane 8 (execCheckedNibbleClassify true 6 8 jsonLoTbl128 jsonHiTbl128 isJsonStructOrWs packedJson256) i
  out == (if isJsonStructOrWs b then 1 else 0)

-- Corrupting `jsonLoTbl128` fails closed in `f2NibblePredCert`, falling back cleanly in `execCheckedNibbleClassify`.
#guard f2NibblePredCert (jsonLoTbl128 ^^^ 1) jsonHiTbl128 isJsonStructOrWs == false
#guard execCheckedNibbleClassify true 6 8 (jsonLoTbl128 ^^^ 1) jsonHiTbl128 isJsonStructOrWs packedJson256 ==
  mapLanes 8 32 (fun b => if isJsonStructOrWs b then 1 else 0) packedJson256

-- 2. Symbolic `F_2[x]` Carryless Prefix-XOR (`clmul(x, -1)`), Gray Inverse & `8×8` `deltaSwap` Transpose
#guard clmulNat 8 0b01000100 (laneMask 8) &&& laneMask 8 == 0b00111100
#guard clmulNat 64 0x0001000000000100 (laneMask 64) &&& laneMask 64 == 0x0000FFFFFFFFFF00
#guard prefixXor 16 (grayDiff 16 0xBEEF) == 0xBEEF
#guard prefixXor 64 (grayDiff 64 0x9E3779B97F4A7C15) == 0x9E3779B97F4A7C15

#guard transpose8x8 0x8040201008040201 == 0x8040201008040201
#guard transpose8x8 0x00000000000000FF == 0x0101010101010101
#guard transpose8x8 (transpose8x8 0xDEADBEEFCAFEBABE) == 0xDEADBEEFCAFEBABE
#guard transpose8x8 0xDEADBEEFCAFEBABE == transpose8x8Ref 0xDEADBEEFCAFEBABE

-- 3. `SimdLower` Real LLVM Vector Lowering (`runCsa` across `v4i64`, `v8i32`, `v16i8`, `v32i8` & `runSwarZeroByte`)
#guard preferHarleySealCsa 8 == true
#guard preferHarleySealCsa 7 == false

#guard match runCsa .i64 4
    [0xFFFFFFFFFFFFFFFF#64, 0x123456789ABCDEF0#64, 0#64, 7#64]
    [0xFFFFFFFFFFFFFFFF#64, 0x0FEDCBA987654321#64, 0#64, 5#64]
    [0xFFFFFFFFFFFFFFFF#64, 0x1111111111111111#64, 1#64, 3#64] with
  | some (sums, carries) =>
    sums.length == 4 && carries.length == 4 &&
      (List.range 4).all fun i =>
        let a := [0xFFFFFFFFFFFFFFFF#64, 0x123456789ABCDEF0#64, 0#64, 7#64].getD i 0#64
        let b := [0xFFFFFFFFFFFFFFFF#64, 0x0FEDCBA987654321#64, 0#64, 5#64].getD i 0#64
        let c := [0xFFFFFFFFFFFFFFFF#64, 0x1111111111111111#64, 1#64, 3#64].getD i 0#64
        let s := sums.getD i 0#64
        let cr := carries.getD i 0#64
        bvPopcnt a + bvPopcnt b + bvPopcnt c == bvPopcnt s + 2 * bvPopcnt cr &&
          a + b + c == s + (cr <<< 1)
  | none => false

#guard (runCsa .i32 8 (List.replicate 8 0xFFFFFFFF#64) (List.replicate 8 0x55555555#64)
  (List.replicate 8 0xAAAAAAAA#64)) ==
  some (List.replicate 8 0#64, List.replicate 8 0xFFFFFFFF#64)

#guard (runCsa .i8 16 (List.replicate 16 0xFF#64) (List.replicate 16 0xFF#64)
  (List.replicate 16 0xFF#64)) ==
  some (List.replicate 16 0xFF#64, List.replicate 16 0xFF#64)

-- Borrow-free SWAR zero-byte & byte-equality across `<4 x i64>` (`32` bytes per step, including `0x0100` borrow trap!)
#guard runSwarZeroByte 4 [0x0000000000000100#64, 0x0102030405060708#64, 0#64, 0x00FF00FF00FF00FF#64] ==
  some [0x8080808080800080#64, 0#64, 0x8080808080808080#64, 0x8000800080008000#64]

#guard runSwarEqByte 2 0x3A#8 [0x3A227D2C5B203A7B#64, 0x003A003A003A003A#64] ==
  some [swarEqByteMask64 0x3A227D2C5B203A7B#64 0x3A#8, 0x0080008000800080#64]

#guard (List.range 8).all fun k =>
  (swarEqByteMask64 0x3A227D2C5B203A7B#64 0x3A#8).getLsbD (8 * k + 7) == (k == 1 || k == 7)

-- Cost-gated 3-operand vector lowering (`lowerTriAddInstrs` across `vectorBlocks < 8` & `≥ 8`)
#guard runLowerTriAdd 4 .i64 4
    [10#64, 20#64, 30#64, 0xFFFFFFFFFFFFFFFF#64]
    [1#64, 2#64, 3#64, 1#64]
    [100#64, 200#64, 300#64, 5#64] ==
  some [111#64, 222#64, 333#64, 5#64]

#guard runLowerTriAdd 16 .i64 4
    [10#64, 20#64, 30#64, 0xFFFFFFFFFFFFFFFF#64]
    [1#64, 2#64, 3#64, 1#64]
    [100#64, 200#64, 300#64, 5#64] ==
  some [111#64, 222#64, 333#64, 5#64]

#guard runLowerTriAdd 16 .i8 16
    (List.replicate 16 0xFF#64) (List.replicate 16 0x02#64) (List.replicate 16 0x03#64) ==
  some (List.replicate 16 0x04#64)

-- `Dataflow.LowerSimd` plan-to-`df` fail-closed rejection (`df = .ret 0` rejected!) & full `<16 x i8>` table-lookup `LLVMInstr` execution
private def dummyRet0 : LeanNative.IR.LNIR0.Code := .ret 0
private def zen5SimdProf : HardwareProfile := { cpuCores := 16, simdLanes := 4 }

-- Unrelated `df = .ret 0` is rejected fail-closed to `.sequential dummyRet0` by all 3 SIMD lowerers!
#guard emitsVector (lowerSwarZeroSimd dummyRet0 zen5SimdProf 4) == false
#guard emitsVector (lowerNibbleClassifySimd dummyRet0 false) == false
#guard emitsVector (lowerNibbleClassifySimd dummyRet0 true) == false
#guard emitsVector (lowerTriAddSimd dummyRet0 zen5SimdProf 4) == false

-- Distinct predicates (`JSON` vs `{0x12, 0x34}`) emit genuinely distinct `<16 x i8>` `LLVMInstr` sequences,
-- and `runNibbleClassify` executes the full lookup + bitplane `AND` + `!= 0 -> 1` collapse in `LLVMInstr`s!
private def nonRect2LoTbl128 : Nat := synthNibbleTbl128 nonRect2LoPred
private def nonRect2HiTbl128 : Nat := synthNibbleTbl128 nonRect2HiPred

#guard nibbleClassifyInstrs 16 jsonLoTbl128 jsonHiTbl128 !=
  nibbleClassifyInstrs 16 nonRect2LoTbl128 nonRect2HiTbl128

#guard runNibbleClassify 32 jsonLoTbl128 jsonHiTbl128
    (sampleJsonBytes32.map fun b => BitVec.ofNat 64 b) ==
  some (sampleJsonBytes32.map fun b => if isJsonStructOrWs b then 1#64 else 0#64)

#guard runNibbleClassify 4 nonRect2LoTbl128 nonRect2HiTbl128
    [0x12#64, 0x34#64, 0x14#64, 0x32#64] ==
  some [1#64, 1#64, 0#64, 0#64]

-- Plan-to-`df` matched loops emit `.simd` plans & evaluate every iteration `[0..n)` exclusively through `v.instrs`:
private def jsonAllowedBytes : List UInt8 :=
  [0x09, 0x0A, 0x0D, 0x20, 0x22, 0x2C, 0x3A, 0x5B, 0x5C, 0x5D, 0x7B, 0x7D]
private def nonRect6AllowedBytes : List UInt8 :=
  [0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC]

#guard match lowerSwarZeroSimd (swarZeroRefBody 19 5) zen5SimdProf 4 with
  | .simd body' v =>
    LeanNative.IR.LNIR0.Code.exactEq body' (swarZeroOptBody 19 5) &&
    emitsVector (.simd body' v) &&
    v.evalSwarZero == some ((List.range 19).foldl
      (fun acc i => acc + UInt64.ofBitVec (swarZeroByteMask64 (UInt64.ofNat i).toBitVec)) 5)
  | _ => false

#guard match lowerNibbleClassifySimd (nibbleClassifyRefBody 256 0 jsonAllowedBytes) true with
  | .simd _ v =>
    emitsVector (.simd (.ret 0) v) &&
    v.evalNibbleClassify == some ((List.range 256).foldl
      (fun acc i => acc + (if isJsonStructOrWs i then 1 else 0)) 0)
  | _ => false

#guard match lowerNibbleClassifySimd (nibbleClassifyRefBody 256 0 nonRect6AllowedBytes) false with
  | .simd _ v =>
    emitsVector (.simd (.ret 0) v) &&
    v.evalNibbleClassify == some 6
  | _ => false

#guard match lowerTriAddSimd (triAddRefBody 35 7) zen5SimdProf 4 with
  | .simd _ v =>
    v.instrs == csaFoldAddInstrs .i64 4 &&
    v.evalTriAdd == some ((List.range 35).foldl
      (fun acc i => let w := UInt64.ofNat i; acc + (w + (w ^^^ 1) + (w &&& 3))) 7)
  | _ => false

#guard match lowerTriAddSimd (triAddRefBody 16 0) zen5SimdProf 4 with
  | .simd _ v => v.instrs == twoAddInstrs .i64 4
  | _ => false

-- Live `BuildExe` `Pipeline.optimizeModule` tests:
-- (A) `WordPeephole` folds Harley–Seal Carry-Save Addition `(x ^^^ y) + ((x &&& y) <<< 1) -> x + y`
-- across `.i64` & `.i8`, while rejecting `.i1` (`shiftMask64 = 0`):
private def mkCsaAddDecl (nm : String) (s : ScalarTy) : LeanNative.IR.LNIR0.Decl :=
  { name := nm
    params := [⟨0, "x", .scalar s, false⟩, ⟨1, "y", .scalar s, false⟩]
    retTy := .scalar s
    body :=
      .letOp 2 (.scalar s) (.bxor s) [0, 1] <|
      .letOp 3 (.scalar s) (.band s) [0, 1] <|
      .letLit 4 (.scalar s) (.word s 1#64) <|
      .letOp 5 (.scalar s) (.shl s) [3, 4] <|
      .letOp 6 (.scalar s) (.add s) [2, 5] (.ret 6) }

-- (B) `WordPeephole` folds double `deltaSwap 7 0x00AA00AA00AA00AA` to `copy x`, while rejecting `m = 1 <<< 63`:
private def emitDeltaSwapChain (base x : LeanNative.IR.VarId) (k : Nat) (m : BitVec 64)
    (cont : LeanNative.IR.VarId → LeanNative.IR.LNIR0.Code) : LeanNative.IR.LNIR0.Code :=
  .letLit base (.scalar .i64) (.word .i64 (BitVec.ofNat 64 k)) <|
  .letLit (base + 1) (.scalar .i64) (.word .i64 m) <|
  .letOp (base + 2) (.scalar .i64) (.lshr .i64) [x, base] <|
  .letOp (base + 3) (.scalar .i64) (.bxor .i64) [base + 2, x] <|
  .letOp (base + 4) (.scalar .i64) (.band .i64) [base + 3, base + 1] <|
  .letOp (base + 5) (.scalar .i64) (.shl .i64) [base + 4, base] <|
  .letOp (base + 6) (.scalar .i64) (.bxor .i64) [x, base + 4] <|
  .letOp (base + 7) (.scalar .i64) (.bxor .i64) [base + 6, base + 5] (cont (base + 7))

private def mkDoubleDeltaSwapDecl (nm : String) (k : Nat) (m : BitVec 64) : LeanNative.IR.LNIR0.Decl :=
  { name := nm
    params := [⟨0, "x", .scalar .i64, false⟩]
    retTy := .scalar .i64
    body := emitDeltaSwapChain 10 0 k m fun y => emitDeltaSwapChain 20 y k m fun z => .ret z }

private def wave3LivePipelineMod : LeanNative.IR.LNIR0.Module :=
  { moduleName := "wave3_live_pipeline"
    decls :=
      [ mkCsaAddDecl "csa64" .i64
      , mkCsaAddDecl "csa8" .i8
      , mkCsaAddDecl "csa1_untouched" .i1
      , mkDoubleDeltaSwapDecl "dswap_valid" 7 0x00AA00AA00AA00AA#64
      , mkDoubleDeltaSwapDecl "dswap_overflow_untouched" 1 0x8000000000000000#64
      , { name := "swar_loop", params := [], retTy := .scalar .i64, body := swarZeroRefBody 16 0 }
      , { name := "json_nibble_loop", params := [], retTy := .scalar .i64,
          body := nibbleClassifyRefBody 256 0 jsonAllowedBytes }
      , { name := "small6_nibble_loop", params := [], retTy := .scalar .i64,
          body := nibbleClassifyRefBody 256 0 nonRect6AllowedBytes }
      , { name := "tri_add_loop", params := [], retTy := .scalar .i64, body := triAddRefBody 32 0 } ] }

private def wave3OptRes : LeanNative.IR.LNIR0.Module × List LeanNative.Transform.PassStepReceipt :=
  LeanNative.Transform.optimizeModule wave3LivePipelineMod
private def wave3OptMod : LeanNative.IR.LNIR0.Module := wave3OptRes.1

-- `csa64` & `csa8` rewrite `.letOp 6 _ (.add _) [2, 5]` -> `.letOp 6 _ (.add _) [0, 1]`;
-- `csa1_untouched` rejects CSA folding and keeps `.letOp 6 (.scalar .i1) (.add .i1) [2, 5]`!
private def hasAddArgs (args : List LeanNative.IR.VarId) : LeanNative.IR.LNIR0.Code → Bool
  | .letLit _ _ _ k | .letOp _ _ (.bxor _) _ k | .letOp _ _ (.band _) _ k
  | .letOp _ _ (.shl _) _ k | .letOp _ _ .copy _ k => hasAddArgs args k
  | .letOp 6 _ (.add _) as (.ret 6) => as == args
  | _ => false

#guard match wave3OptMod.findDecl? "csa64" with
  | some d => hasAddArgs [0, 1] d.body
  | none => false
#guard match wave3OptMod.findDecl? "csa8" with
  | some d => hasAddArgs [0, 1] d.body
  | none => false
#guard match wave3OptMod.findDecl? "csa1_untouched" with
  | some d => hasAddArgs [2, 5] d.body
  | none => false

-- `dswap_valid` folds the second `deltaSwap` to `.letOp 27 _ .copy [0]`, whereas `dswap_overflow_untouched` is untouched!
#guard match (LeanNative.Transform.WordPeephole.runDecl (mkDoubleDeltaSwapDecl "dswap_valid" 7 0x00AA00AA00AA00AA#64)).body with
  | .letLit 10 _ _ (.letLit 11 _ _ (.letOp 12 _ _ _ (.letOp 13 _ _ _ (.letOp 14 _ _ _ (.letOp 15 _ _ _
      (.letOp 16 _ _ _ (.letOp 17 _ _ _ (.letLit 20 _ _ (.letLit 21 _ _ (.letOp 22 _ _ _ (.letOp 23 _ _ _
        (.letOp 24 _ _ _ (.letOp 25 _ _ _ (.letOp 26 _ _ _ (.letOp 27 _ .copy [0] (.ret 27)))))))))))))))) => true
  | _ => false
#guard LeanNative.IR.LNIR0.Code.exactEq
  (LeanNative.Transform.WordPeephole.runDecl (mkDoubleDeltaSwapDecl "dswap_overflow_untouched" 1 0x8000000000000000#64)).body
  (mkDoubleDeltaSwapDecl "dswap_overflow_untouched" 1 0x8000000000000000#64).body

-- `SimdLoopSpecialize` fires live inside `optimizeModule` on `swar_loop` and `json_nibble_loop`
-- and collects all 3 certified `VectorLoop` plans (`swar_loop`, `json_nibble_loop`, `tri_add_loop`)!
#guard match wave3OptMod.findDecl? "swar_loop" with
  | some d => LeanNative.IR.LNIR0.Code.exactEq d.body (swarZeroOptBody 16 0)
  | none => false
#guard match wave3OptMod.findDecl? "json_nibble_loop", synthNibbleTables? jsonAllowedBytes with
  | some d, some (lo, hi) =>
    let postSimd : LeanNative.IR.LNIR0.Decl :=
      { name := "json_nibble_loop", params := [], retTy := .scalar .i64,
        body := nibbleClassifyOptBody 256 0 lo hi }
    LeanNative.IR.LNIR0.Code.exactEq d.body
      (LeanNative.Transform.WordPeephole.runDecl postSimd).body &&
    wave3OptRes.2.any (fun r =>
      r.passName == "simd-loop-specialize" && r.declName == "json_nibble_loop" && r.changed)
  | _, _ => false
#guard (LeanNative.Transform.SimdLoopSpecialize.collectSimdPlans wave3LivePipelineMod).map Prod.fst ==
  ["swar_loop", "json_nibble_loop", "small6_nibble_loop", "tri_add_loop"]

-- Scalar nibble profitability gate (`9 ≤ |allowedBytes|`): `small6_nibble_loop` (`|bs| = 6 < 9`)
-- yields a certified `<32 x i8>` `VectorLoop` plan in `collectSimdPlans` without bloating scalar `LNIR0`!
#guard !wave3OptRes.2.any (fun r =>
  r.passName == "simd-loop-specialize" && r.declName == "small6_nibble_loop" && r.changed)

-- 4. Transitive `AxiomCone` check on all Wave 3 public theorem families & `FALSE_GOAL` regressions.
def auditedWave3Roots : List Lean.Name :=
  [ ``rangeChainVectorOps_mono
  , ``preferNibbleLut_sound
  , ``preferHarleySealCsa_mono
  , ``LeanNative.Loop.Mach.laneAt_xor
  , ``LeanNative.Loop.Mach.rep_machCsaSum
  , ``LeanNative.Loop.Mach.rep_machCsaCarry
  , ``testBit_laneMask
  , ``getLane_and
  , ``testBit_getLane
  , ``packLanes_congr
  , ``packLanes_lt
  , ``eq_of_lt_of_getLane_eq
  , ``shufbByte_lt
  , ``andNibbleByte_lt
  , ``getLane_dupLut256
  , ``andNibbleClassify128_eq_mapLanes
  , ``andNibbleClassify256_eq_mapLanes
  , ``mapLanes_comp
  , ``execCheckedNibbleClassify_sound
  , ``jsonNibbleGate_accepts
  , ``testBit_prefixXor
  , ``clmulNat_eq_clmulHorner
  , ``clmulNat_allOnes_eq_prefixXor
  , ``prefixXor_grayDiff_inv
  , ``deltaSwap_isF2Linear
  , ``testBit_deltaSwap
  , ``deltaSwap_involutive
  , ``isF2Linear_comp
  , ``isF2Linear_id
  , ``transpose8x8_isF2Linear
  , ``transpose8x8Ref_isF2Linear
  , ``transpose8x8_eq_ref
  , ``transpose8x8_involutive
  , ``csa_bit_conserve
  , ``csa_popcnt_conserve
  , ``csa_toNat_exact
  , ``csa_add_eq
  , ``swarZeroByteMask64_bit_exact
  , ``swarZeroByteMask64_msb_iff
  , ``swarEqByteMask64_msb_iff
  , ``simdLower_runCsa_sound
  , ``simdLower_runCsa_popcnt_toNat_conserve
  , ``simdLower_runLowerTriAdd_sound
  , ``simdLower_runSwarZeroByte_sound
  , ``simdLower_runSwarEqByte_sound
  , ``simdLower_runNibbleDecomp_sound
  , ``simdLower_runNibbleClassify_sound
  , ``swarZeroByteInstrs_defs_nodup
  , ``swarEqByteInstrs_defs_nodup
  , ``csaInstrs_defs_nodup
  , ``lowerTriAddInstrs_defs_nodup
  , ``nibbleDecompInstrs_defs_nodup
  , ``nibbleClassifyInstrs_defs_nodup
  , ``lowerSwarZeroSimd_rejects_mismatch
  , ``lowerNibbleClassifySimd_rejects_mismatch
  , ``lowerTriAddSimd_rejects_mismatch
  , ``lowerSwarZeroSimd_emits_and_block_sound
  , ``lowerNibbleClassifySimd_emits_and_eval_sound
  , ``lowerTriAddSimd_emits_and_block_sound
  , ``bvDeltaSwap_toNat_eq_deltaSwap
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.bv64_csa_two_add
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.bvDeltaSwap_involutive
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.swarZero_omniEval_refine
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.nibbleClassify_omniEval_refine
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.swarZeroRef_runs
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.nibbleClassifyRef_runs
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.triAddRef_runs
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.lowerSwarZeroSimd_sound
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.lowerNibbleClassifySimd_sound
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.lowerTriAddSimd_sound
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.simdLoopSpecialize_passSound
  , ``mach_laneAt_eq_getLane
  , ``mach_wide_rep_getLane
  , ``mach_wide_csa_getLane
  , ``false_goal_mycroft_per_lane_borrow_refuted
  , ``false_goal_undup_vpshufb256_high_lane_refuted
  , ``false_goal_single_bitplane_nibble_non_rect_refuted
  , ``two_bitplane_nibble_non_rect_exact
  , ``false_goal_overlapping_deltaSwap_not_involutive
  , ``false_goal_lnir_i1_csa_shl_mask_refuted
  , ``false_goal_width_overflow_deltaSwap_not_involutive ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env auditedWave3Roots
  unless vs.isEmpty do
    throwError "[Wave3SimdSwarTests] transitive axiom/flag cone violation: {vs}"

end LeanNative.Tests.Wave3SimdSwarTests
