import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Driver.BuildExe
import LeanNative.Dataflow.AffineNest
import LeanNative.Transform.KWayLoopReassoc
import LeanNative.Transform.SimdLoopSpecialize
import LeanNative.Transform.Pipeline
import LeanNative.Transform.Decision.Pipeline
import LeanNative.Transform.Eligible.Pipeline
import LeanNative.Backend.SimdFnLower
import LeanNative.Proofs.Dataflow.AffineNestSoundness
import LeanNative.Proofs.Passes.Wave12KWayCountdown
import LeanNative.Proofs.Passes.Wave12KWayArrayFold
import LeanNative.Proofs.Passes.KWayLoopReassocProofs
import LeanNative.Proofs.Passes.Wave12SimdRules
import LeanNative.Proofs.Passes.Wave12SimdOmni
import LeanNative.Proofs.Passes.SimdLoopSpecializeProofs
import LeanNative.Proofs.Lowering.SimdFnLowerProofs

/-!
# Wave 12: Certified Affine Bounds Hoisting & Tiling (`AffineNest`), Live `KWayLoopReassoc`,
Live `SimdLoopSpecialize`, and Runtime-Parameterized `SimdFnLower`
(`LeanNative.Tests.Wave12LoopSimdTests`)
-/

namespace LeanNative.Tests.Wave12LoopSimdTests

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow
open LeanNative.Transform
open LeanNative.Backend
open LeanNative.Driver.BuildExe

private def u64 : LNIRType := .scalar .i64
private def wordP (id : Nat) : Param := { id, ty := .scalar .i64 }
private def objP (id : Nat) : Param := { id, ty := .obj }

-- 1. `AffineNest`: wraparound-free `UInt64` N-D bounds hoisting, order-preserving 1D `stripMineFold`,
--    2D `interchange2DFold`, `tileGate`-checked 2D buffer reduction (`evalTiledBuffer2D?` &
--    `evalGatedBuffer2D?` including out-of-bounds `none` parity), and flat `UInt64` GEMM (`evalFlatGemmU64?`).
#guard
  let bigStride : UInt64 := 0x1000000000000000
  let nonCommStep := fun (acc : Nat) (i : Nat) => acc * 3 + i
  let buf : Array UInt64 := (Array.range 40).map (fun i => UInt64.ofNat (i * 7 + 3))
  let idxOk : AffineIdx2D := { base := 2, strideI := 7, strideJ := 1 }
  let idxOob : AffineIdx2D := { base := 6, strideI := 7, strideJ := 1 }
  let goodPlan := canonicalTilePlan [2, 3] [5, 7]
  let badPlan : TilePlan := [[[0, 1]], [[0, 1, 2]]] -- dropped coordinates -> falls back cleanly
  let bufA : Array UInt64 := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] -- 3x4
  let bufB : Array UInt64 := #[2, 1, 0, 3, 4, 2, 1, 5] -- 4x2
  let matA : Matrix := fun i k => bufA.getD (i * 4 + k) 0
  let matB : Matrix := fun k j => bufB.getD (k * 2 + j) 0
  checkBoundsU64 0 [(bigStride, 17)] 10 == false &&
  buggyWrappingBoundsU64 0 bigStride 17 10 == true &&
  stripMineFold 4 11 nonCommStep 1 == (List.range 11).foldl nonCommStep 1 &&
  buggyDropTailStripFold 4 11 (fun acc i => acc + i + 1) 0 !=
    (List.range 11).foldl (fun acc i => acc + i + 1) 0 &&
  interchange2DFold 5 7 (· + ·) 0 (fun i j => i * 10 + j) ==
    rowMajorFold 5 7 (· + ·) 0 (fun i j => i * 10 + j) &&
  evalTiledBuffer2D? 2 3 buf idxOk 5 7 (· + ·) 0 == refBuffer2D? buf idxOk 5 7 (· + ·) 0 &&
  evalTiledBuffer2D? 0 1 #[7] { base := 0, strideI := 1, strideJ := 1 } 1 1 (· + ·) 0 == some 7 &&
  evalTiledBuffer2D? 2 3 buf idxOob 5 7 (· + ·) 0 == none &&
  refBuffer2D? buf idxOob 5 7 (· + ·) 0 == none &&
  evalGatedBuffer2D? 256 goodPlan buf idxOk 5 7 (· + ·) 0 == refBuffer2D? buf idxOk 5 7 (· + ·) 0 &&
  evalGatedBuffer2D? 256 badPlan buf idxOk 5 7 (· + ·) 0 == refBuffer2D? buf idxOk 5 7 (· + ·) 0 &&
  evalFlatGemmU64? 128 (canonicalTilePlan [2] [4]) bufA bufB 3 2 4 ==
    some (matmulRef 3 2 4 matA matB) &&
  evalFlatGemmU64? 128 (canonicalTilePlan [2] [4]) bufA #[1, 2, 3] 3 2 4 == none

-- 2. Live `KWayLoopReassoc`: general `CountdownRedCert` across all 4 `RedOp64` monoids (`add`, `bxor`,
--    `bor`, `band`) + conditional 2-arm filter-reduction + 4-way Estrin `ArrayFoldCert` (with non-associative
--    `.sub` rejection).
private def mkCountdownDecl (prim : PrimOp) : Decl :=
  { name := "cd"
    params := [wordP 0]
    retTy := u64
    body :=
      .letLit 1 u64 (.word .i64 0) <|
      .jp 2 [wordP 3, wordP 4]
        (.letLit 5 u64 (.word .i64 1) <|
         .guard (.nonZero .i64 3)
           (.letOp 6 u64 (.mul .i64) [3, 3] <|
            .letOp 7 u64 (.sub .i64) [3, 5] <|
            .letOp 8 u64 prim [4, 6] <|
            .jmp 2 [7, 8])
           (.ret 4))
        (.jmp 2 [0, 1]) }

private def mkCondCountdownDecl : Decl :=
  { name := "cdCond"
    params := [wordP 0]
    retTy := u64
    body :=
      .letLit 1 u64 (.word .i64 0) <|
      .jp 2 [wordP 3, wordP 4]
        (.letLit 5 u64 (.word .i64 1) <|
         .guard (.nonZero .i64 3)
           (.letOp 6 u64 (.band .i64) [3, 5] <|
            .letOp 7 (.scalar .i1) (.eq .i64) [6, 5] <|
            .letOp 8 (.scalar .i8) (.zext .i1 .i8) [7] <|
            .letOp 9 u64 (.mul .i64) [3, 3] <|
            .letOp 10 u64 (.sub .i64) [3, 5] <|
            .cases 8
              [ .litAlt (.word .i8 0) (.jmp 2 [10, 4])
              , .litAlt (.word .i8 1) (.letOp 11 u64 (.add .i64) [4, 9] (.jmp 2 [10, 11])) ] none)
           (.ret 4))
        (.jmp 2 [0, 1]) }

private def mkEstrinArrayFoldDecl : Decl :=
  { name := "hornerArr"
    params := [objP 0, wordP 1, wordP 2, wordP 3, wordP 4]
    retTy := u64
    recursive := true
    body :=
      .letLit 5 u64 (.word .i64 1) <|
      .letOp 6 (.scalar .i1) (.eq .i64) [1, 2] <|
      .letOp 7 (.scalar .i8) (.zext .i1 .i8) [6] <|
      .cases 7
        [ .litAlt (.word .i8 0)
            (.call 8 .obj "lean_native_rt_array_uget_borrowed" [0, 1] <|
             .letOp 9 u64 (.unbox .i64) [8] <|
             .letOp 10 u64 (.mul .i64) [3, 4] <|
             .letOp 11 u64 (.add .i64) [10, 9] <|
             .letOp 12 u64 (.add .i64) [1, 5] <|
             .call 13 u64 "hornerArr" [0, 12, 2, 11, 4] (.ret 13))
        , .litAlt (.word .i8 1) (.ret 3) ] none }

#guard
  let assocOps : List PrimOp := [.add .i64, .bxor .i64, .bor .i64, .band .i64]
  let allMonoidsFire := assocOps.all fun op =>
    let d := mkCountdownDecl op
    let d' := KWayLoopReassoc.runDecl d
    !Decl.exactEq d d'
  let subRejected :=
    let d := mkCountdownDecl (.sub .i64)
    Decl.exactEq d (KWayLoopReassoc.runDecl d)
  let condFires := !Decl.exactEq mkCondCountdownDecl (KWayLoopReassoc.runDecl mkCondCountdownDecl)
  let estrinD' := KWayLoopReassoc.runDecl mkEstrinArrayFoldDecl
  let estrinFires := !Decl.exactEq mkEstrinArrayFoldDecl estrinD' &&
    !estrinD'.body.callees.contains "hornerArr"
  allMonoidsFire && subRejected && condFires && estrinFires

-- 3. Live `SimdLoopSpecialize` (`popcountSwar64`, `ctzSwar64`, `f2ShiftXorStep4`) &
--    runtime-parameterized `[0, %n)` `SimdFnLower` multi-block vector `LLVMFn` lowering.
#guard
  let words : List (BitVec 64) :=
    [0#64, 1#64, 0x8000000000000000#64, 0xFFFFFFFFFFFFFFFF#64, 0x123456789ABCDEF0#64]
  let popOk := words.all fun w =>
    (SimdLoopSpecialize.popcountSwar64 w).toNat ==
      (List.range 64).countP (fun i => w.getLsbD i)
  let ctzWords : List (Nat × BitVec 64) :=
    [(0, 1#64), (4, 0x10#64), (19, 0x00080000#64), (63, 0x8000000000000000#64)]
  let ctzOk := ctzWords.all fun (want, w) =>
    (SimdLoopSpecialize.ctzSwar64 w).toNat == want
  let poly32 : BitVec 64 := 0x82F63B78#64
  let s32 : BitVec 64 := 0xDEADBEEF#64
  let step4 := SimdLoopSpecialize.f2ShiftXorStep4 .i32 poly32
  let b0 := if (s32 &&& 1#64) == 1#64 then step4 1#64 else 0#64
  let b1 := if ((s32 >>> 1) &&& 1#64) == 1#64 then step4 2#64 else 0#64
  let b2 := if ((s32 >>> 2) &&& 1#64) == 1#64 then step4 4#64 else 0#64
  let b3 := if ((s32 >>> 3) &&& 1#64) == 1#64 then step4 8#64 else 0#64
  let f2BasisOk := step4 s32 == ScalarTy.i32.clamp ((s32 >>> 4) ^^^ b0 ^^^ b1 ^^^ b2 ^^^ b3)
  let p0 : Param := { id := 0, name := "n", ty := u64, borrow := false }
  let simdMod : LNIR0.Module :=
    { moduleName := "W12SimdParam"
      decls :=
        [ { name := "f_swar_zero", params := [p0], retTy := u64
            body := SimdLoopSpecialize.swarZeroBodyParam 0 0 }
        , { name := "f_swar_pop", params := [p0], retTy := u64
            body := SimdLoopSpecialize.swarPopcountBodyParam 0 0 }
        , { name := "f_nibble", params := [p0], retTy := u64
            body := SimdFnLower.nibbleClassifyBodyParam 0 0 0x0303 0x0505 }
        , { name := "f_sq", params := [p0], retTy := u64
            body := squareBodyParam 0 0 } ] }
  let simdLlOk :=
    match SimdFnLower.lowerModuleSimdChecked simdMod .x86_64 with
    | some ll => SimdFnLower.countVectorizedFns ll == 4 &&
                 (SimdFnLower.emitModuleLLVMSimdExtAttr? simdMod .x86_64).isSome
    | none => false
  let kernDecl : Decl :=
    { name := "kern64", params := [wordP 0, wordP 1], retTy := u64, recursive := true
      body :=
        .letLit 2 u64 (.word .i64 1) <|
        .guard (.nonZero .i64 0)
          (.letOp 3 u64 (.sub .i64) [0, 2] <|
           .letOp 4 u64 (.band .i64) [0, 3] <|
           .letOp 5 u64 (.add .i64) [1, 2] <|
           .call 6 u64 "kern64" [4, 5] (.ret 6))
          (.ret 1) }
  let ctzDecl : Decl :=
    { name := "ctz64", params := [wordP 0, wordP 1], retTy := u64, recursive := true
      body :=
        .letLit 2 u64 (.word .i64 1) <|
        .letOp 3 u64 (.band .i64) [0, 2] <|
        .guard (.nonZero .i64 3)
          (.ret 1)
          (.letOp 4 u64 (.lshr .i64) [0, 2] <|
           .letOp 5 u64 (.add .i64) [1, 2] <|
           .call 6 u64 "ctz64" [4, 5] (.ret 6)) }
  let (mSwar, swarStages) := Decision.optimizeWith true
    { moduleName := "W12SwarPipe", decls := [kernDecl, ctzDecl] }
  let swarSites := (swarStages.find? (·.pass == "simd-loop-specialize")).map (·.sites) |>.getD []
  let swarPipeOk :=
    ["kern64", "ctz64"].all (fun nm => swarSites.any (fun r => r.decl == nm && r.why?.isNone)) &&
    (mSwar.findDecl? "kern64").map (fun d => !d.body.callees.contains "kern64") == some true &&
    (mSwar.findDecl? "ctz64").map (fun d => !d.body.callees.contains "ctz64") == some true &&
    (SimdLoopSpecialize.collectSimdPlans { moduleName := "W12SwarPipe", decls := [kernDecl, ctzDecl] }).isEmpty
  let ctzZeroDivergesOk :=
    Proofs.Lowering.SimdFnLowerProofs.evalClosedCode 64
      [(0, .word .i64 0#64), (1, .word .i64 10#64)] [] {}
      (SimdLoopSpecialize.buildSwarCtz64Body 10 1 0 1) == none &&
    Proofs.Lowering.SimdFnLowerProofs.evalClosedCode 64
      [(0, .word .i64 8#64), (1, .word .i64 10#64)] [] {}
      (SimdLoopSpecialize.buildSwarCtz64Body 10 1 0 1) == some (.word .i64 13#64, {})
  let labelCollisionRejected :=
    ["entry", "vec.hdr", "vec.body", "rem.hdr", "rem.body", "exit"].all fun lbl =>
      (SimdFnLower.buildParamVectorLoopFn "f" { name := lbl, ty := .int .i64 } 0 4 [] []).isNone
  popOk && ctzOk && f2BasisOk && simdLlOk && swarPipeOk && ctzZeroDivergesOk && labelCollisionRejected

-- 4. End-to-end native `buildExecutable (.hybrid)` probe verifying LIVE `kway-loop-reassoc` and
--    LIVE `simd-loop-specialize` `Applied` (`why?.isNone`) decisions on ingested Lean 4 code +
--    exact compiled native binary execution across 0-trip, <4-trip, and multi-tile remainder inputs.
private def wave12ExecSrc : String :=
"@[noinline] def crc32cSteps (s : UInt32) (n : Nat) : UInt32 :=
  match n with
  | 0 => s
  | k + 1 =>
    let next := if (s &&& 1) == 1 then (s >>> 1) ^^^ (0x82F63B78 : UInt32) else s >>> 1
    crc32cSteps next k

@[noinline] def lfsr64Steps (s : UInt64) (n : Nat) : UInt64 :=
  match n with
  | 0 => s
  | k + 1 =>
    let next := if (s &&& 1) == 1 then (s >>> 1) ^^^ (0xD800000000000000 : UInt64) else s >>> 1
    lfsr64Steps next k

@[noinline] def xorMixSum (n : Nat) (acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let w := (k + 1).toUInt64
    let term := (w * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (w >>> 2)
    xorMixSum k (acc + term)

def main : IO Unit := do
  let r0 := crc32cSteps 0xFFFFFFFF 0
  let r3 := crc32cSteps 0xFFFFFFFF 3
  let r19 := crc32cSteps 0xFFFFFFFF 19
  let l0 := lfsr64Steps 0xCAFEBABEDEADBEEF 0
  let l3 := lfsr64Steps 0xCAFEBABEDEADBEEF 3
  let l19 := lfsr64Steps 0xCAFEBABEDEADBEEF 19
  let s0 := xorMixSum 0 7
  let s3 := xorMixSum 3 0
  let s19 := xorMixSum 19 0
  IO.println s!\"{r0},{r3},{r19},{l0},{l3},{l19},{s0},{s3},{s19}\"
"

private def refCrc32cSteps (s : UInt32) : Nat → UInt32
  | 0 => s
  | k + 1 =>
    let next := if (s &&& 1) == 1 then (s >>> 1) ^^^ (0x82F63B78 : UInt32) else s >>> 1
    refCrc32cSteps next k

private def refLfsr64Steps (s : UInt64) : Nat → UInt64
  | 0 => s
  | k + 1 =>
    let next := if (s &&& 1) == 1 then (s >>> 1) ^^^ (0xD800000000000000 : UInt64) else s >>> 1
    refLfsr64Steps next k

private def refXorMixSum : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc =>
    let w := (k + 1).toUInt64
    let term := (w * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (w >>> 2)
    refXorMixSum k (acc + term)

open Lean Elab Command in
run_cmd liftTermElabM do
  let dir ← IO.FS.createTempDir
  try
    let file := dir / "Wave12ExecProbe.lean"
    let bin := dir / "wave12_exec_probe"
    IO.FS.writeFile file wave12ExecSrc
    withElaboratedFile file.toString `Wave12ExecProbe do
      let (mRaw, _, _) ← IngestValidate.ingestValidatedModule
      let (mOpt, stages) := Decision.optimizeWith true mRaw
      let kwaySites := (stages.find? (·.pass == "kway-loop-reassoc")).map (·.sites) |>.getD []
      let simdSites := (stages.find? (·.pass == "simd-loop-specialize")).map (·.sites) |>.getD []
      for sym in ["l_crc32cSteps", "l_lfsr64Steps", "l_xorMixSum"] do
        unless (mOpt.findDecl? sym).isSome do
          throwError s!"expected {sym} in optimized LNIR0 module, got {mOpt.decls.map (·.name)}"
      unless kwaySites.any (fun r => r.decl == "l_xorMixSum" && r.why?.isNone) do
        throwError s!"expected live Applied kway-loop-reassoc site on l_xorMixSum, got {repr kwaySites}"
      for sym in ["l_crc32cSteps", "l_lfsr64Steps"] do
        unless simdSites.any (fun r => r.decl == sym && r.why?.isNone) do
          throwError s!"expected live Applied simd-loop-specialize site on {sym}, got {repr simdSites}"
    let (nativeMod, _, _) ← buildExecutable file.toString bin.toString .hybrid (ltoMode := "off")
    for sym in ["l_crc32cSteps", "l_lfsr64Steps", "l_xorMixSum"] do
      unless (nativeMod.findDecl? sym).isSome do
        throwError s!"expected {sym} to compile natively, got {nativeMod.decls.map (·.name)}"
    let out ← IO.Process.output { cmd := bin.toString }
    unless out.exitCode == 0 do
      throwError s!"wave12_exec_probe exited with {out.exitCode}: {out.stderr}"
    let want :=
      s!"{refCrc32cSteps 0xFFFFFFFF 0},{refCrc32cSteps 0xFFFFFFFF 3},{refCrc32cSteps 0xFFFFFFFF 19}," ++
      s!"{refLfsr64Steps 0xCAFEBABEDEADBEEF 0},{refLfsr64Steps 0xCAFEBABEDEADBEEF 3}," ++
      s!"{refLfsr64Steps 0xCAFEBABEDEADBEEF 19},7,{refXorMixSum 3 0},{refXorMixSum 19 0}\n"
    unless out.stdout == want do
      throwError s!"unexpected wave12_exec_probe stdout: got {repr out.stdout}, want {repr want}"
  finally
    IO.FS.removeDirAll dir

-- 5. Pure-kernel transitive axiom cone check on Wave 12 root theorems (`0 sorry`, `0 bv_decide`, `0 native_decide`).
private def wave12AuditedRoots : List Name :=
  [ ``LeanNative.Dataflow.checkBounds_iff
  , ``LeanNative.Dataflow.checkBoundsU64_eq
  , ``LeanNative.Dataflow.checkBoundsU64_noWrap
  , ``LeanNative.Dataflow.stripMine_sound
  , ``LeanNative.Dataflow.interchange2D_sound
  , ``LeanNative.Dataflow.tile2D_sound
  , ``LeanNative.Dataflow.evalGatedTilePlan_eq_boxOrder
  , ``LeanNative.Dataflow.evalTiledBuffer2D_eq_ref
  , ``LeanNative.Dataflow.evalGatedBuffer2D_eq_ref
  , ``LeanNative.Dataflow.evalFlatGemmU64_eq_ref
  , ``LeanNative.Dataflow.false_goal_wrappingU64Guard_unsound
  , ``LeanNative.Dataflow.false_goal_stripRemainderDrop_unsound
  , ``LeanNative.Proofs.Passes.Wave12KWayCountdown.RedOp64.reassoc4_lanes
  , ``LeanNative.Proofs.Passes.Wave12KWayCountdown.countdownRed_refine
  , ``LeanNative.Proofs.Passes.Wave12KWayCountdown.false_goal_shadowed_ivNext_refuted
  , ``LeanNative.Proofs.Passes.Wave12KWayArrayFold.estrin4_identity
  , ``LeanNative.Proofs.Passes.Wave12KWayArrayFold.arrayFold_refine
  , ``LeanNative.Proofs.Passes.KWayLoopReassocProofs.kwayLoopReassoc_passSound
  , ``LeanNative.Proofs.Passes.Wave12SimdRules.popcountSwar64_eq_popSum64
  , ``LeanNative.Proofs.Passes.Wave12SimdRules.f2ShiftXorStep4_basis
  , ``LeanNative.Proofs.Passes.Wave12SimdRules.f2ShiftXorStep4_select_chain
  , ``LeanNative.Proofs.Passes.Wave12SimdOmni.kernighanDecl_refine
  , ``LeanNative.Proofs.Passes.Wave12SimdOmni.ctzDecl_refine
  , ``LeanNative.Proofs.Passes.Wave12SimdOmni.ctzOpt_zero_diverges
  , ``LeanNative.Proofs.Passes.Wave12SimdOmni.f2ShiftXor4_refine
  , ``LeanNative.Proofs.Passes.SimdLoopSpecializeProofs.simdLoopSpecialize_passSound
  , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.simdFnExecArgs_of_check
  , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.wave12_simdFnLower_swarPopcountParam11_end_to_end
  , ``LeanNative.Proofs.Passes.PipelineRefines.optimizeModule_refines ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env wave12AuditedRoots
  unless vs.isEmpty do
    throwError m!"[Wave12LoopSimdTests] transitive cone violation: {LeanNative.Proofs.renderConeViolations vs}"

end LeanNative.Tests.Wave12LoopSimdTests
