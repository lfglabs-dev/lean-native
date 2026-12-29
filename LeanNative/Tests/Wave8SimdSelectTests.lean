import Lean
import LeanNative.Backend.SimdFnLower
import LeanNative.Driver.BuildExe
import LeanNative.Driver.Optimize
import LeanNative.Proofs.Lowering.SimdFnLowerProofs
import LeanNative.Proofs.AxiomCone

/-!
# Wave 8 Executable & Kernel-Cone Regression Suite (`LeanNative.Tests.Wave8SimdSelectTests`)

Covers:
1. Full 2×2 `{.x86_64, .arm64} × {raw, post-optimizeModule}` verification matrix for
   `SimdFnLower.lowerModuleSimdChecked` and `emitModuleLLVMSimdExtAttr?` across all four SIMD loop
   families (`<4 x i64>` SWAR zero-byte, `<4 x i64>` Harley–Seal CSA `triAdd`, `<16 x i8>` &
   `<32 x i8>` Langdale–Lemire AND-nibble LUT, and runtime-parameterized `<4 x i64>` `sumSquares`),
   fail-closed `emitModuleLLVMSimdExtAttr? = none` on scalar-only modules, remainder edge cases
   (`n = 0, 3, 8, 9, 11`), and end-to-end compilation + native execution from real Lean `.lean`
   source through `classifyAndEmitSource (enableDataflow := true)` + `SimdFnLower`.
2. Bounded pure-DAG (`≤ 4` steps, ALU + comparisons + width casts + nested `select`) and multi-arg
   `.jmp` (`≤ 16` args with `.obj` pass-through) `SelectConvert` acceptance + controlled negative
   safety/structural refusals (`sdiv` and `udiv` with dominated `.i64` operands vs identical `.add`
   control, `16`-arg accepted vs `17`-arg refused, unequal-arity `.jmp` refused, mismatched join-ID
   refused, differing `.obj` `.jmp` refused, `Decision.SelectConvert.traceDecl_fst` agreement).
3. In-kernel `AxiomCone.auditCone` verification across all Wave-8 root theorems.
-/

namespace LeanNative.Tests.Wave8SimdSelectTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow
open LeanNative.Transform
open LeanNative.Transform.SelectConvert
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.SimdFnLower
open LeanNative.Driver.BuildExe
open LeanNative.Proofs.Lowering.SimdFnLowerProofs
open LeanNative.Proofs.Passes.SimdLoopSpecializeProofs (swarStep triAddStep nibbleStep)

mutual
private def hasSelectOp : Code → Bool
  | .letOp _ _ (.select _) _ _ => true
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => hasSelectOp k
  | .jp _ _ b k | .guard _ b k => hasSelectOp b || hasSelectOp k
  | .cases _ alts def? => hasSelectOpAlts alts || hasSelectOpOpt def?
  | .jmp .. | .ret _ | .unreachable => false

private def hasSelectOpAlts : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: rest | .litAlt _ b :: rest => hasSelectOp b || hasSelectOpAlts rest

private def hasSelectOpOpt : Option Code → Bool
  | none => false
  | some c => hasSelectOp c
end

private def hasGuardOrCases : Code → Bool
  | .guard .. | .cases .. => true
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => hasGuardOrCases k
  | .jp _ _ b k => hasGuardOrCases b || hasGuardOrCases k
  | .jmp .. | .ret _ | .unreachable => false

-- 1. Full 2×2 `{.x86_64, .arm64} × {raw, post-optimizeModule}` matrix across all 4 SIMD families
--    (including both `<16 x i8>` `nibble_ws_35`, `<32 x i8>` `nibble_9byte_67`, and runtime-param `l_sumSquares`):
private def allSimdFamiliesMod : LNIR0.Module :=
  { moduleName := "Wave8AllSimdFamilies"
  , decls :=
      [ swar11Decl
      , triAdd35Decl
      , nibble35Decl
      , nibble9byte67Decl
      , { name := "l_sumSquares"
        , params := [{ id := 0, name := "n", ty := .scalar .i64 }]
        , retTy := .scalar .i64
        , body := squareBodyParam 0 5 } ] }

private def checkFullMatrixCell (m : LNIR0.Module) (arch : TargetArch) : Bool :=
  match lowerModuleSimdChecked m arch, emitModuleLLVMSimdExtAttr? m arch with
  | some ll, some txt =>
    countVectorizedFns ll == 5 &&
    (txt.splitOn "<4 x i64>").length > 3 &&
    (txt.splitOn "<16 x i8>").length > 2 &&
    (txt.splitOn "<32 x i8>").length > 2 &&
    (match ll.fns.find? (·.name == "swar_zero_11") with
     | some fn => execFn ll fn [] 64 == .returned (some (.bits .i64 ((List.range 11).foldl swarStep 5).toBitVec))
     | none => false) &&
    (match ll.fns.find? (·.name == "tri_add_csa_35") with
     | some fn => execFn ll fn [] 128 == .returned (some (.bits .i64 ((List.range 35).foldl triAddStep 7).toBitVec))
     | none => false) &&
    (match ll.fns.find? (·.name == "nibble_ws_35") with
     | some fn => execFn ll fn [] 64 == .returned (some (.bits .i64 ((List.range 35).foldl (nibbleStep jsonWsBytes) 0).toBitVec))
     | none => false) &&
    (match ll.fns.find? (·.name == "nibble_9byte_67") with
     | some fn => execFn ll fn [] 128 == .returned (some (.bits .i64 ((List.range 67).foldl (nibbleStep json9Bytes) 3).toBitVec))
     | none => false) &&
    -- Remainder edge cases on runtime-parameterized `l_sumSquares`:
    -- n = 0 (0 vec, 0 rem), n = 3 (0 vec, 3 rem — hi < lanes), n = 8 (2 vec, 0 rem — rem = 0),
    -- n = 9 (2 vec, 1 rem — rem = 1), n = 11 (2 vec, 3 rem — rem = lanes - 1):
    (match ll.fns.find? (·.name == "l_sumSquares") with
     | some fn =>
       [0, 3, 8, 9, 11].all fun n =>
         let exp := (List.range n).foldl squareStep 5
         execFn ll fn [.bits .i64 (BitVec.ofNat 64 n)] 64 == .returned (some (.bits .i64 exp.toBitVec))
     | none => false)
  | _, _ => false

#guard
  let optMod := (optimizeModule allSimdFamiliesMod).1
  checkFullMatrixCell allSimdFamiliesMod .x86_64 &&
  checkFullMatrixCell optMod .x86_64 &&
  checkFullMatrixCell allSimdFamiliesMod .arm64 &&
  checkFullMatrixCell optMod .arm64 &&
  (emitModuleLLVMSimdExtAttr? allSimdFamiliesMod .hostUnknown).isNone

-- 2. Fail-closed no-vector contract: a valid scalar-only `LNIR0.Module` lowers cleanly in
--    `lowerModuleSimdChecked` with `countVectorizedFns == 0`, while `emitModuleLLVMSimdExtAttr?`
--    returns `none` so `--simd` falls back cleanly to `ExtAttrs.emitModuleLLVMExtAttr?`:
private def scalarOnlyMod : LNIR0.Module :=
  { moduleName := "Wave8ScalarOnly"
  , decls :=
      [ { name := "scalar_add_one"
        , params := [{ id := 0, name := "x", ty := .scalar .i64 }]
        , retTy := .scalar .i64
        , body :=
            .letLit 1 (.scalar .i64) (.word .i64 1) <|
            .letOp 2 (.scalar .i64) (.add .i64) [0, 1] (.ret 2) } ] }

#guard
  match lowerModuleSimdChecked scalarOnlyMod .x86_64,
        emitModuleLLVMSimdExtAttr? scalarOnlyMod .x86_64,
        LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? scalarOnlyMod .x86_64 with
  | some ll, none, some scalarTxt =>
    countVectorizedFns ll == 0 && (scalarTxt.splitOn "@scalar_add_one(").length == 2
  | _, _, _ => false

-- 3. `SelectConvert` accepts 4-step pure DAG arms containing comparisons (`slt`), width casts
--    (`zext .i1 .i64`), unary (`not`), and nested `select`:
private def fourStepCastCmpDagDecl : Decl :=
  { name := "four_step_cast_cmp_dag"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .guard (.wordUlt .i64 0 1)
        (.letOp 2 (.scalar .i1) (.slt .i64) [0, 1] <|
         .letOp 3 (.scalar .i64) (.zext .i1 .i64) [2] <|
         .letOp 4 (.scalar .i64) (.not .i64) [0] <|
         .letOp 5 (.scalar .i64) (.select .i64) [2, 3, 4] <|
         .ret 5)
        (.letOp 6 (.scalar .i64) (.neg .i64) [1] <|
         .ret 6) }

#guard
  let out := SelectConvert.runDecl fourStepCastCmpDagDecl
  let traced := Decision.SelectConvert.traceDecl fourStepCastCmpDagDecl
  hasSelectOp out.body && !hasGuardOrCases out.body && traced.1 == out &&
  traced.2.all (·.why?.isNone)

-- 4. Controlled positive/negative safety & structural gates on `SelectConvert`:
--    (a) Dominated `.i64` operands: `.add` control arm succeeds (`hasSelectOp`), while identical
--        `.sdiv` and `.udiv` arms are refused solely by speculative-division exclusion;
--    (b) Arity boundary: 16-arg `.jmp` is accepted (`hasSelectOp`), 17-arg `.jmp` is refused (`exactEq`),
--        unequal-arity `.jmp 1 [x, y]` vs `.jmp 1 [x]` is refused (`exactEq`), and mismatched join-ID
--        `.jmp 1` vs `.jmp 2` is refused (`exactEq`);
--    (c) Differing `.obj` `.jmp` arguments are refused (`exactEq`).
private def dominatedBinArmDecl (op : PrimOp) : Decl :=
  { name := "dominated_bin_arm"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .letLit 2 (.scalar .i64) (.word .i64 1) <|
      .letOp 3 (.scalar .i64) (.add .i64) [0, 2] <|
      .letOp 4 (.scalar .i64) (.add .i64) [1, 2] <|
      .guard (.nonZero .i64 4)
        (.letOp 5 (.scalar .i64) op [3, 4] <|
         .letOp 6 (.scalar .i64) (.add .i64) [5, 4] <|
         .ret 6)
        (.ret 3) }

private def arityJmpDecl (arity : Nat) : Decl :=
  let jpParams := (List.range arity).map fun k => { id := 100 + k, ty := .scalar .i64 : Param }
  let argsT := (List.range arity).map fun k => if k == 0 then 2 else 3
  let argsF := (List.range arity).map fun _ => 3
  { name := s!"arity_jmp_{arity}"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .letOp 2 (.scalar .i64) (.add .i64) [0, 1] <|
      .letOp 3 (.scalar .i64) (.sub .i64) [0, 1] <|
      .jp 1 jpParams (.ret 100)
        (.guard (.wordUlt .i64 2 3) (.jmp 1 argsT) (.jmp 1 argsF)) }

private def unequalArityJmpDecl : Decl :=
  { name := "unequal_arity_jmp"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .letOp 2 (.scalar .i64) (.add .i64) [0, 1] <|
      .letOp 3 (.scalar .i64) (.sub .i64) [0, 1] <|
      .jp 1 [{ id := 10, ty := .scalar .i64 }, { id := 11, ty := .scalar .i64 }] (.ret 10) <|
      .guard (.wordUlt .i64 2 3) (.jmp 1 [2, 3]) (.jmp 1 [2]) }

private def mismatchedJpIdDecl : Decl :=
  { name := "mismatched_jp_id"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .letOp 2 (.scalar .i64) (.add .i64) [0, 1] <|
      .letOp 3 (.scalar .i64) (.sub .i64) [0, 1] <|
      .jp 1 [{ id := 5, ty := .scalar .i64 }] (.ret 5) <|
      .jp 2 [{ id := 6, ty := .scalar .i64 }] (.ret 6) <|
      .guard (.wordUlt .i64 2 3) (.jmp 1 [2]) (.jmp 2 [3]) }

#guard
  let addCtrl := dominatedBinArmDecl (.add .i64)
  let sdivMut := dominatedBinArmDecl (.sdiv .i64)
  let udivMut := dominatedBinArmDecl (.udiv .i64)
  let jmp16 := arityJmpDecl 16
  let jmp17 := arityJmpDecl 17
  hasSelectOp (SelectConvert.runDecl addCtrl).body &&
  (SelectConvert.runDecl sdivMut).body.exactEq sdivMut.body &&
  (SelectConvert.runDecl udivMut).body.exactEq udivMut.body &&
  hasSelectOp (SelectConvert.runDecl jmp16).body &&
  (SelectConvert.runDecl jmp17).body.exactEq jmp17.body &&
  (SelectConvert.runDecl unequalArityJmpDecl).body.exactEq unequalArityJmpDecl.body &&
  (SelectConvert.runDecl differingObjJmpDecl).body.exactEq differingObjJmpDecl.body &&
  (SelectConvert.runDecl mismatchedJpIdDecl).body.exactEq mismatchedJpIdDecl.body

-- 5. End-to-end Lean `.lean` source -> `classifyAndEmitSource (enableDataflow := true)` ->
--    `SimdFnLower.emitModuleLLVMSimdExtAttr?` -> `buildExecutableFromClassified` native binary test:
run_cmd do
  let env ← Lean.getEnv
  let roots :=
    [ ``LeanNative.Proofs.Passes.SelectConvertProofs.selectConvert_passSound
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.lowerSimdFrom_roundtrip
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.lowerModuleSimdChecked_roundtrip
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.emitModuleLLVMSimdExtAttr_parse
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.emitModuleLLVMSimdExtAttr_none_of_no_vec
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.vecRemEval_eq_foldl_range
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.false_goal_omitted_remainder_wrong_on_nonmultiple
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.wave8_simdFnLower_swar11_end_to_end
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.wave8_simdFnLower_triAddCsa35_end_to_end
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.wave8_simdFnLower_nibble35_end_to_end
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.wave8_simdFnLower_nibble9byte67_end_to_end
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.wave8_simdFnLower_sumSquaresParam11_end_to_end
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.wave8_selectConvert_multiop_dag_refines
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.wave8_selectConvert_multiarg_obj_jmp_refines
    , ``LeanNative.Proofs.Lowering.SimdFnLowerProofs.false_goal_select_differing_obj_jmp_rejected ]
  let vs := LeanNative.Proofs.auditCone env roots
  unless vs.isEmpty do
    Lean.throwError "Wave 8 AxiomCone check failed: {LeanNative.Proofs.renderConeViolations vs}"
  -- Real Lean `.lean` source end-to-end compilation & execution through `SimdFnLower`:
  let runIo : IO Unit := do
    IO.FS.withTempDir fun dir => do
      let src := (dir / "SimdSumSq.lean").toString
      let bin := (dir / "simd_sum_sq").toString
      IO.FS.writeFile src
        ("@[noinline] def sumSquares (n : UInt64) : UInt64 :=\n" ++
         "  (List.range n.toNat).foldl (fun s i => s + UInt64.ofNat i * UInt64.ofNat i) 5\n" ++
         "def main : IO Unit := do\n" ++
         "  for n in [0, 3, 8, 9, 11, 67] do\n" ++
         "    IO.println (sumSquares n.toUInt64)\n")
      let arch := TargetArch.hostDefault
      let (hybMod, hybRec, stockC) ← classifyAndEmitSource src .hybrid arch (pure "off")
        (enableDataflow := true)
      let some simdTxt := emitModuleLLVMSimdExtAttr? hybMod arch
        | throw <| IO.userError "Wave 8 source test: emitModuleLLVMSimdExtAttr? returned none on real Lean source"
      unless (simdTxt.splitOn "mul <4 x i64>").length == 2 && hybRec.compiledDecls.contains "l_sumSquares" do
        throw <| IO.userError "Wave 8 source test: expected `mul <4 x i64>` in emitted IR for l_sumSquares"
      let (_, llPath, _) ← buildExecutableFromClassified hybMod hybRec stockC bin arch "-O2" "off" (some simdTxt)
      let diskLl ← IO.FS.readFile llPath
      unless (diskLl.splitOn "mul <4 x i64>").length == 2 do
        throw <| IO.userError "Wave 8 source test: disk .lnir.ll missing `mul <4 x i64>`"
      let out ← IO.Process.output { cmd := bin, args := #[] }
      let expected := String.join ([0, 3, 8, 9, 11, 67].map fun n =>
        s!"{(List.range n).foldl squareStep 5}\n")
      unless out.exitCode == 0 && out.stdout == expected do
        throw <| IO.userError s!"Wave 8 source test: exit={out.exitCode} got={out.stdout.quote} expected={expected.quote}"
  liftM (m := IO) runIo

end LeanNative.Tests.Wave8SimdSelectTests
