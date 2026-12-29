# Spec Card — Wave 8: End-to-End `SimdFnLower` Multi-Block Vector `LLVMFn` Lowering & Bounded-DAG / Multi-Arg `SelectConvert`

- **Repository**: `lfglabs-dev/lean-native`
- **Sync Base Commit**: `9cde88d70da807a008f68ec08808447dc1b7207c` (stacked on Wave 5 `#510` `2fee8591ffe1c00fd226fde47b60322dafa5a660`)
- **Track**: Campaign 3 — Wave 8 (`feat/wave8-simd-fn-lower-dag-select`)
- **Covered Files**:
  - `LeanNative/Backend/SimdFnLower.lean`
  - `LeanNative/Proofs/Lowering/SimdFnLowerProofs.lean`
  - `LeanNative/Transform/SelectConvert.lean`, `LeanNative/Proofs/Passes/SelectConvertProofs.lean`
  - `LeanNative/Driver/Main.lean`, `LeanNative/Tests/Wave8SimdSelectTests.lean`, `LeanNative/Tests/Wave4UnboxSelectTests.lean`
  - `LeanNative/Proofs/AxiomAudit.lean`, `LeanNative.lean`, `LeanNativeProofs.lean`, `LeanNativeTests.lean`
  - `registry/optimizations/OPT-LOWER-SIMDFNLOWER.json`, `registry/optimizations/OPT-PASS-SELECTCONVERT.json`, `registry/INDEX.md`, `observatory/optimization_observatory.py`

## 1. Plain-Lean Domain Requirements

| Requirement | Lean Declaration | Guarantee |
| :--- | :--- | :--- |
| **End-to-end `VectorLoop` → multi-block `LLVMFn` lowering & fail-closed no-vector contract** | `SimdFnLower.extractSimdPlan?`, `buildSimdFn`, `lowerSimdFrom`, `lowerModuleSimdChecked`, `emitModuleLLVMSimdExtAttr?` (`SimdFnLower.lean`) | Consumes certified `Dataflow.VectorLoop` plans (`<4 x i64>` borrow-free SWAR zero-byte, `<4 x i64>` cost-gated Harley–Seal CSA `triAdd64`, `<16 x i8>` / `<32 x i8>` Langdale–Lemire 2-table AND-nibble LUT, and runtime-parameterized `<4 x i64>` `sumSquares` range folds ingested via `--enable-dataflow`) on both raw and post-`optimizeModule` `LNIR0.Module`s, emitting 6-block SSA `LLVMFn`s (`entry` → `vec.hdr` → `vec.body` → `rem.hdr` → `rem.body` → `exit`) containing real `.vbin`, `.insertelement`, `.shufflevector`, and `.extractelement` instructions re-gated fail-closed by `LLVMLower.verifyModuleRoundtrip` and `ExtAttrs.verifyAnnotatedExtAttrs?` (`none` when `countVectorizedFns == 0`). |
| **Parametric vector-block + scalar-epilogue partition equivalence** | `vecRemEval_eq_foldl_range` (`SimdFnLowerProofs.lean`) | For every width `lanes`, trip count `n`, step function `f`, and initial state `init`, executing `n / lanes` vector blocks of width `lanes` followed by the `n % lanes` scalar epilogue `[(n / lanes) * lanes, n)` equals `(List.range n).foldl f init`. |
| **Concrete end-to-end `LNIR0` (`OmniEval`) ↔ `LLVMAst.execFn` witnesses across all 4 SIMD families** | `wave8_simdFnLower_swar11_end_to_end`, `wave8_simdFnLower_triAddCsa35_end_to_end`, `wave8_simdFnLower_nibble35_end_to_end`, `wave8_simdFnLower_nibble9byte67_end_to_end`, `wave8_simdFnLower_sumSquaresParam11_end_to_end` (`SimdFnLowerProofs.lean`) | Connects `OmniEval` (`Runs` / `kWaySquareBodyParam4_omni`), parser-roundtripped `lowerModuleSimdChecked`, `countVectorizedFns = 1`, and `LLVMAst.execFn` (`.returned (some (.bits .i64 sum.toBitVec))`) across non-multiple trip counts (`11 = 2*4 + 3`, `35 = 8*4 + 3`, `35 = 2*16 + 3`, `67 = 2*32 + 3`, and runtime argument `n = 11`). |
| **Bounded pure-DAG (`≤ 4` steps) & multi-arg `.jmp` (`≤ 16` args, `.obj` pass-through) `SelectConvert`** | `SelectConvert.extractDagArm?`, `emitJmpMerge?`, `SelectConvertProofs.selectConvert_passSound` (`SelectConvert.lean`, `SelectConvertProofs.lean`) | Lifts `SelectConvert` from `≤ 1`-op scalar arms and 1-arg joins to bounded `≤ 4`-step total division-free scalar DAGs (ALU, bitwise, shift, unary, comparisons, width casts, nested `select` with fresh-renamed intra-arm `VarId`s) and arbitrary-arity (`≤ 16`) `.jmp` merges passing identical `.obj`/`.unit`/scalar arguments straight through while emitting chained `.select`s for differing scalar arguments, preserving `PassSound` on `wpAdm` with zero extra admission hypotheses. |
| **Rule-of-Two live CLI integration (`≥ 2` distinct consumers)** | `Driver.Main` (`emit-llvm --simd`, `build-exe --simd`), `Pipeline.defaultPasses` | `SimdFnLower.emitModuleLLVMSimdExtAttr?` powers both `lean-native emit-llvm --enable-dataflow --simd` and `lean-native build-exe --backend=hybrid --enable-dataflow --simd` from real Lean `.lean` source files (leaving `Optimize.realOptimizeBench` and default `build-exe` on identical scalar lowering); generalized `SelectConvert` runs live at zero-based stage 10 (`11`th pass of 15) in `Pipeline.defaultPasses` (`BuildExe` + `Optimize`). |

## 2. Reachable Concrete Positive Traces

1. **Full 2×2 Matrix + Real `.lean` Source Compilation & Native Execution (`Wave8SimdSelectTests`)**: `allSimdFamiliesMod` (`swar_zero_11`, `tri_add_csa_35`, `<16 x i8>` `nibble_ws_35`, `<32 x i8>` `nibble_9byte_67`, and runtime-parameterized `l_sumSquares` across `n ∈ {0, 3, 8, 9, 11}`) lowers via `lowerModuleSimdChecked` and `emitModuleLLVMSimdExtAttr?` across `{.x86_64, .arm64} × {raw, post-optimizeModule}` with `countVectorizedFns == 5` and exact `LLVMAst.execFn` agreement, and `SimdSumSq.lean` compiles from Lean source to a native executable containing `mul <4 x i64>` that produces exact answers on `[0, 3, 8, 9, 11, 67]`.
2. **Multi-Op DAG & Multi-Arg `.obj` Join `SelectConvert` Traces**: `wave8_selectConvert_multiop_dag_refines` flattens a 4-binding (`3` `letOp` + `1` `letLit`) vs 3-binding (`2` `letOp` + `1` `letLit`) pure-DAG `Code.guard` diamond; `wave8_selectConvert_multiarg_obj_jmp_refines` flattens a 4-argument `.jmp 1 [objPtr, nextIdx, accA, accB]` diamond while passing `objPtr : .obj` and `nextIdx : .i64` untouched.

## 3. Epistemic Partition

### Proved (`kernel-checked`, pure Lean kernel `[propext, Classical.choice, Quot.sound]`, registered in `AxiomAudit.lean`)
- `SelectConvertProofs.extractDagArm_total`, `SelectConvertProofs.extractDagArm_taken`, `SelectConvertProofs.emitJmpMerge_sound`, `SelectConvertProofs.emitArmMerge_sound`, `SelectConvertProofs.tryGuardSelect_sound`, `SelectConvertProofs.tryCasesSelect_sound`, `SelectConvertProofs.convertCode_sim`, `SelectConvertProofs.selectConvert_passSound`, `SelectConvertProofs.selectConvert_passSound_witness`.
- `SimdFnLowerProofs.lowerSimdFrom_roundtrip`, `SimdFnLowerProofs.lowerModuleSimdChecked_roundtrip`, `SimdFnLowerProofs.emitModuleLLVMSimdExtAttr_parse`, `SimdFnLowerProofs.emitModuleLLVMSimdExtAttr_none_of_no_vec`, `SimdFnLowerProofs.vecRemEval_eq_foldl_range`, `SimdFnLowerProofs.wave8_simdFnLower_swar11_end_to_end`, `SimdFnLowerProofs.wave8_simdFnLower_triAddCsa35_end_to_end`, `SimdFnLowerProofs.wave8_simdFnLower_nibble35_end_to_end`, `SimdFnLowerProofs.wave8_simdFnLower_nibble9byte67_end_to_end`, `SimdFnLowerProofs.wave8_simdFnLower_sumSquaresParam11_end_to_end`, `SimdFnLowerProofs.wave8_selectConvert_multiop_dag_refines`, `SimdFnLowerProofs.wave8_selectConvert_multiarg_obj_jmp_refines`.
- `Decision.SelectConvert.traceDecl_fst`, `Eligible.SelectConvert.complete`.

### Counterexample / Mutant-Refuted (`FALSE_GOAL` two-sided regressions)
- `SimdFnLowerProofs.false_goal_omitted_remainder_wrong_on_nonmultiple`: dropping the `[(n / lanes) * lanes, n)` scalar epilogue diverges on `n = 11, lanes = 4` (`11 % 4 = 3`) while `vecRemEval` matches `(List.range 11).foldl swarStep 5`.
- `SimdFnLowerProofs.false_goal_select_differing_obj_jmp_rejected`: differing `.obj` `.jmp` arguments evaluate cleanly in the original branching `OmniEval` join, are refused by `SelectConvert` (`runDecl = id`), and trap in `evalPrimOp (.select .i64)` (`= none`).
- `Wave4UnboxSelectRules.false_goal_veir_select_speculate_udiv_ub_refuted` & `Wave8SimdSelectTests.dominatedBinArmDecl`: integer division (`udiv`/`sdiv`) with dominated `.i64` operands is refused by `SelectConvert` while the identical `.add .i64` control arm converts cleanly.

### Unchecked (Caller Obligations & TCB — unchanged in `TRUSTED.md` at `4/6` entries, `4,147` LOC)
- General parametric `OmniEval ↔ LLVMAst.execFn` simulation quantified over all accepted `SimdFnPlan`s and all trip counts `n : UInt64` is not yet proved (`OPT-LOWER-SIMDFNLOWER` records `pass_soundness: none`); `vecRemEval_eq_foldl_range` proves parametric list-fold partition equivalence, and `SimdFnLowerProofs` proves concrete kernel-checked `OmniEval ↔ execFn` witnesses across all four supported SIMD loop families.
- Default `build-exe` and `optimize` (`realOptimizeBench`) continue to emit scalar IR via `ExtAttrs.emitModuleLLVMExtAttr?`; `SimdFnLower.emitModuleLLVMSimdExtAttr?` is explicitly opted into via `emit-llvm --simd` and `build-exe --simd`.
- Backend LLVM → native machine-code instruction selection (`clang -O2` / `-O3` lowering `<4 x i64>` / `<16 x i8>` / `<32 x i8>` `.vbin` and `.shufflevector` to AVX2/SSE/NEON instructions) remains inside the external `clang` TCB boundary.

### Outside Scope
- General arbitrary-pointer memory-gather auto-vectorization of arbitrary user `LNIR0` heap loops (outside the certified `SimdLoopSpecialize` / `Dataflow` families) and Track-B `LowerSim` lowering of `.ashr`/`.neg` (which remain excluded from `LowerExclude.lean`).
