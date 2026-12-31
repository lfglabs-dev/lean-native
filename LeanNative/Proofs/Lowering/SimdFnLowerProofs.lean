import LeanNative.Backend.SimdFnLower
import LeanNative.Proofs.IngestAndLoweringProofs
import LeanNative.Proofs.Continuity.EmitContinuity
import LeanNative.Proofs.Passes.SimdLoopSpecializeProofs
import LeanNative.Proofs.Passes.SelectConvertProofs

/-!
# End-to-End Soundness of `SimdFnLower` & Bounded-DAG / Multi-Arg `SelectConvert`
(`LeanNative.Proofs.Lowering.SimdFnLowerProofs`)

Proves:
1. **Roundtrip & `ExtAttrs` Continuity**: every `LLVMModule` / text accepted by `lowerSimdFrom`,
   `lowerModuleSimdChecked`, or `emitModuleLLVMSimdExtAttr?` roundtrips identically through
   `PP.ppModule` + `parseModule`.
2. **Parametric Vector-Chunk + Scalar-Epilogue Partition Theorem (`vecRemEval_eq_foldl_range`)**:
   for all `lanes`, `n`, step functions `f`, and initial accumulators `init`, partitioning `[0, n)`
   into `n / lanes` vector blocks of width `lanes` followed by the `n % lanes` scalar epilogue
   `[(n / lanes) * lanes, n)` computes `(List.range n).foldl f init`, paired with a two-sided
   `FALSE_GOAL` mutation proof (`false_goal_omitted_remainder_wrong_on_nonmultiple`).
3. **End-to-End `LNIR0` (`OmniEval`) ↔ `SimdFnLower` (`LLVMAst.execFn`) Witnesses Across All 3
   SIMD Loop Families on Non-Multiple Trip Counts (`hi % lanes ≠ 0`)**:
   - `<4 x i64>` borrow-free SWAR zero-byte scan (`hi = 11 = 2 * 4 + 3`, `init = 5`),
   - `<4 x i64>` Harley–Seal Carry-Save Adder `triAdd64` (`hi = 35 = 8 * 4 + 3`, `init = 7`),
   - `<16 x i8>` Langdale–Lemire 2-table AND-nibble byte classifier (`hi = 35 = 2 * 16 + 3`,
     JSON whitespace `[0x20, 0x09, 0x0A, 0x0D]`).
4. **Bounded Multi-Op Pure-DAG & Multi-Arg `.jmp` (`.obj` Pass-Through) `SelectConvert` Witnesses**
   plus two-sided `FALSE_GOAL` refusal/trap proof for differing `.obj` join arguments.
-/

namespace LeanNative.Proofs.Lowering.SimdFnLowerProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Dataflow
open LeanNative.Transform
open LeanNative.Transform.SimdLoopSpecialize
open LeanNative.Backend
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.SimdLower
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.ExtAttrs
open LeanNative.Backend.SimdFnLower
open LeanNative.Proofs (verifyModuleRoundtrip_parse_pp)
open LeanNative.Proofs.Continuity (checkWellFormed verifyModuleRoundtrip_of_checkWellFormed)
open LeanNative.Proofs.Passes.ModRefines (ModRefines)
open LeanNative.Proofs.Passes.WordPeepholePass (wpAdm)
open LeanNative.Proofs.Passes.SelectConvertProofs (selectConvert_passSound_witness)
open LeanNative.Proofs.Passes.SimdLoopSpecializeProofs (
  swarStep swarZeroRef_runs
  nibbleStep nibbleClassifyRef_runs
  triAddStep triAddRef_runs
)

/-! ## 1. Roundtrip & `ExtAttrs` Continuity Theorems -/

private theorem verifyModuleRoundtrip_eq {cand ll : LLVMModule}
    (h : verifyModuleRoundtrip cand = some ll) : ll = cand := by
  unfold verifyModuleRoundtrip at h
  split at h
  · split at h
    · injection h with hEq; exact hEq.symm
    · cases h
  · cases h

/-- Every `LLVMModule` produced by `lowerSimdFrom` equals `rawSimdModule base m hw`, preserves
`dataLayout` and `triple`, and inverts `PP.ppModule` via `parseModule`. -/
theorem lowerSimdFrom_roundtrip {base : LLVMModule} {m : LNIR0.Module}
    {hw : HardwareProfile} {ll : LLVMModule}
    (hOk : lowerSimdFrom base m hw = some ll) :
    parseModule (PP.ppModule ll) = some ll ∧
    ll = rawSimdModule base m hw ∧
    ll.dataLayout = base.dataLayout ∧
    ll.triple = base.triple := by
  unfold lowerSimdFrom at hOk
  have hEq : ll = rawSimdModule base m hw := verifyModuleRoundtrip_eq hOk
  refine ⟨verifyModuleRoundtrip_parse_pp hOk, hEq, ?_, ?_⟩
  · rw [hEq]; rfl
  · rw [hEq]; rfl

/-- Every `LLVMModule` produced by `lowerModuleSimdChecked` comes from `assembleModule` +
`lowerSimdFrom` and roundtrips identically through `PP.ppModule` + `parseModule`. -/
theorem lowerModuleSimdChecked_roundtrip {m : LNIR0.Module} {arch : TargetArch}
    {hw : HardwareProfile} {ll : LLVMModule}
    (hOk : lowerModuleSimdChecked m arch hw = some ll) :
    ∃ base,
      assembleModule m arch = some base ∧
      lowerSimdFrom base m hw = some ll ∧
      parseModule (PP.ppModule ll) = some ll := by
  unfold lowerModuleSimdChecked at hOk
  simp only [Option.bind_eq_bind] at hOk
  cases hBase : assembleModule m arch with
  | none => simp [hBase] at hOk
  | some base =>
    simp only [hBase, Option.bind_some] at hOk
    exact ⟨base, rfl, hOk, (lowerSimdFrom_roundtrip hOk).1⟩

/-- Every LLVM IR string emitted by `emitModuleLLVMSimdExtAttr?` rejects `.hostUnknown`, contains
at least one live vectorized `LLVMFn` (`0 < countVectorizedFns ll`), and parses back to the exact
annotated `LLVMModule` whose `PP.ppModule` is `txt`. -/
theorem emitModuleLLVMSimdExtAttr_parse {m : LNIR0.Module} {arch : TargetArch}
    {hw : HardwareProfile} {txt : String}
    (hEmit : emitModuleLLVMSimdExtAttr? m arch hw = some txt) :
    arch ≠ .hostUnknown ∧
    ∃ ll llAnnot,
      lowerModuleSimdChecked m arch hw = some ll ∧
      0 < countVectorizedFns ll ∧
      llAnnot = annotateExtAttrs arch ll ∧
      parseModule txt = some llAnnot ∧
      PP.ppModule llAnnot = txt := by
  unfold emitModuleLLVMSimdExtAttr? at hEmit
  cases arch <;> try (simp at hEmit; done)
  all_goals (
    refine ⟨by decide, ?_⟩
    cases hSimd : lowerModuleSimdChecked m _ hw with
    | none => simp [hSimd] at hEmit
    | some ll =>
      simp only [hSimd] at hEmit
      split at hEmit
      · cases hEmit
      · rename_i hNe
        have hPos : 0 < countVectorizedFns ll := Nat.pos_of_ne_zero (by simpa using hNe)
        simp only [verifyAnnotatedExtAttrs?] at hEmit
        cases hVer : verifyModuleRoundtrip (annotateExtAttrs _ ll) with
        | none => rw [hVer] at hEmit; cases hEmit
        | some llAnnot =>
          rw [hVer] at hEmit
          simp only [Option.map_some, Option.some.injEq] at hEmit
          have hEq := verifyModuleRoundtrip_eq hVer
          have hParse := verifyModuleRoundtrip_parse_pp hVer
          rw [hEmit] at hParse
          exact ⟨ll, llAnnot, rfl, hPos, hEq, hParse, hEmit⟩)

/-- Fail-closed no-vector rejection: whenever `lowerModuleSimdChecked` produces `countVectorizedFns ll = 0`,
`emitModuleLLVMSimdExtAttr?` returns `none` so callers fall back cleanly to scalar lowering. -/
theorem emitModuleLLVMSimdExtAttr_none_of_no_vec {m : LNIR0.Module} {arch : TargetArch}
    {hw : HardwareProfile} {ll : LLVMModule}
    (hSimd : lowerModuleSimdChecked m arch hw = some ll)
    (hZero : countVectorizedFns ll = 0) :
    emitModuleLLVMSimdExtAttr? m arch hw = none := by
  unfold emitModuleLLVMSimdExtAttr?
  cases arch <;> simp [hSimd, hZero]

/-! ## 2. Parametric Vector-Chunk + Scalar-Epilogue Partition Theorem -/

/-- Execute one `lanes`-wide vector block `blk` (`indices blk * lanes .. blk * lanes + lanes - 1`). -/
def vecBlockStep {α : Type} (lanes : Nat) (f : α → Nat → α) (acc : α) (blk : Nat) : α :=
  (List.range lanes).foldl (fun a lane => f a (blk * lanes + lane)) acc

/-- Partition `[0, n)` into `n / lanes` vector blocks followed by `n % lanes` scalar epilogue steps. -/
def vecRemEval {α : Type} (lanes n : Nat) (f : α → Nat → α) (init : α) : α :=
  let afterVec := (List.range (n / lanes)).foldl (vecBlockStep lanes f) init
  (List.range' ((n / lanes) * lanes) (n % lanes)).foldl f afterVec

/-- Buggy vector-only evaluation that drops the `[(n / lanes) * lanes, n)` scalar epilogue. -/
def buggyVecOnlyEval {α : Type} (lanes n : Nat) (f : α → Nat → α) (init : α) : α :=
  (List.range (n / lanes)).foldl (vecBlockStep lanes f) init

private theorem range'_concat (s : Nat) :
    ∀ (k : Nat), List.range' s k ++ [s + k] = List.range' s (k + 1)
  | 0 => by simp [List.range']
  | k + 1 => by
    simp only [List.range', List.cons_append]
    rw [show s + (k + 1) = (s + 1) + k by omega]
    exact congrArg (s :: ·) (range'_concat (s + 1) k)

private theorem range'_add (s : Nat) :
    ∀ (a b : Nat), List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b
  | 0, _ => by simp
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [List.range', List.cons_append]
    rw [range'_add (s + 1) a b, show s + 1 + a = s + (a + 1) by omega]

private theorem range'_zero_append (a b : Nat) :
    List.range' 0 a ++ List.range' a b = List.range' 0 (a + b) := by
  simpa only [Nat.zero_add] using (range'_add 0 a b).symm

private theorem range_map_add (base : Nat) :
    ∀ (l : Nat), (List.range l).map (fun lane => base + lane) = List.range' base l
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, range_map_add base k, range'_concat]

private theorem vecBlockStep_eq_range' {α : Type} (lanes : Nat) (f : α → Nat → α)
    (acc : α) (blk : Nat) :
    vecBlockStep lanes f acc blk = (List.range' (blk * lanes) lanes).foldl f acc := by
  unfold vecBlockStep
  rw [← range_map_add (blk * lanes) lanes, List.foldl_map]

private theorem foldl_vecBlocks_eq_range' {α : Type} (lanes : Nat) (f : α → Nat → α) :
    ∀ (q : Nat) (init : α),
      (List.range q).foldl (vecBlockStep lanes f) init =
        (List.range' 0 (q * lanes)).foldl f init
  | 0, _ => by simp
  | q + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_vecBlocks_eq_range' lanes f q init, vecBlockStep_eq_range',
      ← List.foldl_append, range'_zero_append (q * lanes) lanes, Nat.succ_mul]

/-- **Parametric Vector + Scalar-Remainder Equivalence**: for every width `lanes`, trip count `n`,
step function `f`, and initial state `init`, executing `n / lanes` vector blocks followed by the
`n % lanes` scalar epilogue produces the exact sequential fold `(List.range n).foldl f init`. -/
theorem vecRemEval_eq_foldl_range {α : Type} (lanes n : Nat) (f : α → Nat → α) (init : α) :
    vecRemEval lanes n f init = (List.range n).foldl f init := by
  unfold vecRemEval
  dsimp only
  rw [foldl_vecBlocks_eq_range', ← List.foldl_append,
    range'_zero_append ((n / lanes) * lanes) (n % lanes)]
  have hDivMod : (n / lanes) * lanes + n % lanes = n := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod n lanes
  rw [hDivMod, ← List.range_eq_range']

/-- **Two-Sided `FALSE_GOAL` Regression 1**: omitting the `[(n / lanes) * lanes, n)` scalar epilogue
on a non-multiple trip count (`lanes = 4`, `n = 11 = 2 * 4 + 3`, `swarStep`) diverges from the
sequential `OmniEval` result while `vecRemEval` agrees identically. -/
theorem false_goal_omitted_remainder_wrong_on_nonmultiple :
    vecRemEval 4 11 swarStep 5 = (List.range 11).foldl swarStep 5 ∧
    buggyVecOnlyEval 4 11 swarStep 5 ≠ (List.range 11).foldl swarStep 5 := by
  refine ⟨vecRemEval_eq_foldl_range 4 11 swarStep 5, ?_⟩
  decide

/-! ## 3. End-to-End `LNIR0` (`OmniEval`) ↔ `SimdFnLower` (`LLVMAst.execFn`) Witnesses -/

/-- Fast parser-free decidable check certifying `lowerModuleSimdChecked`, `parseModule ∘ ppModule`,
`countVectorizedFns = 1`, and `LLVMAst.execFn` on `args` via `checkWellFormed` + `ppModule_roundtrip`
(zero string-parser invocations during kernel reduction). -/
def checkSimdFnExecArgs (m : LNIR0.Module) (fnName : String) (args : List LLVMVal)
    (fuel : Nat) (expected : UInt64) : Bool :=
  match assembleModule m .x86_64 with
  | none => false
  | some base =>
    let ll := rawSimdModule base m defaultSimdProfile
    checkWellFormed ll &&
    (countVectorizedFns ll == 1) &&
    match ll.fns.find? (·.name == fnName) with
    | none => false
    | some fn => execFn ll fn args fuel == .returned (some (.bits .i64 expected.toBitVec))

def checkSimdFnExec (m : LNIR0.Module) (fnName : String) (fuel : Nat) (expected : UInt64) : Bool :=
  checkSimdFnExecArgs m fnName [] fuel expected

theorem simdFnExecArgs_of_check {m : LNIR0.Module} {fnName : String} {args : List LLVMVal}
    {fuel : Nat} {expected : UInt64}
    (h : checkSimdFnExecArgs m fnName args fuel expected = true) :
    ∃ ll fn,
      lowerModuleSimdChecked m .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == fnName) = some fn ∧
      execFn ll fn args fuel = .returned (some (.bits .i64 expected.toBitVec)) := by
  unfold checkSimdFnExecArgs at h
  cases hAsm : assembleModule m .x86_64 with
  | none => rw [hAsm] at h; cases h
  | some base =>
    rw [hAsm] at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hWf, hCnt⟩, hFn⟩ := h
    let ll := rawSimdModule base m defaultSimdProfile
    have hLow : lowerModuleSimdChecked m .x86_64 = some ll := by
      simp [lowerModuleSimdChecked, lowerSimdFrom, hAsm, verifyModuleRoundtrip_of_checkWellFormed hWf, ll]
    have hParse := (lowerModuleSimdChecked_roundtrip hLow).choose_spec.2.2
    cases hf : ll.fns.find? (·.name == fnName) with
    | none => rw [hf] at hFn; cases hFn
    | some fn =>
      rw [hf] at hFn
      exact ⟨ll, fn, hLow, hParse, beq_iff_eq.mp hCnt, hf, beq_iff_eq.mp hFn⟩

theorem simdFnExec_of_check {m : LNIR0.Module} {fnName : String} {fuel : Nat} {expected : UInt64}
    (h : checkSimdFnExec m fnName fuel expected = true) :
    ∃ ll fn,
      lowerModuleSimdChecked m .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == fnName) = some fn ∧
      execFn ll fn [] fuel = .returned (some (.bits .i64 expected.toBitVec)) :=
  simdFnExecArgs_of_check h

/-! ### Family 1: `<4 x i64>` Borrow-Free SWAR Zero-Byte Scan (`hi = 11 = 2 * 4 + 3`, `init = 5`) -/

def swar11Decl : Decl :=
  { name := "swar_zero_11"
  , params := []
  , retTy := .scalar .i64
  , body := swarZeroRefBody 11 5 }

def swar11Mod : LNIR0.Module :=
  { moduleName := "Wave8Swar11", decls := [swar11Decl] }

theorem wave8_simdFnLower_swar11_end_to_end :
    let sum := (List.range 11).foldl swarStep 5
    Runs swar11Decl.body sum ∧
    ∃ ll fn,
      lowerModuleSimdChecked swar11Mod .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == "swar_zero_11") = some fn ∧
      execFn ll fn [] 64 = .returned (some (.bits .i64 sum.toBitVec)) :=
  ⟨swarZeroRef_runs 11 5, simdFnExec_of_check (by decide +kernel)⟩

/-! ### Family 2: `<4 x i64>` Cost-Gated Harley–Seal CSA `triAdd64` (`hi = 35 = 8 * 4 + 3`, `init = 7`) -/

def triAdd35Decl : Decl :=
  { name := "tri_add_csa_35"
  , params := []
  , retTy := .scalar .i64
  , body := triAddRefBody 35 7 }

def triAdd35Mod : LNIR0.Module :=
  { moduleName := "Wave8TriAddCsa35", decls := [triAdd35Decl] }

theorem wave8_simdFnLower_triAddCsa35_end_to_end :
    let sum := (List.range 35).foldl triAddStep 7
    SimdChoose.preferHarleySealCsa (35 / 4) = true ∧
    Runs triAdd35Decl.body sum ∧
    ∃ ll fn,
      lowerModuleSimdChecked triAdd35Mod .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == "tri_add_csa_35") = some fn ∧
      execFn ll fn [] 128 = .returned (some (.bits .i64 sum.toBitVec)) :=
  ⟨by decide, triAddRef_runs 35 7, simdFnExec_of_check (by decide +kernel)⟩

/-! ### Family 3: `<16 x i8>` Langdale–Lemire AND-Nibble LUT (`hi = 35 = 2 * 16 + 3`, JSON Whitespace) -/

def jsonWsBytes : List UInt8 := [0x20, 0x09, 0x0A, 0x0D]

def nibble35Decl : Decl :=
  { name := "nibble_ws_35"
  , params := []
  , retTy := .scalar .i64
  , body := nibbleClassifyRefBody 35 0 jsonWsBytes }

def nibble35Mod : LNIR0.Module :=
  { moduleName := "Wave8Nibble35", decls := [nibble35Decl] }

theorem wave8_simdFnLower_nibble35_end_to_end :
    let sum := (List.range 35).foldl (nibbleStep jsonWsBytes) 0
    Runs nibble35Decl.body sum ∧
    ∃ ll fn,
      lowerModuleSimdChecked nibble35Mod .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == "nibble_ws_35") = some fn ∧
      execFn ll fn [] 64 = .returned (some (.bits .i64 sum.toBitVec)) :=
  ⟨nibbleClassifyRef_runs 35 0 jsonWsBytes, simdFnExec_of_check (by decide +kernel)⟩

/-! ### Family 3b: `<32 x i8>` 256-Bit Langdale–Lemire AND-Nibble LUT (`hi = 67 = 2 * 32 + 3`, 9-Byte JSON Structural Set) -/

def json9Bytes : List UInt8 := [0x20, 0x09, 0x0A, 0x0D, 0x2C, 0x3A, 0x5B, 0x5D, 0x7B]

def nibble9byte67Decl : Decl :=
  { name := "nibble_9byte_67"
  , params := []
  , retTy := .scalar .i64
  , body := nibbleClassifyRefBody 67 3 json9Bytes }

def nibble9byte67Mod : LNIR0.Module :=
  { moduleName := "Wave8Nibble9Byte67", decls := [nibble9byte67Decl] }

theorem wave8_simdFnLower_nibble9byte67_end_to_end :
    let sum := (List.range 67).foldl (nibbleStep json9Bytes) 3
    Runs nibble9byte67Decl.body sum ∧
    ∃ ll fn,
      lowerModuleSimdChecked nibble9byte67Mod .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == "nibble_9byte_67") = some fn ∧
      execFn ll fn [] 128 = .returned (some (.bits .i64 sum.toBitVec)) :=
  ⟨nibbleClassifyRef_runs 67 3 json9Bytes, simdFnExec_of_check (by decide +kernel)⟩

/-! ### Family 4: Runtime-Parameterized `<4 x i64>` `sumSquares` Range Fold (`n = 11 = 2 * 4 + 3`, `init = 5`) -/

def sumSquaresParamDecl : Decl :=
  { name := "l_sumSquares"
  , params := [{ id := 0, name := "n", ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body := kWaySquareBodyParam4 0 5 }

def sumSquaresParamMod : LNIR0.Module :=
  { moduleName := "Wave8SumSquaresParam", decls := [sumSquaresParamDecl] }

theorem wave8_simdFnLower_sumSquaresParam11_end_to_end :
    let sum := (List.range 11).foldl squareStep 5
    OmniEval {} [(0, word 11)] [] {} sumSquaresParamDecl.body (returns sum) ∧
    ∃ ll fn,
      lowerModuleSimdChecked sumSquaresParamMod .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == "l_sumSquares") = some fn ∧
      execFn ll fn [.bits .i64 11#64] 64 = .returned (some (.bits .i64 sum.toBitVec)) :=
  ⟨kWaySquareBodyParam4_omni {} 0 11 5 [(0, word 11)] [] {} (returns ((List.range 11).foldl squareStep 5))
     rfl ⟨rfl, rfl⟩,
   simdFnExecArgs_of_check (by decide +kernel)⟩

/-! ## 4. Bounded Multi-Op Pure-DAG & Multi-Arg `.jmp` (`.obj` Pass-Through) `SelectConvert` Proofs -/

/-- 3-step vs 2-step pure-DAG `Code.guard` diamond (previously rejected under Wave 4's `≤ 1`-op budget):
    `if a < b then ((a + b) << 1) ^ b else (a - b) | 7`. -/
def multiOpDagGuardDecl : Decl :=
  { name := "multi_op_dag_guard"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .guard (.wordUlt .i64 0 1)
        (.letOp 2 (.scalar .i64) (.add .i64) [0, 1] <|
         .letLit 3 (.scalar .i64) (.word .i64 1) <|
         .letOp 4 (.scalar .i64) (.shl .i64) [2, 3] <|
         .letOp 5 (.scalar .i64) (.bxor .i64) [4, 1] <|
         .ret 5)
        (.letOp 6 (.scalar .i64) (.sub .i64) [0, 1] <|
         .letLit 7 (.scalar .i64) (.word .i64 7) <|
         .letOp 8 (.scalar .i64) (.bor .i64) [6, 7] <|
         .ret 8) }

def multiOpDagGuardMod : LNIR0.Module :=
  { moduleName := "Wave8MultiOpDagSelect", decls := [multiOpDagGuardDecl] }

/-- `SelectConvert` flattens the 3-step / 3-step pure-DAG `Code.guard` diamond into a single
straight-line block ending in `PrimOp.select .i64`, refining `multiOpDagGuardMod` under `wpAdm`. -/
theorem wave8_selectConvert_multiop_dag_refines :
    (SelectConvert.runModule multiOpDagGuardMod).decls.map (·.body) =
      [.letOp 9 (.scalar .i64) (.add .i64) [0, 1] <|
       .letLit 10 (.scalar .i64) (.word .i64 1) <|
       .letOp 11 (.scalar .i64) (.shl .i64) [9, 10] <|
       .letOp 12 (.scalar .i64) (.bxor .i64) [11, 1] <|
       .letOp 13 (.scalar .i64) (.sub .i64) [0, 1] <|
       .letLit 14 (.scalar .i64) (.word .i64 7) <|
       .letOp 15 (.scalar .i64) (.bor .i64) [13, 14] <|
       .letOp 16 (.scalar .i1) (.ult .i64) [0, 1] <|
       .letOp 17 (.scalar .i64) (.select .i64) [16, 12, 15] <|
       .ret 17] ∧
    ModRefines (fun _ _ _ _ => False) wpAdm
      multiOpDagGuardMod (SelectConvert.runModule multiOpDagGuardMod) :=
  ⟨rfl, (selectConvert_passSound_witness multiOpDagGuardMod trivial).2⟩

/-- 4-argument join point `jp 1 [objPtr : .obj, idx : .i64, accA : .i64, accB : .i64]` where an
inner `Code.guard` diamond passes `objPtr : .obj` and `nextIdx : .i64` identically on both arms
while computing distinct `(accA', accB')` pairs (`2`-step DAG per arm). -/
def multiArgObjJmpDecl : Decl :=
  { name := "multi_arg_obj_jmp"
  , params :=
      [ { id := 0, ty := .obj }
      , { id := 1, ty := .scalar .i64 }
      , { id := 2, ty := .scalar .i64 }
      , { id := 3, ty := .scalar .i64 } ]
  , retTy := .scalar .i64
  , body :=
      .jp 1
        [ { id := 10, ty := .obj }
        , { id := 11, ty := .scalar .i64 }
        , { id := 12, ty := .scalar .i64 }
        , { id := 13, ty := .scalar .i64 } ]
        (.letOp 14 (.scalar .i64) (.add .i64) [12, 13] (.ret 14))
        (.letLit 4 (.scalar .i64) (.word .i64 1) <|
         .letOp 5 (.scalar .i64) (.add .i64) [1, 4] <|
         .letOp 6 (.scalar .i64) (.add .i64) [2, 3] <|
         .guard (.wordUlt .i64 1 6)
           (.letOp 7 (.scalar .i64) (.add .i64) [2, 1] <|
            .letOp 8 (.scalar .i64) (.bxor .i64) [3, 1] <|
            .jmp 1 [0, 5, 7, 8])
           (.letOp 15 (.scalar .i64) (.sub .i64) [2, 1] <|
            .letOp 16 (.scalar .i64) (.bor .i64) [3, 1] <|
            .jmp 1 [0, 5, 15, 16])) }

def multiArgObjJmpMod : LNIR0.Module :=
  { moduleName := "Wave8MultiArgObjJmpSelect", decls := [multiArgObjJmpDecl] }

/-- `SelectConvert` passes identical `0 : .obj` and `5 : .i64` join arguments straight through
without touching `.obj` in `PrimOp.select`, emits two chained `.select .i64` bindings for the
differing scalar accumulators, and refines `multiArgObjJmpMod` under `wpAdm`. -/
theorem wave8_selectConvert_multiarg_obj_jmp_refines :
    (SelectConvert.runModule multiArgObjJmpMod).decls.map (·.body) =
      [.jp 1
        [ { id := 10, ty := .obj }
        , { id := 11, ty := .scalar .i64 }
        , { id := 12, ty := .scalar .i64 }
        , { id := 13, ty := .scalar .i64 } ]
        (.letOp 14 (.scalar .i64) (.add .i64) [12, 13] (.ret 14))
        (.letLit 4 (.scalar .i64) (.word .i64 1) <|
         .letOp 5 (.scalar .i64) (.add .i64) [1, 4] <|
         .letOp 6 (.scalar .i64) (.add .i64) [2, 3] <|
         .letOp 17 (.scalar .i64) (.add .i64) [2, 1] <|
         .letOp 18 (.scalar .i64) (.bxor .i64) [3, 1] <|
         .letOp 19 (.scalar .i64) (.sub .i64) [2, 1] <|
         .letOp 20 (.scalar .i64) (.bor .i64) [3, 1] <|
         .letOp 21 (.scalar .i1) (.ult .i64) [1, 6] <|
         .letOp 22 (.scalar .i64) (.select .i64) [21, 17, 19] <|
         .letOp 23 (.scalar .i64) (.select .i64) [21, 18, 20] <|
         .jmp 1 [0, 5, 22, 23])] ∧
    ModRefines (fun _ _ _ _ => False) wpAdm
      multiArgObjJmpMod (SelectConvert.runModule multiArgObjJmpMod) :=
  ⟨rfl, (selectConvert_passSound_witness multiArgObjJmpMod trivial).2⟩

/-- **Two-Sided `FALSE_GOAL` Regression 2**: when two `.jmp` arms pass *distinct* `.obj` variables
(`0 ≠ 1`, absent from `TyEnv`), `SelectConvert` refuses conversion (`runDecl = id`) because
emitting `PrimOp.select` on runtime `.ptr` values traps (`evalPrimOp = none`) while the original
branching join evaluates cleanly in `OmniEval`. -/
def differingObjJmpDecl : Decl :=
  { name := "differing_obj_jmp"
  , params :=
      [ { id := 0, ty := .obj }
      , { id := 1, ty := .obj }
      , { id := 2, ty := .scalar .i64 }
      , { id := 3, ty := .scalar .i64 } ]
  , retTy := .scalar .i64
  , body :=
      .jp 1 [{ id := 10, ty := .obj }, { id := 11, ty := .scalar .i64 }]
        (.ret 11)
        (.guard (.wordUlt .i64 2 3)
          (.jmp 1 [0, 2])
          (.jmp 1 [1, 3])) }

theorem false_goal_select_differing_obj_jmp_rejected :
    SelectConvert.runDecl differingObjJmpDecl = differingObjJmpDecl ∧
    (∀ (h : Heap) (a0 a1 : Addr),
      evalPrimOp (.select .i64) [.word .i1 1#64, .ptr a0, .ptr a1] h = none) ∧
    (∀ (h : Heap) (a0 a1 : Addr),
      OmniEval {} [(0, .ptr a0), (1, .ptr a1), (2, word 10), (3, word 20)] [] h
        differingObjJmpDecl.body (fun v h' => v = word 10 ∧ h' = h)) := by
  refine ⟨rfl, fun _ _ _ => rfl, fun h a0 a1 => ?_⟩
  unfold differingObjJmpDecl
  dsimp only
  exact .jp (.guardTrue rfl (.jmp rfl rfl rfl (.ret rfl rfl ⟨rfl, rfl⟩)))

/-! ## 5. Wave 12 Runtime-Parameterized Multi-Width `SimdFnLower` Soundness & End-to-End Witnesses -/

private theorem bitmask_pow2_eq_shr_shl (n : BitVec 64) (k : Nat) (_hk : k ≤ 5)
    (hMask : ∀ i < 64, (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k)) :
    n &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1)) = (n >>> k) <<< k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hMask i hi, BitVec.getLsbD_shiftLeft]
  by_cases hik : i < k
  · simp [hi, hik]
  · simp [hi, hik, BitVec.getLsbD_ushiftRight, show k + (i - k) = i by omega]

private theorem mask_lsb_pow2 (k : Nat) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) :
    ∀ i < 64, (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rcases hk with rfl | rfl | rfl | rfl
  · intro i _
    by_cases h2 : i < 2
    · rcases i with _ | _ | i <;> first | decide | omega
    · simp only [h2, decide_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro i _
    by_cases h3 : i < 3
    · rcases i with _ | _ | _ | i <;> first | decide | omega
    · simp only [h3, decide_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro i _
    by_cases h4 : i < 4
    · rcases i with _ | _ | _ | _ | i <;> first | decide | omega
    · simp only [h4, decide_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro i _
    by_cases h5 : i < 5
    · rcases i with _ | _ | _ | _ | _ | i <;> first | decide | omega
    · simp only [h5, decide_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **Overflow-Free Vector-Bound Bitmask Identity** (`0 bv_decide`):
for every power-of-two lane width `lanes ∈ {4, 8, 16, 32}` (`validPow2Lanes lanes = true`) and
every `n : BitVec 64` across the full `[0, 2^64)` range, `%ln.simd.vhi = %n & ~(lanes - 1)` in
`buildParamVectorLoopFn` equals `(n.toNat / lanes) * lanes` with zero unsigned wraparound. -/
theorem bitmask_vecHi_eq_div_mul {lanes : Nat} (n : BitVec 64)
    (hLanes : validPow2Lanes lanes = true) :
    (n &&& ~~~(BitVec.ofNat 64 (lanes - 1))).toNat = (n.toNat / lanes) * lanes := by
  have hCases : lanes = 4 ∨ lanes = 8 ∨ lanes = 16 ∨ lanes = 32 := by
    unfold validPow2Lanes at hLanes
    simp only [Bool.or_eq_true, beq_iff_eq] at hLanes
    rcases hLanes with ((h | h) | h) | h <;> simp [h]
  have hPow : ∃ k, (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) ∧ lanes = 2 ^ k := by
    rcases hCases with rfl | rfl | rfl | rfl
    · exact ⟨2, Or.inl rfl, rfl⟩
    · exact ⟨3, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨5, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  obtain ⟨k, hk, rfl⟩ := hPow
  have hkLe : k ≤ 5 := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  rw [bitmask_pow2_eq_shr_shl n k hkLe (mask_lsb_pow2 k hk)]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hLt : (n.toNat / 2 ^ k) * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self n.toNat (2 ^ k)) n.isLt
  exact Nat.mod_eq_of_lt hLt

/-- **Two-Sided `FALSE_GOAL` Regression 3**: `buildParamVectorLoopFn` rejects SSA parameter names
that collide with vector-skeleton block labels, phis, or entry bounds registers (`"entry"`, `"vi"`,
`"ln.simd.vhi"`), while accepting disjoint parameter names (`"x0"`). -/
theorem false_goal_param_reg_collision_rejected :
    buildParamVectorLoopFn "f" { name := "entry", ty := .int .i64 } 0 4
      (packIndexVec4i64Instrs ++ swarZeroByteInstrs 4 ++ accumVec4i64Instrs) swarZeroRemInstrs = none ∧
    buildParamVectorLoopFn "f" { name := "vi", ty := .int .i64 } 0 4
      (packIndexVec4i64Instrs ++ swarZeroByteInstrs 4 ++ accumVec4i64Instrs) swarZeroRemInstrs = none ∧
    buildParamVectorLoopFn "f" { name := "ln.simd.vhi", ty := .int .i64 } 0 4
      (packIndexVec4i64Instrs ++ swarZeroByteInstrs 4 ++ accumVec4i64Instrs) swarZeroRemInstrs = none ∧
    (buildParamVectorLoopFn "f" { name := "x0", ty := .int .i64 } 0 4
      (packIndexVec4i64Instrs ++ swarZeroByteInstrs 4 ++ accumVec4i64Instrs) swarZeroRemInstrs).isSome = true := by
  decide +kernel

/-- Deterministic fuel-bounded interpreter for call-free `LNIR0.Code` (certifying concrete `OmniEval`
runs via pure kernel reduction with `0 native_decide` and `0 Lean.ofReduceBool`). -/
def evalClosedCode : Nat → VarEnv → JPEnv → Heap → Code → Option (Val × Heap)
  | 0, _, _, _, _ => none
  | _ + 1, env, _, h, .ret x => do
    let v ← env.lookup? x
    if valWellFormed h v then some (v, h) else none
  | fuel + 1, env, jps, h, .letLit dst _ lit k =>
    evalClosedCode fuel (env.bind dst (evalLit lit)) jps h k
  | fuel + 1, env, jps, h, .letOp dst _ op args k => do
    let vs ← args.mapM env.lookup?
    let v ← evalPrimOp op vs h
    evalClosedCode fuel (env.bind dst v) jps h k
  | fuel + 1, env, jps, h, .jp id params body k =>
    evalClosedCode fuel env (JPEntry.mk id params env jps body :: jps.filter (·.id != id)) h k
  | fuel + 1, env, jps, h, .jmp id args => do
    let vs ← args.mapM env.lookup?
    match jps.find? (·.id == id) with
    | some (.mk jid params capEnv capJps body) =>
      if jid == id then do
        let env' ← bindParamList params vs capEnv
        evalClosedCode fuel env'
          (JPEntry.mk id params capEnv capJps body :: capJps.filter (·.id != id)) h body
      else none
    | none => none
  | fuel + 1, env, jps, h, .guard cond fast ref => do
    match ← evalGuard cond env h with
    | true => evalClosedCode fuel env jps h fast
    | false => evalClosedCode fuel env jps h ref
  | _, _, _, _, _ => none

theorem evalClosedCode_omni {prog : ProgEnv} {fuel : Nat} {env : VarEnv} {jps : JPEnv}
    {h h' : Heap} {c : Code} {v : Val}
    (he : evalClosedCode fuel env jps h c = some (v, h')) :
    OmniEval prog env jps h c (fun v1 h1 => v1 = v ∧ h1 = h') := by
  induction fuel generalizing env jps h c with
  | zero => simp [evalClosedCode] at he
  | succ fuel' ih =>
    cases c with
    | ret x =>
      simp only [evalClosedCode, Option.bind_eq_bind] at he
      cases hlk : env.lookup? x with
      | none => simp [hlk] at he
      | some vx =>
        simp only [hlk, Option.bind_some] at he
        cases hwf : valWellFormed h vx with
        | false => simp [hwf] at he
        | true =>
          simp only [hwf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          exact .ret hlk hwf ⟨rfl, rfl⟩
    | letLit dst ty lit k => exact .letLit (ih he)
    | letOp dst ty op args k =>
      simp only [evalClosedCode, Option.bind_eq_bind] at he
      cases hm : args.mapM env.lookup? with
      | none => simp [hm] at he
      | some vs =>
        simp only [hm, Option.bind_some] at he
        cases ho : evalPrimOp op vs h with
        | none => simp [ho] at he
        | some vo =>
          simp only [ho, Option.bind_some] at he
          exact .letOp hm ho (ih he)
    | jp id params body k => exact .jp (ih he)
    | jmp id args =>
      simp only [evalClosedCode, Option.bind_eq_bind] at he
      cases hm : args.mapM env.lookup? with
      | none => simp [hm] at he
      | some vs =>
        simp only [hm, Option.bind_some] at he
        cases hf : jps.find? (·.id == id) with
        | none => simp [hf] at he
        | some entry =>
          cases entry with
          | mk jid params capEnv capJps body =>
            simp only [hf] at he
            split at he <;> try cases he
            rename_i hjEq; simp only [beq_iff_eq] at hjEq; subst hjEq
            cases hb : bindParamList params vs capEnv with
            | none => simp [hb] at he
            | some env' =>
              simp only [hb, Option.bind_some] at he
              exact .jmp hm hf hb (ih he)
    | guard cond fast ref =>
      simp only [evalClosedCode, Option.bind_eq_bind] at he
      cases hg : evalGuard cond env h with
      | none => simp [hg] at he
      | some b =>
        simp only [hg, Option.bind_some] at he
        cases b
        · exact .guardFalse hg (ih he)
        · exact .guardTrue hg (ih he)
    | _ => simp [evalClosedCode] at he

/-! ### Family 5: Runtime-Parameterized `<4 x i64>` `swarZero64Param` (`n = 11 = 2 * 4 + 3`, `init = 5`) -/

def swarZeroParamDecl : Decl :=
  { name := "l_swarZeroParam"
  , params := [{ id := 0, name := "n", ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body := swarZeroBodyParam 0 5 }

def swarZeroParamMod : LNIR0.Module :=
  { moduleName := "Wave12SwarZeroParam", decls := [swarZeroParamDecl] }

theorem wave12_simdFnLower_swarZeroParam11_end_to_end :
    let sum := (List.range 11).foldl swarStep 5
    OmniEval {} [(0, word 11)] [] {} swarZeroParamDecl.body (returns sum) ∧
    ∃ ll fn,
      lowerModuleSimdChecked swarZeroParamMod .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == "l_swarZeroParam") = some fn ∧
      execFn ll fn [.bits .i64 11#64] 64 = .returned (some (.bits .i64 sum.toBitVec)) :=
  ⟨evalClosedCode_omni (fuel := 256) (by decide +kernel),
   simdFnExecArgs_of_check (by decide +kernel)⟩

/-! ### Family 6: Runtime-Parameterized `<4 x i64>` `swarPopcount64Param` (`n = 11 = 2 * 4 + 3`, `init = 5`) -/

def swarPopStep (acc : UInt64) (i : Nat) : UInt64 :=
  acc + UInt64.ofBitVec (popcountSwar64 (UInt64.ofNat i).toBitVec)

def swarPopcountParamDecl : Decl :=
  { name := "l_swarPopcountParam"
  , params := [{ id := 0, name := "n", ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body := swarPopcountBodyParam 0 5 }

def swarPopcountParamMod : LNIR0.Module :=
  { moduleName := "Wave12SwarPopcountParam", decls := [swarPopcountParamDecl] }

theorem wave12_simdFnLower_swarPopcountParam11_end_to_end :
    let sum := (List.range 11).foldl swarPopStep 5
    OmniEval {} [(0, word 11)] [] {} swarPopcountParamDecl.body (returns sum) ∧
    ∃ ll fn,
      lowerModuleSimdChecked swarPopcountParamMod .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == "l_swarPopcountParam") = some fn ∧
      execFn ll fn [.bits .i64 11#64] 64 = .returned (some (.bits .i64 sum.toBitVec)) :=
  ⟨evalClosedCode_omni (fuel := 512) (by decide +kernel),
   simdFnExecArgs_of_check (by decide +kernel)⟩

/-! ### Family 7: Runtime-Parameterized `<16 x i8>` `nibbleClassify8Param` (`n = 35 = 2 * 16 + 3`, JSON Whitespace) -/

def jsonWsLoTbl : Nat :=
  match synthNibbleTables? jsonWsBytes with | some (l, _) => l | none => 0

def jsonWsHiTbl : Nat :=
  match synthNibbleTables? jsonWsBytes with | some (_, h) => h | none => 0

def nibbleParamDecl : Decl :=
  { name := "l_nibbleParam"
  , params := [{ id := 0, name := "n", ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body := nibbleClassifyBodyParam 0 0 jsonWsLoTbl jsonWsHiTbl }

def nibbleParamMod : LNIR0.Module :=
  { moduleName := "Wave12NibbleParam", decls := [nibbleParamDecl] }

theorem wave12_simdFnLower_nibbleParam35_end_to_end :
    let sum := (List.range 35).foldl (nibbleStep jsonWsBytes) 0
    OmniEval {} [(0, word 35)] [] {} nibbleParamDecl.body (returns sum) ∧
    ∃ ll fn,
      lowerModuleSimdChecked nibbleParamMod .x86_64 = some ll ∧
      parseModule (PP.ppModule ll) = some ll ∧
      countVectorizedFns ll = 1 ∧
      ll.fns.find? (·.name == "l_nibbleParam") = some fn ∧
      execFn ll fn [.bits .i64 35#64] 96 = .returned (some (.bits .i64 sum.toBitVec)) :=
  ⟨evalClosedCode_omni (fuel := 2048) (by decide +kernel),
   simdFnExecArgs_of_check (by decide +kernel)⟩

end LeanNative.Proofs.Lowering.SimdFnLowerProofs
