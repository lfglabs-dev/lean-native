import LeanNative.Proofs.Passes.PipelineRefines
import LeanNative.Backend.VeIRValidator

/-!
# Wave 4 Summit Contracts & Two-Sided Regressions (`LeanNative.Proofs.Passes.Wave4UnboxSelectRules`)

Human Spec Card (`formal-specs` Summit Contract Criteria):
- **Repo / Base**: `lfglabs-dev/lean-native` (`origin/main` `673e96b9`)
- **Covered Files**:
  - `LeanNative/Transform/UnboxScalarTuple.lean` (`weakTuples` across `.rcDec` / `.rcInc` / `.alloc`)
  - `LeanNative/Proofs/Passes/{UnboxFacts,UnboxLookup,UnboxSimJP,UnboxSimOps,UnboxSimAlloc,UnboxSim}.lean`
  - `LeanNative/Transform/SelectConvert.lean` (`TyEnv`, `TotalBinOp`, `TotalUnaOp`, `tryGuardSelect?`, `tryCasesSelect?`)
  - `LeanNative/Proofs/Passes/SelectConvertProofs.lean` (`selectConvert_passSound`)
  - `LeanNative/Transform/Pipeline.lean` & `LeanNative/Proofs/Passes/PipelineRefines.lean`
  - `LeanNative/Backend/VeIRValidator.lean` (two-polarity LLVM `VeIRWord` poison bridge)

- **Proved (`kernel-checked`)**:
  1. `wave4_weakTupleFact_survives_rcDec`: Any scalar tuple fact (`WeakTupleFact env h f`) is
     preserved by any successful reference-count decrement cascade (`heapRcDec h v n = some h'`),
     even when `v` drops an unrelated object tree or decrements the tuple itself.
  2. `wave4_unbox_elides_boxed64_across_rcDec`: `UnboxScalarTuple` (combining `#426`'s `heldTuples`
     with `weakTuples`, which uniquely preserves scalar-slot forwarding across `.rcDec` after
     object-field variable shadowing as tested in `Wave4UnboxSelectTests.reboundObjFieldAcrossDropDecl`)
     forwards `projScalar` across an intervening `.rcDec` and eliminates both the 64-bit scalar heap
     `.alloc` and its matching `.rcDec`, with `ModRefines` soundness under `UnboxSim.unboxAdm`.
  3. `wave4_selectConvert_guard_diamond_refines`: `SelectConvert` rewrites a guarded scalar ALU
     diamond (`guard (.wordUlt .i64 0 1) (x + y) (x - y)`) into straight-line `PrimOp.select .i64`
     and refines the source module under `WordPeepholePass.wpAdm`.
  4. `wave4_selectConvert_cases_jp_loop_refines`: `SelectConvert` rewrites a loop-body literal
     `Code.cases` switch jumping to a join-point header (`.jmp 1 [v]`) into straight-line
     `PrimOp.select .i64` and refines the source module under `WordPeepholePass.wpAdm`.
  5. `wave4_veir_select_speculate_add_sub_refines`: `VeIRLeafRefines2` soundness of speculative
     `LLVMInstr.add` + `LLVMInstr.sub` + `LLVMInstr.icmp .ult` + `LLVMInstr.select` in the
     explicit poison-aware `VeIRValidator` leaf LLVM domain.
  6. `wave4_veir_select_blocks_unselected_poison`: `LLVMInstr.select` with a defined `.i1`
     condition (`1#64` or `0#64`) blocks `.poison` on the unselected arm in `VeIRValidator`.

- **Mutant-Refuted (`FALSE_GOAL` two-sided regressions, `kernel-checked`)**:
  1. `false_goal_projObj_across_rcDec_dangling_refuted`: Forwarding `projObj` (object pointers,
     rather than scalar words) across `.rcDec` produces a dangling `Val.ptr` (`h'.lookup? = none`).
  2. `false_goal_weakTuple_across_reuse_refuted`: Retaining `WeakTupleFact` across `Code.reuse` is
     unsound because in-place `Heap.reuse` (`rc = 1`) overwrites the cell's scalar payload at the
     same address `< h.nextAddr`.
  3. `false_goal_cases_untyped_scrut_select_refuted`: Converting `Code.cases` with a default arm to
     `PrimOp.eq` + `PrimOp.select` without `lookupTy? tenv scrut = some scrutTy` fails `RefinesOn`
     when `scrut` holds a heap pointer `.ptr a` (where `matchCases` takes `default`, while
     `PrimOp.eq` gets stuck).
  4. `false_goal_veir_select_speculate_udiv_ub_refuted`: Speculating `LLVMInstr.udiv` before
     `LLVMInstr.select` fails `VeIRLeafRefines2` (`VeIROutcome.ub` when divisor is `0#64` even when
     guarded out).
  5. `false_goal_veir_select_poison_cond_propagates`: Two-polarity poison contrast: when the
     `select` condition itself is `.poison`, `LLVMInstr.select` yields `.poison` even when both
     arms hold identical defined `.bits .i64 v`.

- **Outside Scope**:
  - Multi-parameter join-point `select` conversion (more than 1 `jp` argument) and cross-`jp`
    cyclic `weakTuples` propagation across `Code.reuse`-containing loop bodies.
-/

namespace LeanNative.Proofs.Passes.Wave4UnboxSelectRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm (EnvNorm HeapNorm)
open LeanNative.Proofs.Passes.UnboxSim
open LeanNative.Proofs.Passes.SelectConvertProofs
open LeanNative.Proofs.Passes.WordPeepholePass
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.VeIRValidator

/-! ## 1. `WeakTupleFact` survival across arbitrary `.rcDec` & 64-bit boxed-scalar elision -/

/-- Any `WeakTupleFact` survives an arbitrary reference-count decrement cascade `heapRcDec`:
    decrements either lower `rc` without altering `objs.length`/`scalars`, or erase a dead cell
    without allocating or overwriting any address `< h.nextAddr`. -/
theorem wave4_weakTupleFact_survives_rcDec
    {env : VarEnv} {h h' : Heap} {v : Val} {n : Nat}
    {f : VarId × Nat × List (VarId × ScalarTy)}
    (hDec : heapRcDec h v n = some h')
    (hFact : WeakTupleFact env h f) :
    WeakTupleFact env h' f := by
  have hUF : UFacts { weakTuples := [f] } env h :=
    ⟨fun _ hm => by simp at hm,
     fun _ hm => by simp at hm,
     fun _ hm => by simp at hm,
     fun g hm => by simp only [List.mem_singleton] at hm; subst hm; exact hFact⟩
  exact (ufacts_rcDec hDec hUF).2.2.2 f (by simp)

/-- Canonical 64-bit boxed scalar / 1-field tuple across an intervening `.rcDec 1 1`:
    `alloc 2 0 [] [(0, .i64)]; rcDec 1 1; let 3 := projScalar 0 .i64 [2]; rcDec 2 1; ret 3`. -/
def boxed64AcrossDropDecl : Decl :=
  { name := "unbox_across_drop"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .obj }]
  , retTy := .scalar .i64
  , body :=
      .alloc 2 0 [] [(0, .i64)] <|
      .rcDec 1 1 <|
      .letOp 3 (.scalar .i64) (.projScalar 0 .i64) [2] <|
      .rcDec 2 1 <|
      .ret 3 }

def boxed64AcrossDropMod : Module :=
  { moduleName := "Wave4BoxedDrop", decls := [boxed64AcrossDropDecl] }

/-- `UnboxScalarTuple` (with both `heldTuples` and `weakTuples` active; see
    `Wave4UnboxSelectTests.reboundObjFieldAcrossDropDecl` for the object-field-shadowing case where
    `heldTuples` erases and `weakTuples` uniquely forwards) forwards `projScalar 0 .i64 [2]` across
    `.rcDec 1 1` and eliminates both `.alloc 2` and `.rcDec 2 1` in one pass, preserving
    whole-module `ModRefines` soundness on `unboxAdm`. -/
theorem wave4_unbox_elides_boxed64_across_rcDec :
    (UnboxScalarTuple.runModule boxed64AcrossDropMod).decls.map (·.body) =
      [.rcDec 1 1 (.letOp 3 (.scalar .i64) .copy [0] (.ret 3))] ∧
    ModRefines (fun _ _ _ _ => False) unboxAdm
      boxed64AcrossDropMod (UnboxScalarTuple.runModule boxed64AcrossDropMod) :=
  ⟨rfl, (unbox_passSound PerceusSim.perceus_extRename_false extNorm_false
    boxed64AcrossDropMod trivial).2⟩

/-! ## 2. `SelectConvert` branchless diamond & loop-header `cases -> select` refinement -/

/-- Guarded scalar ALU diamond:
    `if x <u y then x + y else x - y` via `Code.guard (.wordUlt .i64 0 1)`. -/
def guardAluDiamondDecl : Decl :=
  { name := "guard_alu_diamond"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .guard (.wordUlt .i64 0 1)
        (.letOp 2 (.scalar .i64) (.add .i64) [0, 1] (.ret 2))
        (.letOp 3 (.scalar .i64) (.sub .i64) [0, 1] (.ret 3)) }

def guardAluDiamondMod : Module :=
  { moduleName := "Wave4GuardSelect", decls := [guardAluDiamondDecl] }

/-- `SelectConvert` converts `guardAluDiamondMod` into branchless `add + sub + ult + select`
    and refines the guarded module on `wpAdm`. -/
theorem wave4_selectConvert_guard_diamond_refines :
    (SelectConvert.runModule guardAluDiamondMod).decls.map (·.body) =
      [.letOp 4 (.scalar .i64) (.add .i64) [0, 1] <|
       .letOp 5 (.scalar .i64) (.sub .i64) [0, 1] <|
       .letOp 6 (.scalar .i1) (.ult .i64) [0, 1] <|
       .letOp 7 (.scalar .i64) (.select .i64) [6, 4, 5] <|
       .ret 7] ∧
    ModRefines (fun _ _ _ _ => False) wpAdm
      guardAluDiamondMod (SelectConvert.runModule guardAluDiamondMod) :=
  ⟨rfl, (selectConvert_passSound_witness guardAluDiamondMod trivial).2⟩

/-- Cyclic/join-point `Code.cases` diamond jumping to a single-scalar join point `.jmp 1 [v]`:
    dominating `band [0, 1]` establishes `TyEnv` facts `0 : .i64`, `1 : .i64`, `2 : .i64`,
    enabling `cases 2 [0 => acc + x] def (acc ^ x)` to become straight-line branchless
    `.select .i64` ending in `.jmp 1 [sel]`. -/
def casesJpLoopStepDecl : Decl :=
  { name := "cases_jp_step"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .jp 1 [{ id := 5, ty := .scalar .i64 }] (.ret 5) <|
      .letOp 2 (.scalar .i64) (.band .i64) [0, 1] <|
      .cases 2
        [.litAlt (.word .i64 0) (.letOp 3 (.scalar .i64) (.add .i64) [1, 0] (.jmp 1 [3]))]
        (some (.letOp 4 (.scalar .i64) (.bxor .i64) [1, 0] (.jmp 1 [4]))) }

def casesJpLoopStepMod : Module :=
  { moduleName := "Wave4CasesJpSelect", decls := [casesJpLoopStepDecl] }

/-- `SelectConvert` converts the `Code.cases` join-point step into straight-line `add + bxor + eq + select`
    ending in `.jmp 1 [10]`, refining the original module under `wpAdm`. -/
theorem wave4_selectConvert_cases_jp_loop_refines :
    (SelectConvert.runModule casesJpLoopStepMod).decls.map (·.body) =
      [.jp 1 [{ id := 5, ty := .scalar .i64 }] (.ret 5) <|
       .letOp 2 (.scalar .i64) (.band .i64) [0, 1] <|
       .letOp 6 (.scalar .i64) (.add .i64) [1, 0] <|
       .letOp 7 (.scalar .i64) (.bxor .i64) [1, 0] <|
       .letLit 8 (.scalar .i64) (.word .i64 0) <|
       .letOp 9 (.scalar .i1) (.eq .i64) [2, 8] <|
       .letOp 10 (.scalar .i64) (.select .i64) [9, 6, 7] <|
       .jmp 1 [10]] ∧
    ModRefines (fun _ _ _ _ => False) wpAdm
      casesJpLoopStepMod (SelectConvert.runModule casesJpLoopStepMod) :=
  ⟨rfl, (selectConvert_passSound_witness casesJpLoopStepMod trivial).2⟩

/-- Genuinely cyclic `jp/jmp` loop (`jp 1 -> ... -> jp 2 -> jmp 1 [5, 9]`) whose inner 2-arm
    Boolean `Code.cases` step branches between `acc + i` and `acc ^^^ i` before jumping back
    through `jp 2` to the outer loop header `jp 1`. -/
def cyclicCasesJpLoopDecl : Decl :=
  { name := "cyclic_cases_jp_loop"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .jp 1 [{ id := 2, ty := .scalar .i64 }, { id := 3, ty := .scalar .i64 }]
        (.guard (.wordEq .i64 2 0)
          (.ret 3)
          (.letLit 4 (.scalar .i64) (.word .i64 1) <|
           .letOp 5 (.scalar .i64) (.sub .i64) [2, 4] <|
           .letOp 6 (.scalar .i64) (.band .i64) [3, 4] <|
           .jp 2 [{ id := 9, ty := .scalar .i64 }] (.jmp 1 [5, 9]) <|
           .cases 6
             [.litAlt (.word .i64 1) (.letOp 7 (.scalar .i64) (.add .i64) [3, 5] (.jmp 2 [7])),
              .litAlt (.word .i64 0) (.letOp 8 (.scalar .i64) (.bxor .i64) [3, 5] (.jmp 2 [8]))]
             none))
        (.jmp 1 [0, 1]) }

def cyclicCasesJpLoopMod : Module :=
  { moduleName := "Wave4CyclicCasesJpSelect", decls := [cyclicCasesJpLoopDecl] }

/-- `SelectConvert` preserves the outer cyclic loop exit guard (`guard (.wordEq .i64 2 0)`) and
    back-edge (`jp 2 -> jmp 1 [5, 9]`) while converting the inner `Code.cases 6` diamond into
    straight-line `add + bxor + select` ending in `.jmp 2 [12]`, refining `cyclicCasesJpLoopMod`. -/
theorem wave4_selectConvert_cyclic_jp_loop_refines :
    (SelectConvert.runModule cyclicCasesJpLoopMod).decls.map (·.body) =
      [.jp 1 [{ id := 2, ty := .scalar .i64 }, { id := 3, ty := .scalar .i64 }]
        (.guard (.wordEq .i64 2 0)
          (.ret 3)
          (.letLit 4 (.scalar .i64) (.word .i64 1) <|
           .letOp 5 (.scalar .i64) (.sub .i64) [2, 4] <|
           .letOp 6 (.scalar .i64) (.band .i64) [3, 4] <|
           .jp 2 [{ id := 9, ty := .scalar .i64 }] (.jmp 1 [5, 9]) <|
           .letOp 10 (.scalar .i64) (.add .i64) [3, 5] <|
           .letOp 11 (.scalar .i64) (.bxor .i64) [3, 5] <|
           .letOp 12 (.scalar .i64) (.select .i64) [6, 10, 11] <|
           .jmp 2 [12]))
        (.jmp 1 [0, 1])] ∧
    ModRefines (fun _ _ _ _ => False) wpAdm
      cyclicCasesJpLoopMod (SelectConvert.runModule cyclicCasesJpLoopMod) :=
  ⟨rfl, (selectConvert_passSound_witness cyclicCasesJpLoopMod trivial).2⟩

/-! ## 3. Two-Polarity `VeIRValidator` Poison-Safety Bridge for Speculative `LLVMInstr.select` -/

/-- Speculative total `add`/`sub` + `icmp ult` + `LLVMInstr.select` leaf `LLVMFn`. -/
def veirSpecAddSubSelectFn : LLVMFn :=
  { name := "spec_add_sub_select"
  , retTy := .int .i64
  , params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  , blocks := [{
      label := "entry"
      body :=
        [ .icmp "c" .ult (.int .i64) (.reg "a") (.reg "b")
        , .add "t" .none .i64 (.reg "a") (.reg "b")
        , .sub "f" .none .i64 (.reg "a") (.reg "b")
        , .select "r" (.reg "c") (.int .i64) (.reg "t") (.reg "f") ]
      term := .ret (some (.int .i64, .reg "r")) }] }

private theorem bv64_and_mask (x : BitVec 64) :
    x &&& 0xFFFFFFFFFFFFFFFF#64 = x :=
  AiPccJoinProofs.i64_clamp x

/-- For all 64-bit inputs `(a, b)`, `veirSpecAddSubSelectFn` is completely UB-free and poison-free,
    evaluating in `VeIRValidator` to `.ok (.bits .i64 (if a.ult b then a + b else a - b))`. -/
theorem wave4_veir_select_speculate_add_sub_exact (a b : BitVec 64) :
    evalVeIRLeafFn veirSpecAddSubSelectFn [a, b] =
      .ok (.bits .i64 (if a.ult b then a + b else a - b)) := by
  have hba : (("b" == "a") = true) = False := by decide
  have hca : (("c" == "a") = true) = False := by decide
  have hcb : (("c" == "b") = true) = False := by decide
  have hta : (("t" == "a") = true) = False := by decide
  have htb : (("t" == "b") = true) = False := by decide
  have htc : (("t" == "c") = true) = False := by decide
  have hfc : (("f" == "c") = true) = False := by decide
  have hft : (("f" == "t") = true) = False := by decide
  have h1 : (((1#64 : BitVec 64) &&& 1#64) != 0#64) = true := by decide
  have h0 : (((0#64 : BitVec 64) &&& 1#64) != 0#64) = false := by decide
  have hgt : ¬ (IntWidth.i64.bits > 64) := by decide
  simp only [veirSpecAddSubSelectFn, evalVeIRLeafFn, List.isEmpty, Bool.not_true, Bool.false_or,
    hgt, decide_false, ↓reduceIte, bindVeIRParams,
    clampWidth, maskWidth, bv64_and_mask, bindVeIR, List.filter, bne_self_eq_false,
    evalVeIRInstrs, stepVeIRInstr, bne_iff_ne, ne_eq,
    evalVeIROperand, lookupVeIR?, beq_self_eq_true]
  cases hlt : a.ult b <;> simp_all

private theorem bv64_allOnes_and (x : BitVec 64) :
    0xFFFFFFFFFFFFFFFF#64 &&& x = x := by
  rw [BitVec.and_comm]
  exact bv64_and_mask x

/-- Independent bitwise-mask reference `LLVMFn` (using `sext i1 -> i64` and `and`/`xor`/`or`,
    with zero `LLVMInstr.select`) computing `if a.ult b then a + b else a - b`. -/
def veirMaskRefAddSubFn : LLVMFn :=
  { name := "mask_ref_add_sub"
  , retTy := .int .i64
  , params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  , blocks := [{
      label := "entry"
      body :=
        [ .icmp "c" .ult (.int .i64) (.reg "a") (.reg "b")
        , .sext "m" .i1 (.reg "c") .i64
        , .xor "nm" .i64 (.reg "m") (.constInt .i64 0xFFFFFFFFFFFFFFFF#64)
        , .add "s1" .none .i64 (.reg "a") (.reg "b")
        , .sub "s2" .none .i64 (.reg "a") (.reg "b")
        , .and_ "p1" .i64 (.reg "m") (.reg "s1")
        , .and_ "p2" .i64 (.reg "nm") (.reg "s2")
        , .or_ "r" .i64 (.reg "p1") (.reg "p2") ]
      term := .ret (some (.int .i64, .reg "r")) }] }

theorem wave4_veir_mask_ref_add_sub_exact (a b : BitVec 64) :
    evalVeIRLeafFn veirMaskRefAddSubFn [a, b] =
      .ok (.bits .i64 (if a.ult b then a + b else a - b)) := by
  cases hlt : a.ult b <;>
    simp +decide [veirMaskRefAddSubFn, evalVeIRLeafFn, bindVeIRParams, evalVeIRInstrs,
      stepVeIRInstr, evalVeIROperand, lookupVeIR?, bindVeIR, clampWidth, maskWidth,
      signExtendWidth, bv64_and_mask, bv64_allOnes_and, hlt]

/-- Non-reflexive `VeIRLeafRefines2` refinement from the 8-instruction bitwise-mask reference
    `veirMaskRefAddSubFn` to the 4-instruction speculative `LLVMInstr.select` implementation
    `veirSpecAddSubSelectFn` across all `(a, b : BitVec 64)`. -/
theorem wave4_veir_select_speculate_add_sub_refines :
    VeIRLeafRefines2 veirMaskRefAddSubFn veirSpecAddSubSelectFn := by
  intro a b
  rw [wave4_veir_mask_ref_add_sub_exact, wave4_veir_select_speculate_add_sub_exact]

/-- In `VeIRValidator`, `LLVMInstr.select` with a defined `.i1` condition (`1#64` or `0#64`)
    blocks `.poison` on the unselected arm (essential for speculating masked/shifted ALU arms
    when only the unselected arm overflows/poisons). -/
theorem wave4_veir_select_blocks_unselected_poison (v : BitVec 64) :
    let envT : VeIREnv := [("c", .bits .i1 1#64), ("t", .bits .i64 v), ("f", .poison)]
    let envF : VeIREnv := [("c", .bits .i1 0#64), ("t", .poison), ("f", .bits .i64 v)]
    let ins : LLVMInstr := .select "r" (.reg "c") (.int .i64) (.reg "t") (.reg "f")
    (stepVeIRInstr envT ins).bind (fun e => lookupVeIR? e "r") = some (.bits .i64 v) ∧
    (stepVeIRInstr envF ins).bind (fun e => lookupVeIR? e "r") = some (.bits .i64 v) := by
  simp [stepVeIRInstr, evalVeIROperand, lookupVeIR?, bindVeIR, clampWidth, maskWidth,
    IntWidth.bits, bv64_and_mask]

/-! ## 4. Two-Sided `FALSE_GOAL` Regressions (Clause Independence & Safety Boundaries) -/

/-- **`FALSE_GOAL` #1 (Why `WeakTupleFact` MUST NOT forward `projObj` across `.rcDec`)**:
    Suppose tuple `t` at address `1` stores object pointer `.ptr 0` (`objs = [.ptr 0]`), where
    child `0` has `rc = 1` and tuple `1` has `rc = 1`. After `heapRcDec h (.ptr 1) 1 = some h'`
    (or any drop that frees child `0`), forwarding `projObj 0 [t]` to `.ptr 0` produces a
    dangling pointer (`h'.lookup? 0 = none`, `valWellFormed h' (.ptr 0) = false`). -/
theorem false_goal_projObj_across_rcDec_dangling_refuted :
    ∃ (h h' : Heap) (childAddr tupleAddr : Addr) (oTuple : HeapObj),
      h.lookup? tupleAddr = some oTuple ∧
      oTuple.objs = [.ptr childAddr] ∧
      valWellFormed h (.ptr childAddr) = true ∧
      heapRcDec h (.ptr tupleAddr) 1 = some h' ∧
      valWellFormed h' (.ptr childAddr) = false := by
  refine ⟨{ cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [] }),
                      (1, { rc := 1, tag := 0, objs := [.ptr 0], scalars := [] })],
            nextAddr := 2 },
          { cells := [], nextAddr := 2 },
          0, 1, { rc := 1, tag := 0, objs := [.ptr 0], scalars := [] },
          rfl, rfl, rfl, ?_, rfl⟩
  simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell]

/-- **`FALSE_GOAL` #2 (Why `UnboxScalarTuple` MUST clear `weakTuples` across `Code.reuse`)**:
    Unlike `.rcDec` (which never overwrites live scalar fields), `Heap.reuse` on a unique cell
    (`rc = 1`) rewrites the cell at the SAME address `a < h.nextAddr` with new scalar payload
    `99#64`, falsifying `WeakTupleFact env h' (0, 0, [(1, .i64)])` for old scalar `42#64`. -/
theorem false_goal_weakTuple_across_reuse_refuted :
    ∃ (env : VarEnv) (h h' : Heap) (v : Val),
      WeakTupleFact env h (0, 0, [(1, .i64)]) ∧
      heapReuse h (.ptr 0) 0 [] (layoutScalars [(.i64, 99#64)]) = some (v, h') ∧
      ¬ WeakTupleFact env h' (0, 0, [(1, .i64)]) := by
  refine ⟨[(0, .ptr 0), (1, .word .i64 42#64)],
    { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 42#64)] })], nextAddr := 1 },
    { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 99#64)] })], nextAddr := 1 },
    .ptr 0, ?_, ?_, ?_⟩
  · refine ⟨0, [(.i64, 42#64)], Nat.zero_lt_one, rfl, rfl, fun o ho => ?_⟩
    change some { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 42#64)] } = some o at ho
    cases ho
    exact ⟨rfl, rfl⟩
  · simp [heapReuse, Heap.lookup?, Heap.eraseCell, Heap.writeCell, heapRcDecList, layoutScalars, slotBytes, byteSlots]
  · rintro ⟨a, svs, _, hptr, hscs, hcell⟩
    change some (Val.ptr 0) = some (Val.ptr a) at hptr
    cases hptr
    change some [(ScalarTy.i64, 42#64)] = some svs at hscs
    cases hscs
    have ⟨_, hos⟩ := hcell { rc := 1, tag := 0, objs := [], scalars := layoutScalars [(.i64, 99#64)] } rfl
    exact absurd hos (by decide)

/-- **`FALSE_GOAL` #3 (Why `SelectConvert.tryCasesSelect?` requires `lookupTy? tenv scrut = some s`)**:
    On `cases 0 [litAlt (0 : i64) => ret 1] (some (ret 2))`, if `0` is NOT proven to hold a
    `.word .i64 _` (e.g. `0` holds `.ptr 0`), `matchCases` takes the default arm (`ret 2`),
    whereas an unguarded `letOp 3 (.eq .i64) [0, zero]; select [3, 1, 2]` fails `evalPrimOp` on
    `(.eq .i64) [.ptr 0, .word .i64 0]` (`none`), breaking `RefinesOn` even under `wpAdm`! -/
def untypedCasesRef : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 10) <|
  .letLit 2 (.scalar .i64) (.word .i64 20) <|
  .cases 0 [.litAlt (.word .i64 0) (.ret 1)] (some (.ret 2))

def untypedCasesMutant : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 10) <|
  .letLit 2 (.scalar .i64) (.word .i64 20) <|
  .letLit 3 (.scalar .i64) (.word .i64 0) <|
  .letOp 4 (.scalar .i1) (.eq .i64) [0, 3] <|
  .letOp 5 (.scalar .i64) (.select .i64) [4, 1, 2] <|
  .ret 5

theorem false_goal_cases_untyped_scrut_select_refuted :
    let empProg : ProgEnv := { decls := [], extCall := fun _ _ _ _ => False }
    ¬ RefinesOn empProg empProg
        (fun _ env h => EnvNorm env ∧ HeapNorm h)
        untypedCasesRef untypedCasesMutant := by
  intro empProg hRefines
  let env0 : VarEnv := [(0, .ptr 0)]
  let h0 : Heap := { cells := [], nextAddr := 1 }
  have hAdm : EnvNorm env0 ∧ HeapNorm h0 := by
    refine ⟨fun p hp => ?_, fun c hc => by cases hc⟩
    simp only [env0, List.mem_singleton] at hp
    subst hp
    trivial
  have hEvRef : OmniEval empProg env0 [] h0 untypedCasesRef
      (fun v _ => v = .word .i64 20#64) := by
    refine .letLit (.letLit ?_)
    refine .cases (scrutVal := .ptr 0) (env' := (env0.bind 1 (.word .i64 10#64)).bind 2 (.word .i64 20#64))
      (branch := .ret 2) rfl rfl ?_
    exact .ret rfl rfl rfl
  have hEvMut := hRefines [] env0 h0 _ hAdm (AiPccJoinProofs.obsClosed_word 20#64) hEvRef
  cases hEvMut with
  | letLit hk1 =>
    cases hk1 with
    | letLit hk2 =>
      cases hk2 with
      | letLit hk3 =>
        cases hk3 with
        | letOp hargs heval _ =>
          simp only [env0, VarEnv.bind, VarEnv.lookup?, evalLit, List.mapM_cons, List.mapM_nil,
            List.filter, List.find?] at hargs
          cases hargs
          simp [evalPrimOp] at heval

/-- **`FALSE_GOAL` #4 (Why `SelectConvert.matchTotalBin?` excludes `udiv`/`urem`/`sdiv`/`srem`)**:
    Speculating `LLVMInstr.udiv` before `LLVMInstr.select` causes immediate UB (`VeIROutcome.ub`)
    when divisor `b = 0#64`, refuting `VeIRLeafRefines2` against a safe zero-returning reference. -/
def veirGuardedDivSafeRefFn : LLVMFn :=
  { name := "div_safe_ref"
  , retTy := .int .i64
  , params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  , blocks := [{
      label := "entry"
      body :=
        [ .icmp "inz" .ne (.int .i64) (.reg "b") (.constInt .i64 0#64)
        , .select "safeB" (.reg "inz") (.int .i64) (.reg "b") (.constInt .i64 1#64)
        , .udiv "q" false .i64 (.reg "a") (.reg "safeB")
        , .select "r" (.reg "inz") (.int .i64) (.reg "q") (.constInt .i64 0#64) ]
      term := .ret (some (.int .i64, .reg "r")) }] }

def veirSpecDivUbMutantFn : LLVMFn :=
  { name := "div_spec_ub_mutant"
  , retTy := .int .i64
  , params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  , blocks := [{
      label := "entry"
      body :=
        [ .icmp "inz" .ne (.int .i64) (.reg "b") (.constInt .i64 0#64)
        , .udiv "q" false .i64 (.reg "a") (.reg "b")
        , .select "r" (.reg "inz") (.int .i64) (.reg "q") (.constInt .i64 0#64) ]
      term := .ret (some (.int .i64, .reg "r")) }] }

theorem false_goal_veir_select_speculate_udiv_ub_refuted :
    ¬ VeIRLeafRefines2 veirGuardedDivSafeRefFn veirSpecDivUbMutantFn := by
  intro hRef
  have h0 :
      (match evalVeIRLeafFn veirGuardedDivSafeRefFn [42#64, 0#64] with
       | .ub => True
       | .ok .poison => evalVeIRLeafFn veirSpecDivUbMutantFn [42#64, 0#64] ≠ .ub
       | .ok (.bits w v) => evalVeIRLeafFn veirSpecDivUbMutantFn [42#64, 0#64] = .ok (.bits w v)) :=
    hRef 42#64 0#64
  have hSafe : evalVeIRLeafFn veirGuardedDivSafeRefFn [42#64, 0#64] = .ok (.bits .i64 0#64) := by
    decide
  have hMut : evalVeIRLeafFn veirSpecDivUbMutantFn [42#64, 0#64] = .ub := by
    decide
  rw [hSafe, hMut] at h0
  cases h0

/-- **`FALSE_GOAL` #5 (Two-polarity LLVM `select` condition-poison contrast)**:
    While `LLVMInstr.select` blocks `.poison` on an unselected arm (`wave4_veir_select_blocks_unselected_poison`),
    a `.poison` condition yields `.poison` even when BOTH arms hold identical defined `.bits .i64 v`. -/
theorem false_goal_veir_select_poison_cond_propagates (v : BitVec 64) :
    let env : VeIREnv := [("c", .poison), ("t", .bits .i64 v), ("f", .bits .i64 v)]
    let ins : LLVMInstr := .select "r" (.reg "c") (.int .i64) (.reg "t") (.reg "f")
    (stepVeIRInstr env ins).bind (fun e => lookupVeIR? e "r") = some .poison := by
  simp [stepVeIRInstr, evalVeIROperand, lookupVeIR?, bindVeIR, IntWidth.bits]

end LeanNative.Proofs.Passes.Wave4UnboxSelectRules
