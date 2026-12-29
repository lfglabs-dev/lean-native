import LeanNative.Transform.Pipeline
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.VeIRValidator
import LeanNative.Proofs.Passes.Wave4UnboxSelectRules
import LeanNative.Proofs.Lowering.LowerDiv
import LeanNative.Proofs.AxiomCone

/-!
# Wave 4 End-to-End Tests (`LeanNative.Tests.Wave4UnboxSelectTests`)

Executable `#guard` tests exercising:
1. `UnboxScalarTuple` `weakTuples` scalar forwarding + full 64-bit boxed-scalar/tuple `.alloc` and
   `.rcDec` elision across intervening `.rcDec` drops, `.rcInc`s, and nested `.alloc`s;
2. Negative safety `#guard`s confirming `projObj` is NOT forwarded across `.rcDec` and `weakTuples`
   are cleared across `.reuse`, `.call`, and `.jp`;
3. `SelectConvert` conversion of scalar `Code.guard` diamonds and exhaustive `Code.cases` literal
   switches (both `.ret` and loop-header `.jmp id [v]`) into branchless `PrimOp.select`, plus full
   `optimizeModule` pipeline integration and `LLVMLower.lowerDeclChecked` emission of
   `LLVMInstr.select`;
4. Negative cost/safety `#guard`s confirming `SelectConvert` rejects division (`udiv`), untyped
   `Code.cases` scrutinees with default arms, and multi-op speculative chains;
5. In-kernel `AxiomCone.auditCone` verification of Wave 4 root theorems.
-/

namespace LeanNative.Tests.Wave4UnboxSelectTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.VeIRValidator
open LeanNative.Proofs.Passes.Wave4UnboxSelectRules

mutual
private def countAllocsAlts : List (Alt Code) → Nat
  | [] => 0
  | .ctorAlt _ _ _ b :: rs => countAllocs b + countAllocsAlts rs
  | .litAlt _ b :: rs => countAllocs b + countAllocsAlts rs

private def countAllocs : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => countAllocs k
  | .alloc _ _ _ _ k => 1 + countAllocs k
  | .cases _ alts none => countAllocsAlts alts
  | .cases _ alts (some c) => countAllocsAlts alts + countAllocs c
  | .jp _ _ b k => countAllocs b + countAllocs k
  | .guard _ f r => countAllocs f + countAllocs r
  | .jmp _ _ | .ret _ | .unreachable => 0
end

mutual
private def hasSelectOpAlts : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: rs => hasSelectOp b || hasSelectOpAlts rs
  | .litAlt _ b :: rs => hasSelectOp b || hasSelectOpAlts rs

private def hasSelectOp : Code → Bool
  | .letOp _ _ (.select _) _ _ => true
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k
  | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => hasSelectOp k
  | .cases _ alts none => hasSelectOpAlts alts
  | .cases _ alts (some c) => hasSelectOpAlts alts || hasSelectOp c
  | .jp _ _ b k => hasSelectOp b || hasSelectOp k
  | .guard _ f r => hasSelectOp f || hasSelectOp r
  | .jmp _ _ | .ret _ | .unreachable => false
end

mutual
private def hasGuardOrCasesAlts : List (Alt Code) → Bool
  | [] => false
  | .ctorAlt _ _ _ b :: rs => hasGuardOrCases b || hasGuardOrCasesAlts rs
  | .litAlt _ b :: rs => hasGuardOrCases b || hasGuardOrCasesAlts rs

private def hasGuardOrCases : Code → Bool
  | .guard _ _ _ | .cases _ _ _ => true
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k
  | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => hasGuardOrCases k
  | .jp _ _ b k => hasGuardOrCases b || hasGuardOrCases k
  | .jmp _ _ | .ret _ | .unreachable => false
end

-- 1. 64-bit boxed scalar / tuple across `.rcDec` eliminates BOTH `.alloc` and `.rcDec`:
#guard
  let out := UnboxScalarTuple.runDecl boxed64AcrossDropDecl
  countAllocs out.body == 0 &&
  out.body.exactEq (.rcDec 1 1 (.letOp 3 (.scalar .i64) .copy [0] (.ret 3)))

-- 2. Two-field mixed-width scalar tuple `(i64, i32)` across intervening `.rcDec` drops eliminates all `.alloc`s:
private def multiFieldAcrossDropsDecl : Decl :=
  { name := "multi_field_across_drops"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i32 }, { id := 2, ty := .obj }]
  , retTy := .scalar .i64
  , body :=
      .alloc 3 0 [] [(0, .i64), (1, .i32)] <|
      .rcDec 2 1 <|
      .letOp 4 (.scalar .i64) (.projScalar 0 .i64) [3] <|
      .letOp 5 (.scalar .i32) (.projScalar 8 .i32) [3] <|
      .rcDec 3 1 <|
      .letOp 6 (.scalar .i64) (.zext .i32 .i64) [5] <|
      .letOp 7 (.scalar .i64) (.add .i64) [4, 6] <|
      .ret 7 }

#guard
  let out := UnboxScalarTuple.runDecl multiFieldAcrossDropsDecl
  countAllocs out.body == 0 &&
  out.body.exactEq
    (.rcDec 2 1 <|
     .letOp 4 (.scalar .i64) .copy [0] <|
     .letOp 5 (.scalar .i32) .copy [1] <|
     .letOp 6 (.scalar .i64) (.zext .i32 .i64) [5] <|
     .letOp 7 (.scalar .i64) (.add .i64) [4, 6] <|
     .ret 7)

-- 2b. Mixed `(obj, i64)` tuple across `.rcDec` where the object-field variable `0` is rebound:
--     `heldTuples` erases the tuple when `0` is shadowed, whereas `weakTuples` records only
--     `objs.length = 1` and still forwards `projScalar 8 .i64` to `.copy [1]`!
private def reboundObjFieldAcrossDropDecl : Decl :=
  { name := "rebound_obj_field_across_drop"
  , params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i64 }, { id := 2, ty := .obj }]
  , retTy := .scalar .i64
  , body :=
      .alloc 3 0 [0] [(1, .i64)] <|
      .rcDec 2 1 <|
      .letOp 0 .obj .copy [2] <|
      .letOp 4 (.scalar .i64) (.projScalar 8 .i64) [3] <|
      .call 5 .unit "keep_alive" [3, 0] <|
      .ret 4 }

#guard
  let out := UnboxScalarTuple.runDecl reboundObjFieldAcrossDropDecl
  out.body.exactEq
    (.alloc 3 0 [0] [(1, .i64)] <|
     .rcDec 2 1 <|
     .letOp 0 .obj .copy [2] <|
     .letOp 4 (.scalar .i64) .copy [1] <|
     .call 5 .unit "keep_alive" [3, 0] <|
     .ret 4)

-- 3. Negative safety gate: unwitnessed `projObj` is NOT forwarded across `.rcDec`!
private def projObjAcrossDropDecl : Decl :=
  { name := "proj_obj_across_drop"
  , params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }]
  , retTy := .obj
  , body :=
      .alloc 2 0 [0] [] <|
      .rcDec 0 1 <|
      .letOp 3 .obj (.projObj 0) [2] <|
      .rcDec 2 1 <|
      .ret 1 }

#guard
  let out := UnboxScalarTuple.runDecl projObjAcrossDropDecl
  countAllocs out.body == 1 &&
  out.body.exactEq projObjAcrossDropDecl.body

-- 4. `SelectConvert` guard diamond + full `optimizeModule` + `LLVMLower` emission of `LLVMInstr.select`:
#guard
  let (mOpt, _) := optimizeModule guardAluDiamondMod
  match mOpt.findDecl? "guard_alu_diamond" with
  | some d =>
    hasSelectOp d.body &&
    !hasGuardOrCases d.body &&
    match lowerDeclChecked d .x86_64 with
    | some llMod =>
      match llMod.fns with
      | [fn] =>
        fn.blocks.length == 1 &&
        fn.blocks.any (fun b => b.body.any (fun | .select .. => true | _ => false)) &&
        evalVeIRLeafFn fn [3#64, 10#64] == .ok (.bits .i64 13#64) &&
        evalVeIRLeafFn fn [10#64, 3#64] == .ok (.bits .i64 7#64)
      | _ => false
    | none => false
  | none => false

-- 5. `SelectConvert` cyclic loop-body `Code.cases` -> branchless `.select` jumping to loop header `jp`:
private def loopSelectDecl : Decl :=
  { name := "loop_branchless_step"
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

#guard
  let (mOpt, _) := optimizeModule { moduleName := "LoopSel", decls := [loopSelectDecl] }
  match mOpt.findDecl? "loop_branchless_step" with
  | some d => hasSelectOp d.body && (lowerDeclChecked d .x86_64).isSome
  | none => false

-- 6. Controlled two-sided cost & UB gate: with BOTH operands `0` and `1` pre-typed in `TyEnv`
--    by dominating `.band .i64 [0, 1]`, `.udiv .i64` is rejected while `.add .i64` is converted!
private def unsafeDivGuardDecl : Decl :=
  { name := "unsafe_div_guard"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .letOp 4 (.scalar .i64) (.band .i64) [0, 1] <|
      .guard (.nonZero .i64 1)
        (.letOp 2 (.scalar .i64) (.udiv .i64) [0, 1] (.ret 2))
        (.letLit 3 (.scalar .i64) (.word .i64 0) (.ret 3)) }

private def safeAddSamePrefixDecl : Decl :=
  { name := "safe_add_same_prefix"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .letOp 4 (.scalar .i64) (.band .i64) [0, 1] <|
      .guard (.nonZero .i64 1)
        (.letOp 2 (.scalar .i64) (.add .i64) [0, 1] (.ret 2))
        (.letLit 3 (.scalar .i64) (.word .i64 0) (.ret 3)) }

#guard
  let outDiv := SelectConvert.runDecl unsafeDivGuardDecl
  let outAdd := SelectConvert.runDecl safeAddSamePrefixDecl
  !hasSelectOp outDiv.body && hasGuardOrCases outDiv.body &&
  hasSelectOp outAdd.body && !hasGuardOrCases outAdd.body

-- 7. Negative typing gate: untyped `Code.cases` scrutinee with default arm is NOT converted!
private def untypedCasesDecl : Decl :=
  { name := "untyped_cases"
  , params := [{ id := 0, ty := .obj }]
  , retTy := .scalar .i64
  , body := untypedCasesRef }

#guard
  let out := SelectConvert.runDecl untypedCasesDecl
  !hasSelectOp out.body && hasGuardOrCases out.body

-- 8. Negative `weakTuples` clearing gates across `.reuse`, `.call`, and `.jp`:
--    - `.reuse` may overwrite the heap cell in place (`heapReuse`), so `weakTuples` MUST be cleared;
--    - `.call` may mutate/free heap cells arbitrarily, so `weakTuples` MUST be cleared;
--    - `.jp` merges control-flow paths, so `weakTuples` MUST be cleared at join-point headers.
private def reuseClearsWeakTupleDecl : Decl :=
  { name := "reuse_clears_weak_tuple"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .obj }]
  , retTy := .scalar .i64
  , body :=
      .alloc 2 0 [] [(0, .i64)] <|
      .rcDec 1 1 <|
      .reuse 3 1 0 [] [(0, .i64)] <|
      .letOp 4 (.scalar .i64) (.projScalar 0 .i64) [2] <|
      .rcDec 2 1 <|
      .rcDec 3 1 <|
      .ret 4 }

private def callClearsWeakTupleDecl : Decl :=
  { name := "call_clears_weak_tuple"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .obj }]
  , retTy := .scalar .i64
  , body :=
      .alloc 2 0 [] [(0, .i64)] <|
      .rcDec 1 1 <|
      .call 3 (.scalar .i64) "ext_fn" [1] <|
      .letOp 4 (.scalar .i64) (.projScalar 0 .i64) [2] <|
      .rcDec 2 1 <|
      .ret 4 }

private def jpClearsWeakTupleDecl : Decl :=
  { name := "jp_clears_weak_tuple"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .obj }]
  , retTy := .scalar .i64
  , body :=
      .alloc 2 0 [] [(0, .i64)] <|
      .rcDec 1 1 <|
      .jp 1 [{ id := 5, ty := .scalar .i64 }]
        (.letOp 4 (.scalar .i64) (.projScalar 0 .i64) [2] <|
         .rcDec 2 1 <|
         .letOp 6 (.scalar .i64) (.add .i64) [4, 5] <|
         .ret 6)
        (.jmp 1 [0]) }

#guard
  let outReuse := UnboxScalarTuple.runDecl reuseClearsWeakTupleDecl
  let outCall := UnboxScalarTuple.runDecl callClearsWeakTupleDecl
  let outJp := UnboxScalarTuple.runDecl jpClearsWeakTupleDecl
  -- Mutation-sensitive exact-IR equality: if `weakTuples := []` were omitted on `.reuse`, `.call`,
  -- or `.jp`, `projScalar 0 .i64 [2]` would fold to `.copy [0]`, violating `exactEq`.
  outReuse.body.exactEq reuseClearsWeakTupleDecl.body &&
  outCall.body.exactEq callClearsWeakTupleDecl.body &&
  outJp.body.exactEq jpClearsWeakTupleDecl.body

-- 9. Multi-op pure-DAG cost gate (`maxArmSteps = 4`): `SelectConvert` accepts `≤ 4`-step pure
--    division-free DAG arms (`multiOpBranchGuardDecl` with 2 steps) and rejects `> 4`-step arms
--    (`overBudgetBranchGuardDecl` with 5 steps):
private def multiOpBranchGuardDecl : Decl :=
  { name := "multi_op_branch_guard"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .letOp 4 (.scalar .i64) (.band .i64) [0, 1] <|
      .guard (.wordUlt .i64 0 1)
        (.letOp 2 (.scalar .i64) (.add .i64) [0, 1] <|
         .letOp 3 (.scalar .i64) (.bxor .i64) [2, 1] <|
         .ret 3)
        (.ret 1) }

private def overBudgetBranchGuardDecl : Decl :=
  { name := "over_budget_branch_guard"
  , params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  , retTy := .scalar .i64
  , body :=
      .letOp 10 (.scalar .i64) (.band .i64) [0, 1] <|
      .guard (.wordUlt .i64 0 1)
        (.letOp 2 (.scalar .i64) (.add .i64) [0, 1] <|
         .letOp 3 (.scalar .i64) (.bxor .i64) [2, 1] <|
         .letOp 4 (.scalar .i64) (.sub .i64) [3, 0] <|
         .letOp 5 (.scalar .i64) (.bor .i64) [4, 1] <|
         .letOp 6 (.scalar .i64) (.band .i64) [5, 0] <|
         .ret 6)
        (.ret 1) }

#guard
  let outMulti := SelectConvert.runDecl multiOpBranchGuardDecl
  let outOver := SelectConvert.runDecl overBudgetBranchGuardDecl
  hasSelectOp outMulti.body && !hasGuardOrCases outMulti.body &&
  !hasSelectOp outOver.body && hasGuardOrCases outOver.body

-- 10. In-kernel `AxiomCone.auditCone` check across Wave 4 root theorems:
run_cmd do
  let env ← Lean.getEnv
  let roots :=
    [ ``LeanNative.Proofs.Lowering.LowerSim.primSelect_step
    , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_rcDec
    , ``LeanNative.Proofs.Passes.SelectConvertProofs.selectConvert_passSound
    , ``wave4_unbox_elides_boxed64_across_rcDec
    , ``wave4_selectConvert_cyclic_jp_loop_refines
    , ``wave4_veir_select_speculate_add_sub_refines ]
  let vs := LeanNative.Proofs.auditCone env roots
  unless vs.isEmpty do
    Lean.throwError "Wave 4 AxiomCone check failed: {LeanNative.Proofs.renderConeViolations vs}"

end LeanNative.Tests.Wave4UnboxSelectTests
