import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Transform.Pipeline
import LeanNative.Backend.LLVMLower
import LeanNative.Proofs.Passes.OmniEvalUnused
import LeanNative.Proofs.Passes.RangeSpecWitness
import LeanNative.Proofs.Passes.NatCountdownSpecProofs

/-!
# Wave 6: Zero-Box `RangeSpec` Loops, Flat/Internal-`jp` `RangePlan` & Parametric LCNF `NatCountdownSpec` Tests
(`LeanNative.Tests.Wave6RangeCountdownTests`)
-/

namespace LeanNative.Tests.Wave6RangeCountdownTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Analysis
open LeanNative.Transform
open LeanNative.Proofs.Passes

private def countCallsTo (sym : String) (c : Code) : Nat :=
  (c.callees.filter (· == sym)).length

mutual
private def findJpBodyAlts? (target : JoinPointId) : List (Alt Code) → Option Code
  | [] => none
  | .ctorAlt _ _ _ b :: rest | .litAlt _ b :: rest =>
    match findJpBody? target b with
    | some r => some r
    | none => findJpBodyAlts? target rest

private def findJpBody? (target : JoinPointId) : Code → Option Code
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .call _ _ _ _ k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => findJpBody? target k
  | .jp id _ body k =>
    if id == target then some body
    else match findJpBody? target body with
      | some r => some r
      | none => findJpBody? target k
  | .guard _ fast _ => findJpBody? target fast
  | .cases _ alts df =>
    match findJpBodyAlts? target alts with
    | some r => some r
    | none => match df with | some d => findJpBody? target d | none => none
  | .jmp .. | .ret _ | .unreachable => none
end

-- 1a. `RangeSpecWitness.count` (`f i n acc := if i < n then f (i + 1) n (acc + 1) else acc`):
--     Previously emitted a `lean_native_rt_box` call on `i + 1` EVERY iteration and carried `[0, 1, 2]`
--     across `.jp L.id`; Wave 6 drops both certified `.obj` parameters (`L.dropped == [0, 1]`) and emits
--     ZERO `lean_native_rt_box` calls inside the fast loop body!
private def plannedCountOpt? : Option (RangeSpec.Plan × Code) := do
  let p ← RangePlan.plan RangeSpecWitness.count
  let c ← (RangeSpec.trDecl p RangeSpecWitness.count).toOption
  some (p, c)

#guard match plannedCountOpt? with
  | some (p, c) =>
    match p.cfg.loop, p.cfg.loop >>= fun L => findJpBody? L.id c with
    | some L, some fastBody =>
      L.dropped == [0, 1] &&
      (RangeSpec.keptParams L).map (·.id) == [2] &&
      countCallsTo "lean_native_rt_box" fastBody == 0
    | _, _ => false
  | none => false

-- 1b. `countIdx` (`g i n : Nat := if i < n then g (i + 1) n else i`):
--     All `.obj` parameters (`[0, 1]`) are certified and dropped (`keptParams L = []`), producing a
--     100% pure-word loop header with 0 `lean_native_rt_nat_*` calls, 0 backedge `lean_native_rt_box`
--     calls, and 1 on-demand exit `lean_native_rt_box` call at `.ret 0`!
private def countIdxDecl : Decl :=
  { name := "countIdx"
    params := [⟨0, "i", .obj, false⟩, ⟨1, "n", .obj, false⟩]
    retTy := .obj
    recursive := true
    body :=
      .call 2 (.scalar .i8) "lean_native_rt_nat_dec_lt" [0, 1] <|
      .cases 2
        [ .litAlt (.word .i8 0) (.ret 0)
        , .litAlt (.word .i8 1) (
            .letLit 3 .obj (.imm 1) <|
            .call 4 .obj "lean_native_rt_nat_add" [0, 3] <|
            .call 5 .obj "countIdx" [4, 1] (.ret 5)) ]
        none }

#guard match RangePlan.plan countIdxDecl with
  | some p =>
    match p.cfg.loop, (RangeSpec.trDecl p countIdxDecl).toOption >>= fun c =>
        p.cfg.loop >>= fun L => findJpBody? L.id c with
    | some L, some fastBody =>
      L.dropped == [0, 1] &&
      (RangeSpec.keptParams L).isEmpty &&
      countCallsTo "lean_native_rt_nat_add" fastBody == 0 &&
      countCallsTo "lean_native_rt_nat_dec_lt" fastBody == 0 &&
      countCallsTo "lean_native_rt_box" fastBody == 1
    | _, _ => false
  | none => false

-- 2. Zero-test flat `loop := none` `RangePlan` demotion (`no-self-tail-call` unlocked!):
--    `flatArith (x y : UInt32) : UInt64 := UInt64.ofNat ((x.toNat + y.toNat) * 3 + 7)`
--    Previously rejected with `no-self-tail-call`; now planned with `loop = none`, `tests = []`,
--    `0` `lean_native_rt_nat_*` calls, and `0` `lean_native_rt_box` calls!
private def flatArithDecl : Decl :=
  { name := "flatArith"
    params := [⟨0, "x", .scalar .i32, false⟩, ⟨1, "y", .scalar .i32, false⟩]
    retTy := .scalar .i64
    recursive := false
    body :=
      .call 2 .obj "lean_native_rt_uint32_to_nat" [0] <|
      .call 3 .obj "lean_native_rt_uint32_to_nat" [1] <|
      .call 4 .obj "lean_native_rt_nat_add" [2, 3] <|
      .letLit 5 .obj (.imm 3) <|
      .call 6 .obj "lean_native_rt_nat_mul" [4, 5] <|
      .letLit 7 .obj (.imm 7) <|
      .call 8 .obj "lean_native_rt_nat_add" [6, 7] <|
      .call 9 (.scalar .i64) "lean_native_rt_uint64_of_nat" [8] (.ret 9) }

#guard match RangePlan.plan flatArithDecl with
  | some p =>
    p.cfg.loop.isNone &&
    p.tests.isEmpty &&
    match RangeSpec.trDecl p flatArithDecl with
    | .ok optBody =>
      countCallsTo "lean_native_rt_nat_add" optBody == 0 &&
      countCallsTo "lean_native_rt_nat_mul" optBody == 0 &&
      countCallsTo "lean_native_rt_uint64_of_nat" optBody == 0 &&
      countCallsTo "lean_native_rt_box" optBody == 0
    | .error _ => false
  | none => false

-- 3. `2^63 - 1` settling bound + O(1) UTF-8 cursor call calibration (`RangePlan.cheapUtf8`):
--    (a) Read-only O(1) cursor/size shims are cheap while O(n)/allocating `utf8_set` and `utf8_extract` stay costly;
--    (b) A recursive UTF-8 byte scanner loop calling both `lean_native_rt_string_utf8_get_fast` and
--        `lean_native_rt_string_utf8_next_fast` per round is no longer falsely rejected as `too-many-calls`!
#guard RangePlan.costly "lean_native_rt_string_utf8_get_fast" == false
#guard RangePlan.costly "lean_native_rt_string_utf8_next_fast" == false
#guard RangePlan.costly "lean_native_rt_string_utf8_byte_size" == false
#guard RangePlan.costly "lean_native_rt_string_utf8_set" == true
#guard RangePlan.costly "lean_native_rt_string_utf8_extract" == true

private def utf8ScanDecl : Decl :=
  { name := "utf8Scan"
    params := [⟨0, "s", .obj, true⟩, ⟨1, "pos", .obj, false⟩, ⟨2, "endPos", .obj, false⟩,
               ⟨3, "acc", .scalar .i64, false⟩]
    retTy := .scalar .i64
    recursive := true
    body :=
      .call 4 (.scalar .i8) "lean_native_rt_nat_dec_lt" [1, 2] <|
      .cases 4
        [ .litAlt (.word .i8 0) (.ret 3)
        , .litAlt (.word .i8 1) (
            .call 5 (.scalar .i32) "lean_native_rt_string_utf8_get_fast" [0, 1] <|
            .call 8 .obj "lean_native_rt_string_utf8_next_fast" [0, 1] <|
            .letOp 6 (.scalar .i64) (.zext .i32 .i64) [5] <|
            .letOp 7 (.scalar .i64) (.add .i64) [3, 6] <|
            .letLit 9 .obj (.imm 1) <|
            .call 10 .obj "lean_native_rt_nat_add" [1, 9] <|
            .rcDec 8 1 <|
            .call 11 (.scalar .i64) "utf8Scan" [0, 10, 2, 7] (.ret 11)) ]
        none }

#guard (RangePlan.plan utf8ScanDecl).isSome

-- 4. Variable-agnostic LCNF `NatCountdownSpec`:
--    (a) All 4 LCNF `ArmOrder` layouts (`oneZero`, `zeroOne`, `zeroDefault`, `oneDefault`) fire;
--    (b) Canonical `[0, 1]` parameter IDs with LCNF `.zeroDefault` layout and arbitrary local `VarId`s (`20..25`)
--        lower through `LLVMLower.lowerDeclChecked` with `.brNoUnroll` latch metadata intact, while non-canonical
--        `[10, 11]` parameter IDs lower cleanly as a standard `.jp 0` fast loop!
private def mkLcnfCountdownDecl (nm : String) (nId accId : VarId) (ord : NatCountdownSpec.ArmOrder)
    (withCast : Bool) : Decl :=
  let sh : NatCountdownSpec.Shape :=
    { nId, accId, z0 := 20, eq := 21, one := 22, pred := 23,
      predW := if withCast then some 24 else none, order := ord }
  let step : Code :=
    if withCast then
      .letOp 25 (.scalar .i64) (.bxor .i64) [accId, 24] <|
        .call 26 (.scalar .i64) nm [23, 25] (.ret 26)
    else
      .letLit 25 (.scalar .i64) (.word .i64 3) <|
        .letOp 26 (.scalar .i64) (.add .i64) [accId, 25] <|
        .call 27 (.scalar .i64) nm [23, 26] (.ret 27)
  { name := nm
    params := NatCountdownSpec.paramsAt nId accId "n" "acc"
    retTy := .scalar .i64
    recursive := true
    body := NatCountdownSpec.sourceAt sh step }

#guard [NatCountdownSpec.ArmOrder.oneZero, .zeroOne, .zeroDefault, .oneDefault].all fun ord =>
  (NatCountdownSpec.candidate (mkLcnfCountdownDecl "cd_cast" 10 11 ord true)).isSome &&
  (NatCountdownSpec.candidate (mkLcnfCountdownDecl "cd_nocast" 10 11 ord false)).isSome

#guard match LeanNative.Backend.LLVMLower.lowerDeclChecked
    (NatCountdownSpec.runDecl (mkLcnfCountdownDecl "cd_llvm" 0 1 .zeroDefault false)) .x86_64 with
  | some llMod =>
    llMod.fns.any fun fn => fn.blocks.any fun b =>
      match b.term with
      | .brNoUnroll _ => true
      | _ => false
  | none => false

#guard (LeanNative.Backend.LLVMLower.lowerDeclChecked
    (NatCountdownSpec.runDecl (mkLcnfCountdownDecl "cd_llvm_noncanon" 10 11 .zeroDefault false)) .x86_64).isSome

-- 5. Transitive `AxiomCone` check on all Wave 6 theorem roots.
def auditedWave6Roots : List Lean.Name :=
  [ ``OmniEvalUnused.omniEval_drop_unused
  , ``OmniEvalUnused.omniEval_drop_bind_unused
  , ``OmniEvalUnused.omniEval_drop_list_unused
  , ``OmniEvalUnused.omniEval_drop_used_false
  , ``RangeSpecRules.finish_ok
  , ``RangeSpecRules.kept_bind_ok
  , ``RangeSpecRules.jumpLoop_ok
  , ``RangeSpecRules.loopOf_ok
  , ``NatCountdownSpec.jumpAt_eq
  , ``NatCountdownSpecProofs.noncanon_countdown_fires
  , ``NatCountdownSpecProofs.aliased_params_rejected ]

run_cmd do
  let env ← Lean.getEnv
  let bad := LeanNative.Proofs.auditCone env auditedWave6Roots
  if !bad.isEmpty then
    throwError "Wave 6 theorems have non-kernel dependencies: {LeanNative.Proofs.renderConeViolations bad}"

end LeanNative.Tests.Wave6RangeCountdownTests
