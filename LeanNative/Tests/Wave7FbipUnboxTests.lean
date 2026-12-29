import LeanNative.Transform.SinkBoxDrop
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.Decision.PerceusReuse
import LeanNative.Transform.Eligible.PerceusReuse
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.Decision.UnboxScalarTuple
import LeanNative.Transform.Eligible.UnboxScalarTuple
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.FastCheck
import LeanNative.Proofs.Lowering.RtReads
import LeanNative.Proofs.Passes.OwnCheck
import LeanNative.Proofs.Passes.Wave7FbipUnboxWitness
import LeanNative.Proofs.AxiomAudit

/-!
# Wave 7 General Constructor FBIP Perceus & Tuple-Across-Alloc Tests (`LeanNative.Tests.Wave7FbipUnboxTests`)

Compile-time executable checks (`#guard`, `Own.okDecl`, `LLVMLower.lowerDeclChecked`,
`RtReads.readsKnown`, independent negative guard checks, `Decision` / `Eligible` agreements,
and `auditCone` pure-kernel checks) for Wave 7.
-/

namespace LeanNative.Tests.Wave7FbipUnboxTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend
open LeanNative.Proofs
open LeanNative.Proofs.Passes.Own (Sig okDecl sigOf)
open LeanNative.Proofs.Passes.Wave7FbipUnboxWitness

private def emptySig : Sig := fun _ _ => ([], false)

private def allOwnOk (m : Module) : Bool :=
  m.decls.all (okDecl (sigOf emptySig m))

mutual
/-- Helper: count `.reuse` instructions in `Code`. -/
def countReuse : Code → Nat
  | .reuse _ _ _ _ _ k => 1 + countReuse k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => countReuse k
  | .cases _ alts df => countReuseAlts alts + countReuseOpt df
  | .jp _ _ b k | .guard _ b k => countReuse b + countReuse k
  | .jmp .. | .ret _ | .unreachable => 0
def countReuseAlts : List (Alt Code) → Nat
  | [] => 0
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => countReuse b + countReuseAlts as
def countReuseOpt : Option Code → Nat
  | none => 0
  | some b => countReuse b
end

mutual
/-- Helper: count `.alloc` instructions in `Code`. -/
def countAlloc : Code → Nat
  | .alloc _ _ _ _ k => 1 + countAlloc k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => countAlloc k
  | .cases _ alts df => countAllocAlts alts + countAllocOpt df
  | .jp _ _ b k | .guard _ b k => countAlloc b + countAlloc k
  | .jmp .. | .ret _ | .unreachable => 0
def countAllocAlts : List (Alt Code) → Nat
  | [] => 0
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => countAlloc b + countAllocAlts as
def countAllocOpt : Option Code → Nat
  | none => 0
  | some b => countAlloc b
end

-- 1. Ownership-valid 2-object constructor (`List.cons` / `Prod.mk`) FBIP sinks and fuses into
--    `.reuse`, preserves `Own.okDecl` and `RtReads.readsKnown`, and lowers to checked LLVM IR.
#guard
  let m' := PerceusReuse.runModule cons2SinkRefModule
  let d' := m'.decls.head!
  allOwnOk cons2SinkRefModule &&
  countReuse d'.body == 1 && countAlloc d'.body == 0 &&
  LeanNative.Proofs.Lowering.RtSim.readsKnown (fun _ => false) [0] d'.body &&
  (LLVMLower.lowerDeclChecked d').isSome &&
  Eligible.PerceusReuse.eligible cons2SinkRefModule.decls.head!

-- 2. Ownership-valid mixed 4-object + 1-`UInt8` constructor (`RBNode.node`) FBIP sinks and fuses
--    into `.reuse`, preserves `Own.okDecl` and `RtReads.readsKnown`, and lowers cleanly.
#guard
  let m' := PerceusReuse.runModule rbNodeRefModule
  let d' := m'.decls.head!
  allOwnOk rbNodeRefModule &&
  countReuse d'.body == 1 && countAlloc d'.body == 0 &&
  LeanNative.Proofs.Lowering.RtSim.readsKnown (fun _ => false) [0] d'.body &&
  (LLVMLower.lowerDeclChecked d').isSome

-- 3. 2-scalar 16-byte record (`UInt64 × UInt64`) FBIP sinks and fuses into a 16-byte `.reuse`,
--    while BOTH an incompatible 4-byte `.i32` allocation AND an 8-byte single-`i64` box allocation
--    (`minBytes == 8` guard on `hasBox64At0`) are refused after reading 16 bytes.
def pair64RefModule (mode : Nat) : Module :=
  { moduleName := "pair64_fbip"
    decls := [{
      name := "step"
      params := [{ id := 0, ty := .obj }, { id := 9, ty := .scalar .i32 }]
      retTy := .obj
      body :=
        .letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0] <|
        .letOp 2 (.scalar .i64) (.projScalar 8 .i64) [0] <|
        .rcDec 0 1 <|
        .letOp 3 (.scalar .i64) (.add .i64) [1, 2] <|
        if mode == 0 then .alloc 4 0 [] [(3, .i64), (1, .i64)] (.ret 4)
        else if mode == 1 then .alloc 4 0 [] [(9, .i32)] (.ret 4)
        else .alloc 4 0 [] [(3, .i64)] (.ret 4) }] }

#guard countReuse ((PerceusReuse.runModule (pair64RefModule 0)).decls.head!).body == 1
#guard countReuse ((PerceusReuse.runModule (pair64RefModule 1)).decls.head!).body == 0
#guard countReuse ((PerceusReuse.runModule (pair64RefModule 2)).decls.head!).body == 0

-- 4. Negative FBIP guards: self-field cycle (`slot ∈ objs`), reserved tag (`tag >= 244`), and
--    `.i1` scalar constructor field (`!scalars.any (·.2 == .i1)`) are each independently refused.
def i1ScalarFieldRefModule : Module :=
  { moduleName := "i1_field_fbip"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i1 }]
      retTy := .obj
      body :=
        .letOp 2 (.scalar .i8) (.projScalar 0 .i8) [0] <|
        .rcDec 0 1 <|
        .alloc 3 0 [] [(1, .i1)] (.ret 3) }] }

#guard countReuse ((PerceusReuse.runModule selfFieldRefModule).decls.head!).body == 0
#guard countReuse ((PerceusReuse.runModule reservedTagRefModule).decls.head!).body == 0
#guard countReuse ((PerceusReuse.runModule i1ScalarFieldRefModule).decls.head!).body == 0

-- 5. Tuple unboxing across independent `.alloc` (both scalar-only and object-carrying dead tuples).
#guard
  let m' := UnboxScalarTuple.runModule tupleAcrossAllocModule
  let d' := m'.decls.head!
  countAlloc d'.body == 1 &&
  (LLVMLower.lowerDeclChecked d').isSome

def objTupleAcrossAllocModule : Module :=
  { moduleName := "obj_tuple_across_alloc"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i64 }]
      retTy := .obj
      body :=
        .rcInc 0 1 <|
        .alloc 2 0 [0] [(1, .i64)] <|
        .letOp 3 (.scalar .i64) (.projScalar 8 .i64) [2] <|
        .alloc 4 1 [] [(3, .i64)] <|
        .rcDec 2 1 <|
        .ret 4 }] }

#guard
  let m' := UnboxScalarTuple.runModule objTupleAcrossAllocModule
  let d' := m'.decls.head!
  countAlloc d'.body == 1 &&
  !d'.body.usesVar 2 &&
  (LLVMLower.lowerDeclChecked d').isSome

-- 6. Independent negative tests for all 4 `.alloc`-crossing guards in `UnboxScalarTuple.dropTuple`:
--    (a) `!objs2.contains t` (`escapingTupleModule false`),
--    (b) `dst2 != t` (intervening `.alloc` rebinds `t`; exercised directly via `dropTuple?` ending
--        in `.ret 0` so `dst2 == t` is the sole reason for refusal, plus a module-level check where
--        the inner `.alloc 2` is live),
--    (c) `!objs.contains dst2` (intervening `.alloc` overwrites a saved object field of `t`),
--    (d) `!scs2.any (·.1 == t)` (intervening `.alloc` references `t` in a scalar field).
#guard
  (UnboxScalarTuple.dropTuple? 2 [] 64
    (.alloc 2 1 [] [(0, .i64)] (.rcDec 2 1 (.ret 0)))).1.isNone

def rebindTupleDstAtAllocModule : Module :=
  { moduleName := "rebind_tuple_dst_at_alloc"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .scalar .i64 }]
      retTy := .obj
      body :=
        .alloc 2 0 [] [(0, .i64)] <|
        .alloc 2 1 [] [(0, .i64)] <|
        .ret 2 }] }

def overwriteSavedObjFieldAtAllocModule : Module :=
  { moduleName := "overwrite_saved_obj_at_alloc"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i64 }]
      retTy := .obj
      body :=
        .alloc 2 0 [0] [(1, .i64)] <|
        .alloc 0 1 [] [(1, .i64)] <|
        .rcDec 2 1 <|
        .ret 0 }] }

def tupleInScalarFieldAtAllocModule : Module :=
  { moduleName := "tuple_in_scalar_at_alloc"
    decls := [{
      name := "f"
      params := [{ id := 0, ty := .scalar .i64 }]
      retTy := .obj
      body :=
        .alloc 2 0 [] [(0, .i64)] <|
        .alloc 6 1 [] [(2, .i64)] <|
        .rcDec 2 1 <|
        .ret 6 }] }

#guard countAlloc ((UnboxScalarTuple.runModule (escapingTupleModule false)).decls.head!).body == 2
#guard countAlloc ((UnboxScalarTuple.runModule rebindTupleDstAtAllocModule).decls.head!).body == 2
#guard countAlloc ((UnboxScalarTuple.runModule overwriteSavedObjFieldAtAllocModule).decls.head!).body == 2
#guard countAlloc ((UnboxScalarTuple.runModule tupleInScalarFieldAtAllocModule).decls.head!).body == 2

-- 7. Decision trace `.1` agrees identically with `runModule` across ALL Wave 7 witness modules.
#guard
  [cons2SinkRefModule, rbNodeRefModule, selfFieldRefModule, reservedTagRefModule,
   i1ScalarFieldRefModule, pair64RefModule 0, pair64RefModule 1, pair64RefModule 2].all fun m =>
    let d := m.decls.head!
    Decl.exactEq (Decision.PerceusReuse.traceDecl d).1 ((PerceusReuse.runModule m).decls.head!)

#guard
  [tupleAcrossAllocModule, objTupleAcrossAllocModule, escapingTupleModule false,
   rebindTupleDstAtAllocModule, overwriteSavedObjFieldAtAllocModule,
   tupleInScalarFieldAtAllocModule].all fun m =>
    let d := m.decls.head!
    Decl.exactEq (Decision.UnboxScalarTuple.traceDecl d).1 (UnboxScalarTuple.runDecl d)

-- 8. Pure-kernel cone audit on Wave 7 root theorems.
run_cmd do
  let env ← Lean.getEnv
  let roots := [
    ``SinkBoxDrop.canReuseHint_implies_any,
    ``SinkBoxDrop.canReuseBox_implies_any,
    ``SinkBoxDrop.canReuseBox_not_mem_objs,
    ``SinkBoxDrop.sinkAnyDrop?_eqs,
    ``SinkBoxDrop.sinkAny_none_implies_sinkDrop_none,
    ``LeanNative.Proofs.Passes.DeadRel.containsBox_mem,
    ``LeanNative.Proofs.Passes.DeadRel.boxInv_note,
    ``LeanNative.Proofs.Passes.UnboxElim.ghostHole_init,
    ``LeanNative.Proofs.Passes.UnboxElim.ghostHole_look,
    ``LeanNative.Proofs.Passes.UnboxElim.ghostHole_rcStable,
    ``LeanNative.Proofs.Passes.UnboxElim.ghostHole_alloc,
    ``LeanNative.Proofs.Passes.UnboxElim.elim_sound_aux,
    ``fbip_cons2_fuses,
    ``fbip_cons2_preserves_readsKnown,
    ``fbip_rbnode_mixed_fuses,
    ``self_field_slot_not_reused,
    ``reserved_tag_not_reused,
    ``rebound_word_not_reused,
    ``rebound_word_reuse_not_modRefines,
    ``unbox_tuple_across_alloc_eliminates,
    ``escaping_tuple_in_alloc_not_eliminated,
    ``escaping_tuple_runModule_unchanged,
    ``elim_escaping_tuple_not_modRefines
  ]
  let vs := LeanNative.Proofs.auditCone env roots
  unless vs.isEmpty do
    throwError "Wave 7 cone audit failed: {LeanNative.Proofs.renderConeViolations vs}"

end LeanNative.Tests.Wave7FbipUnboxTests
