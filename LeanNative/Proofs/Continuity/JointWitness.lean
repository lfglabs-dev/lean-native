import LeanNative.Proofs.Continuity.UnpackEmit
import LeanNative.Proofs.Continuity.JointEval
import LeanNative.Proofs.Passes.UnpackWitness
import LeanNative.Proofs.Passes.RangeSpecWitness

/-!
# A module that three stages change, with a run under the joint model (`LeanNative.Proofs.Continuity.JointWitness`)

`program` has a loop whose state is an object with one machine word (`go`), a local array (`pair`), a counted loop on `Nat` (`f`), and functions
that make, write, measure and read an array which stays one (`build`, `look`). `stages_change` decides that `unpackLoops`,
`UnboxScalarArray` and `RangeSpec` each change the module that they get. `stage_laws`, `program_ok`,
`program_run` and `optimized_run` are the premises of the final theorem for it: `main 3` is 19. `JointFinal` applies the theorem.

The external functions are those of the model. Nothing here says that the C code of the runtime behaves like the model.
-/

namespace LeanNative.Proofs.Continuity.JointWitness

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Backend
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel
open LeanNative.Proofs.Lowering.ObjRel (VRel TysO)
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.OptStep LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.PipelineRefines LeanNative.Proofs.Passes.UnpackLoopsPass
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.InlOwn LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObsUp LeanNative.Proofs.Passes.DeadRel LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Continuity.RtWitness (obsUp_tree)
open LeanNative.Proofs.Continuity.Joint

/-! ## The module -/

abbrev i64 : LNIRType := .scalar .i64
abbrev i32 : LNIRType := .scalar .i32

/-- A local array of two boxed words; the function returns the second. -/
def pairDecl : Decl :=
  { name := "pair", params := [{ id := 0, ty := i32 }], retTy := i32, body :=
      .letLit 1 .obj (.imm 2) <| .call 2 .obj "lean_native_rt_mk_empty_array_with_capacity" [1] <|
      .letOp 3 .obj (.box .i32) [0] <| .call 4 .obj "lean_native_rt_array_push" [2, 3] <|
      .call 5 .obj "lean_native_rt_array_push" [4, 3] <| .letLit 6 .obj (.imm 1) <|
      .call 7 .obj "lean_native_rt_array_fget_borrowed" [5, 6] <| .letOp 8 i32 (.unbox .i32) [7] <| .rcDec 5 1 <| .ret 8 }

/-- The array `#[9, 7]`, by two times `push` and one write. -/
def buildDecl : Decl :=
  { name := "build", params := [], retTy := .obj, body :=
      .letLit 1 .obj (.imm 2) <| .letLit 2 .obj (.imm 7) <| .letLit 3 .obj (.imm 9) <| .letLit 4 .obj (.imm 0) <|
      .call 5 .obj "lean_native_rt_mk_empty_array_with_capacity" [1] <| .call 6 .obj "lean_native_rt_array_push" [5, 2] <|
      .call 7 .obj "lean_native_rt_array_push" [6, 2] <| .call 8 .obj "lean_native_rt_array_fset" [7, 4, 3] <| .ret 8 }

/-- The first element of an array plus its size. -/
def lookDecl : Decl :=
  { name := "look", params := [{ id := 0, ty := .obj }], retTy := .obj, body :=
      .letLit 1 .obj (.imm 0) <| .call 2 .obj "lean_native_rt_array_fget_borrowed" [0, 1] <|
      .call 3 .obj "lean_native_rt_array_get_size" [0] <| .call 4 .obj "lean_native_rt_nat_add" [2, 3] <| .rcDec 0 1 <| .ret 4 }

/-- Calls every other function and adds the results. -/
def mainDecl : Decl :=
  { name := "main", params := [{ id := 0, ty := .obj }], retTy := .obj, body :=
      .letLit 1 i64 (.word .i64 2) <| .call 2 i64 "run" [1] <| .letLit 3 i32 (.word .i32 5) <|
      .call 4 i32 "pair" [3] <| .letLit 5 .obj (.imm 0) <| .call 6 .obj "f" [5, 0, 5] <|
      .call 7 .obj "build" [] <| .call 8 .obj "look" [7] <| .letOp 9 .obj (.box .i32) [4] <|
      .call 10 .obj "lean_native_rt_uint64_to_nat" [2] <| .call 11 .obj "lean_native_rt_nat_add" [6, 8] <|
      .call 12 .obj "lean_native_rt_nat_add" [9, 11] <| .call 13 .obj "lean_native_rt_nat_add" [10, 12] <| .ret 13 }

/-- The module: `go` and `run` of `UnpackWitness`, `f` of `RangeSpecWitness`, and the functions above. -/
def program : Module :=
  { moduleName := "joint",
    decls := loopModule.decls ++ [pairDecl, buildDecl, lookDecl, RangeSpecWitness.count, mainDecl] }

/-! ## Three stages change it -/

/-- The module that the pass with number `n` of `optimizeModuleCore` gets in a build. -/
def before (n : Nat) : Module := (defaultPasses.take n).foldl (fun cur p => p.runModule cur) (unpackLoops program)

mutual
/-- The names of the functions that the code calls. -/
def names : Code → List String
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => names k
  | .call _ _ f _ k => f :: names k
  | .cases _ alts none => namesAlts alts
  | .cases _ alts (some c) => namesAlts alts ++ names c
  | .jp _ _ b k => names b ++ names k
  | _ => []
def namesAlts : List (Alt Code) → List String
  | [] => []
  | .litAlt _ b :: r | .ctorAlt _ _ _ b :: r => names b ++ namesAlts r
end

/-- The functions that `fn` calls in `m`. -/
def called (m : Module) (fn : String) : Option (List String) := (m.findDecl? fn).map (names ·.body)

/-- The stages are where `before` looks for them. -/
theorem stages_at : defaultPasses[5]?.map (·.runModule) = some UnboxScalarArray.runModule ∧
    defaultPasses[10]?.map (·.runModule) = some (RangeSpec.runModule Analysis.RangePlan.plan) := ⟨rfl, rfl⟩

/-- **What each stage does to the module that it gets**, by evaluation. `unpackLoops` adds a worker for the loop `go`. The array
stage removes every call from `pair`. The range stage adds to `f` the calls of `is_scalar` and `unbox`. -/
theorem stages_act :
    (program.findDecl? "go._unpacked0").isSome = false ∧ ((unpackLoops program).findDecl? "go._unpacked0").isSome = true ∧
    called (before 5) "pair" = some (["mk_empty_array_with_capacity", "array_push", "array_push",
      "array_fget_borrowed"].map ("lean_native_rt_" ++ ·)) ∧
    called (UnboxScalarArray.runModule (before 5)) "pair" = some [] ∧
    (called (before 10) "f").map (·.contains "lean_native_rt_is_scalar") = some false ∧
    (called (RangeSpec.runModule Analysis.RangePlan.plan (before 10)) "f").map
      (fun l => l.contains "lean_native_rt_is_scalar" && l.contains "lean_native_rt_unbox") = some true := by decide +kernel

/-- **`unpackLoops`, `UnboxScalarArray` and `RangeSpec` each change the module that they get.** The other stages are not examined. -/
theorem stages_change : unpackLoops program ≠ program ∧ UnboxScalarArray.runModule (before 5) ≠ before 5 ∧
    RangeSpec.runModule Analysis.RangePlan.plan (before 10) ≠ before 10 := by
  obtain ⟨a, b, c, d, e, f⟩ := stages_act
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, a] at b; cases b
  · rw [h, c] at d; revert d; decide
  · rw [h] at f
    obtain ⟨l, hl, hc⟩ := Option.map_eq_some_iff.1 e
    rw [hl, Option.map_some, hc] at f
    cases f

/-! ## The premises -/

/-- All laws that the stages assume, for every module. -/
theorem stage_laws (m : Module) : RuntimeLawsFrom (fun _ => true) joint 0 m where
  rename := (laws_from 0 (extRenameOn_all joint_rename) (extDeadOn_all joint_dead)).1
  dead := (laws_from 0 (extRenameOn_all joint_rename) (extDeadOn_all joint_dead)).2
  calls := .inl (extCallsIn_all _)
  norm := joint_norm
  setter := joint_setter
  array := joint_array
  range := joint_range
  objects := joint_objExt _

theorem program_unpack : UnpackLawful (fun _ => true) joint program := .inr ⟨joint_unpack, fun _ _ => rfl, extCallsIn_all _⟩

/-- All functions of the optimized module. -/
def emitted : List String := ["go", "run", "pair", "build", "look", "f", "main", "go._unpacked0"]

theorem program_ok : rtEmitOK "joint" (unpackLoops program) [] emitted Joint.table .x86_64 = true := by decide +kernel

/-! ## The run -/

/-- The heap at the call is empty. -/
def start : Heap := { cells := [], nextAddr := 0 }
def env : VarEnv := [(0, .imm 3)]
def mem : ByteMem := enc (nh id 0 start)

/-- The result is the number 19 = 0 + 5 + 3 + (9 + 2). -/
def is19 : Test := fun v _ => match v with
  | .imm n => n == 19
  | _ => false

theorem is19_eq {v : Val} {h : Heap} (H : is19 v h = true) : v = .imm 19 := by
  cases v with
  | imm n => exact congrArg Val.imm (eq_of_beq H)
  | _ => cases H

/-- **The run of `main 3` before optimization**, under the model: it exists and gives 19. -/
theorem program_run : runs program 400 env [] start mainDecl.body is19 = true := by decide +kernel

/-- The run after optimization. -/
theorem optimized_run : ((optimizeAll program).findDecl? "main").any (fun d =>
    runs (optimizeAll program) 400 env [] start d.body is19) = true := by decide +kernel

theorem start_mem : Holds 0 at8 start mem := ⟨id, 0, rfl, rfl,
  ⟨by unfold KeysNodup; exact List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => h⟩, by decide, Nat.le_refl 0, ⟨Nat.le_refl 0, fun _ _ => rfl⟩⟩

end LeanNative.Proofs.Continuity.JointWitness
