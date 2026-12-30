import LeanNative.Proofs.Continuity.EmitContinuity
import LeanNative.Proofs.Passes.PipelineHeld

/-!
# From source to emitted code in a module that prints (`LeanNative.Proofs.Continuity.PrintContinuity`)

`mixedModule` has three functions. `l_print` calls `get_stdout`; `l_twice` computes on words and calls `l_add`. The new
emission theorem, `pipeline_emit_llvm_sim_fn_from`, is applied to `l_twice` (`mixed_emitted`). The older theorem
`pipeline_emit_llvm_sim_fn` cannot be applied to this module (`mixed_old_premises`), although all its decided
conditions hold: only the laws about addresses are in the way.

Nothing here is about the emitted code of `l_print`: the lowering theorems admit no call of a runtime function.
-/

namespace LeanNative.Proofs.Continuity.PrintContinuity

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.ExtAttrs
open LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Proofs.Passes
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.OptStep
open LeanNative.Proofs.Passes.PipelineRefines (model' model'_norm model'_setter model'_array model'_range model'_objExt)
open LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.PipelineHeld

def twiceDecl : Decl :=
  { name := "l_twice", params := [{ id := 0, ty := .scalar .i64 }], retTy := .scalar .i64,
    body := .call 1 (.scalar .i64) "l_add" [0, 0] (.ret 1) }

/-- `l_print` is `printCode`; `l_add a b := a + b`; `l_twice x := l_add x x`. -/
def mixedModule : Module :=
  { moduleName := "mixed", decls := [
      { name := "l_print", params := [{ id := 0, ty := .obj }], retTy := .obj, body := printCode },
      { name := "l_add", params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }],
        retTy := .scalar .i64, body := .letOp 2 (.scalar .i64) (.add .i64) [0, 1] (.ret 2) },
      twiceDecl] }

/-- All decided conditions of the older emission theorem hold for `l_twice`, the ownership check too. -/
theorem mixed_oldOK : pipeEmitFnOK (fun _ _ => ([], false)) "mixed" mixedModule [] ["l_add", "l_twice"] "l_twice"
    .x86_64 = true :=
  pipeEmitFnOK_of_fast "mixed" (by decide +kernel)

theorem mixed_forward : CopyForward.runModule (InlineGuard.runModule mixedModule) =
    { mixedModule with decls := mixedModule.decls.map fun d => if d.name = "l_twice" then
        { d with body := .letOp 5 (.scalar .i64) (.add .i64) [0, 0] (.ret 5) } else d } := by
  rfl

/-- The module calls `get_stdout` at entry and after the first two stages. -/
theorem mixed_calls {A : String → Bool} (h : callsLawful A mixedModule) : A "lean_native_rt_get_stdout" = true := by
  rw [callsLawful, mixed_forward] at h
  simpa [extCallsIn, mixedModule, twiceDecl, printCode, Own.callsIn, declOr] using h

/-- **The older theorems say nothing about this module**: no `A` meets their two premises `hX` and `hCalls`. -/
theorem mixed_old_premises (A : String → Bool) :
    ¬ ((∀ n₀, ExtRenameOn A printExt n₀) ∧ extCallsIn A mixedModule = true) := fun ⟨hX, hC⟩ =>
  (withHeld_not_laws (held := streams) (ext := model') (a := 0) rfl (mixed_calls (.inl hC))).1 (hX 0)

/-- All laws of the new theorems hold together, with `N = 2`: the two stream objects are at the addresses 0 and 1. -/
theorem mixed_laws : RuntimeLawsFrom (fun _ => true) printExt 2 mixedModule where
  rename := (printExt_laws _).1
  dead := (printExt_laws _).2
  calls := .inl (extCallsIn_all _)
  norm := withHeld_norm model'_norm
  setter := withHeld_setter model'_setter
  array := withHeld_array model'_array rfl rfl rfl
  range := withHeld_range model'_range rfl rfl rfl
  objects := withHeld_objExt (model'_objExt _)

theorem obsUp_word (w : BitVec 64) : ObsUp [] (fun v _ => v = .word .i64 w) := by
  rintro v1 h1 v2 h2 ⟨hv, -⟩ rfl
  have h : denote h1 (.word .i64 w) = some (.word .i64 (ScalarTy.i64.clamp w)) := by simp [denote, denoteAux]
  exact AiPccJoinProofs.obsClosed_word w (.word .i64 w) h1 v2 h2
    (obsEquiv_iff.mpr ⟨h.trans (hv _ h).symm, by simp⟩) rfl

theorem lookup_one {v w : Val} {x : VarId} (h : VarEnv.lookup? [(0, v)] x = some w) : x = 0 ∧ w = v := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := List.find?_some hp
  have := List.mem_of_find?_eq_some hp
  simp only [List.mem_singleton] at this
  subst this
  exact ⟨(beq_iff_eq.mp he).symm, rfl⟩

/-- The heap of `PipelineHeld`, where the runtime holds the two stream objects, is allowed at the entry of `l_twice`. -/
theorem mixed_adm (x : BitVec 64) :
    startsFrom 2 startAdm "l_twice" twiceDecl.params [] [(0, .word .i64 x)] printHeap := by
  obtain ⟨⟨-, ⟨hw, -, -, -, hn⟩, -, -, hc⟩, h2⟩ := printHeap_adm
  refine ⟨⟨fun y v hy => ?_, ⟨hw, fun y a hy => ?_, by simp, ?_, hn⟩, fun y hy => ?_, fun y hy => ?_, hc⟩, h2⟩
  · obtain ⟨rfl, -⟩ := lookup_one hy; simp [twiceDecl]
  · cases (lookup_one hy).2
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact AiPccJoinProofs.i64_clamp x
  · simp only [twiceDecl, List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy; exact ⟨_, rfl⟩
  · replace hy : y ∈ ([] : List VarId) := hy
    cases hy

theorem mixed_ref (x : BitVec 64) (h : Heap) : OmniEval (progOf printExt mixedModule) [(0, .word .i64 x)] [] h
    twiceDecl.body (fun v _ => v = .word .i64 (x + x)) := by
  refine .callInternal (Qmid := fun v _ => v = .word .i64 (x + x)) rfl rfl rfl
    (.letOp rfl rfl (.ret rfl (by simp [valWellFormed]) ?_)) ?_
  · exact congrArg (Val.word .i64) (AiPccJoinProofs.i64_clamp (x + x))
  · rintro _ _ rfl
    exact .ret rfl (by simp [valWellFormed]) rfl

/-- **The new emission theorem, applied.** The compiler emits text for the whole module, `l_print` included. The text
    parses, and its function `l_twice` returns `x + x` for every `x`. -/
theorem mixed_emitted : ∃ llText llEmit fnEmit,
    emitModuleLLVMExtAttr? (selected "mixed" mixedModule [] .x86_64) .x86_64 = some llText ∧
    parseModule llText = some llEmit ∧ llEmit.fns.find? (·.name == "l_twice") = some fnEmit ∧
    ∀ (x : BitVec 64) (k : Nat), 8193 ≤ k →
      execFn llEmit fnEmit [.bits .i64 x] (k + 1) = .returned (some (.bits .i64 (x + x))) := by
  obtain ⟨-, llText, -, llEmit, hEmit, -, hParse, -, H⟩ :=
    pipeline_emit_llvm_sim_fn_from mixed_laws "mixed" [] "l_twice" .x86_64 (pipeEmitFnOK_split mixed_oldOK).2.2
  have run (x : BitVec 64) := H twiceDecl [] [(0, .word .i64 x)] printHeap _ [.word .i64 x] [.bits .i64 x] rfl
    (mixed_adm x) (obsUp_word (x + x)) rfl ⟨⟨rfl, by simp [intWidthOfScalar, IntWidth.bits]⟩, trivial⟩
    (by intro v hv; rw [List.mem_singleton] at hv; subst hv; exact AiPccJoinProofs.i64_clamp x) (mixed_ref x _)
  obtain ⟨_, fnEmit, -, -, -, hf, -⟩ := run 0
  refine ⟨llText, llEmit, fnEmit, hEmit, hParse, hf, fun x k hk => ?_⟩
  obtain ⟨_, fn', -, -, -, hf', hr⟩ := run x
  cases hf.symm.trans hf'
  have hB : 4097 * (topoJ (subOf (optimizeModule mixedModule).1
      (closeOver "l_twice" (optimizeModule mixedModule).1))).length + 4096 ≤ 8193 := by
    rw [← optimizeModuleCore_eq]; decide +kernel
  obtain ⟨lv, v, ty, hx, rfl, hv, -⟩ := hr k (Nat.le_trans hB hk)
  rw [hx]
  cases ty with
  | scalar s =>
    obtain ⟨rfl, rfl⟩ := hv
    simp only [intWidthOfScalar, IntWidth.bits, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | obj => simp [ValLL] at hv
  | unit => simp [ValLL] at hv

end LeanNative.Proofs.Continuity.PrintContinuity
