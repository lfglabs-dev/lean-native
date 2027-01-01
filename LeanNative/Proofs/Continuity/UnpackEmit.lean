import LeanNative.Proofs.Continuity.IngestEmitContinuity
import LeanNative.Proofs.Continuity.RtEmit
import LeanNative.Proofs.Continuity.SipRoundSlice
import LeanNative.Proofs.Passes.UnpackWitness

/-!
# From the source module to the emitted text, with the stage that unpacks loops

A build runs `unpackLoops` and then the stages of `optimizeModule`. The theorems with `pipeline_emit_llvm` start behind
the new stage: they hold for every module, so also for `unpackLoops raw`. The theorems here start with `raw`. Their
premises are those of the old ones about `unpackLoops raw`, and `UnpackLawful` about `raw`.

The theorems that use the ownership check (`pipeline_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`) have no form
here. They speak of a build where `unpackLoops raw = raw`, as it is for `SipRound` (`unpackLoops_sipRound`). For the
optimizer alone, `UnpackOwn.lean` has the ownership theorems that start with `raw`. The build here is `--backend=hybrid`
where `Par.unmark` changes nothing.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Transform LeanNative.Proofs.Ingest
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Lowering.RtSim
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.OptStep
open LeanNative.Proofs.Passes.ExtOn LeanNative.Proofs.Passes.ObsUp LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.ValNorm LeanNative.Proofs.Passes.UnpackLoopsPass

/-- The stage alone, from the laws that the later stages assume and `UnpackLawful`. -/
theorem unpackLoops_of_laws {A : String → Bool} {ext : ExtOracle} {N : Nat} {raw : Module}
    (L : RuntimeLawsFrom A ext N (unpackLoops raw)) (hU : UnpackLawful A ext raw) :
    ModRefinesUp ext (startsFrom N startAdm) raw (unpackLoops raw) :=
  unpackLoops_refinesUpFrom L.rename hU (by rw [← unpackLoops_externSigs]; exact L.objects)

/-- `pipeline_emit_llvm_sim_fn_from` for the module that ingestion made. -/
theorem build_emit_llvm_sim_fn_from {A : String → Bool} {ext : ExtOracle} {N : Nat} {raw : Module}
    (L : RuntimeLawsFrom A ext N (unpackLoops raw)) (hU : UnpackLawful A ext raw) (filePath : String)
    (fb : List (String × String)) (fn : String) (arch : TargetArch)
    (hOK : optEmitFnOK filePath (unpackLoops raw) fb fn arch = true) :
    arch ≠ .hostUnknown ∧
    ∃ llText llSel llEmit,
      emitModuleLLVMExtAttr? (selected filePath (unpackLoops raw) fb arch) arch = some llText ∧
      lowerModuleChecked (selected filePath (unpackLoops raw) fb arch) arch = some llSel ∧
      parseModule llText = some llEmit ∧
      llEmit = annotateExtAttrs arch llSel ∧
      ∀ d roots env h Q vals args,
        raw.decls.find? (·.name == fn) = some d →
        startsFrom N startAdm fn d.params roots env h → ObsUp roots Q →
        bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
        OmniEval (progOf ext raw) env [] h d.body Q →
        ∃ d' fnEmit,
          (selected filePath (unpackLoops raw) fb arch).findDecl? fn = some d' ∧
          (optimizeAll raw).findDecl? fn = some d' ∧
          d'.params = d.params ∧
          llEmit.fns.find? (·.name == fn) = some fnEmit ∧
          ∀ k, 4097 * (topoJ (subOf (optimizeAll raw) (closeOver fn (optimizeAll raw)))).length + 4096 ≤ k →
            ∃ lv v ty,
              execFn llEmit fnEmit args (k + 1) = .returned (some lv) ∧
              Q v h ∧ ValLL ty v lv ∧
              llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  obtain ⟨hArch, llText, llSel, llEmit, h1, h2, h3, h4, H⟩ := pipeline_emit_llvm_sim_fn_from L filePath fb fn arch hOK
  refine ⟨hArch, llText, llSel, llEmit, h1, h2, h3, h4, fun d roots env h Q vals args hd hA hQ hb hargs hn hE => ?_⟩
  obtain ⟨d1, hd1, hp, hr⟩ := unpackLoops_of_laws L hU fn d hd
  rw [optimizeAll, optimizeModuleCore_eq, ← hp]
  exact H d1 roots env h Q vals args hd1 (hp ▸ hA) hQ (hp ▸ hb) (hp ▸ hargs) hn (hr roots env h Q hA hQ hE)

/-- `pipeline_emit_llvm_rt_from` for the module that ingestion made. -/
theorem build_emit_llvm_rt_from {A : String → Bool} {ext : ExtOracle} {N : Nat} {raw : Module}
    (L : RuntimeLawsFrom A ext N (unpackLoops raw)) (hU : UnpackLawful A ext raw)
    (filePath : String) (fb : List (String × String)) (T : List String) (sig : RtTable) (arch : TargetArch)
    (hOK : rtEmitOK filePath (unpackLoops raw) fb T sig arch = true)
    {oracle : Oracle} {Stops : StopsAt} {Safe : SafeHeap} {Rel : MemRel} (C : RtLaws oracle Stops Safe Rel (rtTable sig) ext) :
    arch ≠ .hostUnknown ∧
    ∃ llText llEmit,
      emitModuleLLVMExtAttr? (selected filePath (unpackLoops raw) fb arch) arch = some llText ∧
      parseModule llText = some llEmit ∧ llEmit.globals = [] ∧
      ∀ fn d, raw.decls.find? (·.name == fn) = some d → fn ∈ T →
        ∃ d' fnEmit, (selected filePath (unpackLoops raw) fb arch).findDecl? fn = some d' ∧
          (optimizeAll raw).findDecl? fn = some d' ∧ d'.params = d.params ∧
          llEmit.fns.find? (·.name == fn) = some fnEmit ∧
          ∀ roots env h Q vals args φ mem globals, startsFrom N startAdm fn d.params roots env h → ObsUp roots Q →
            bindParamList d.params vals [] = some env → TysO φ (d.params.map (·.ty)) vals args →
            ValsBelow h.nextAddr vals → Rel φ h mem → OmniEval (progOf ext raw) env [] h d.body Q →
            Keeps Safe (progOf ext (optimizeAll raw)) env h d'.body →
            ReadsCtors (progOf ext (optimizeAll raw)) env h d'.body →
            RunsTo llEmit oracle Stops fnEmit args mem globals (Good Rel d'.retTy φ h Q) := by
  obtain ⟨hArch, t, l, h1, h2, h3, H⟩ := pipeline_emit_llvm_rt_from L filePath fb T sig arch hOK C
  refine ⟨hArch, t, l, h1, h2, h3, fun fn d hd hT => ?_⟩
  obtain ⟨d1, hd1, hp, hr⟩ := unpackLoops_of_laws L hU fn d hd
  obtain ⟨d', fnE, h4, h5, h6, h7, run⟩ := H fn d1 hd1 hT
  rw [optimizeAll, optimizeModuleCore_eq]
  exact ⟨d', fnE, h4, h5, h6.trans hp, h7, fun roots env h Q vals args φ mem globals hA hQ hb hty hbel hrel hE =>
    run roots env h Q vals args φ mem globals (hp ▸ hA) hQ (hp ▸ hb) (hp ▸ hty) hbel hrel (hr roots env h Q hA hQ hE)⟩

/-- `lcnf_pipeline_emit_llvm_sim_fn_from` for a build: from the compiler's `LCNF` to the emitted text, for runs
whose in-place stores go into objects with `ok`. -/
theorem lcnf_build_emit_llvm_sim_fn_from_on {ok : HeapObj → Prop}
    {lp : LProg} {ext : ExtOracle}
    (pkgPfx filePath : String) (raw : Module)
    (callees : List (Lean.Name × CalleeInfo))
    (fb : List (String × String)) (fn : String) (arch : TargetArch)
    (hP : ProgInFragment lp callees = true)
    (hPF : progSimFrag lp callees = true)
    (hX : ExtResultsConform callees lp.extCall)
    (hXA : ApplyResultsConform lp.applyCall)
    (hO : OracleAgree callees lp.extCall (progOf ext raw).extCall)
    (hOA : ApplyAgree lp.applyCall (progOf ext raw).extCall)
    (hShim : ShimAgreeOn ok (progOf ext raw))
    (hm : ingestDecls pkgPfx callees lp.decls = .ok raw.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    {A : String → Bool} {N : Nat} (L : RuntimeLawsFrom A ext N (unpackLoops raw)) (hU : UnpackLawful A ext raw)
    (hOK : optEmitFnOK filePath (unpackLoops raw) fb fn arch = true) :
    arch ≠ .hostUnknown ∧
    ∃ llText llSel llEmit,
      emitModuleLLVMExtAttr? (selected filePath (unpackLoops raw) fb arch) arch = some llText ∧
      lowerModuleChecked (selected filePath (unpackLoops raw) fb arch) arch = some llSel ∧
      parseModule llText = some llEmit ∧
      llEmit = annotateExtAttrs arch llSel ∧
      ∀ (dL : Lean.Compiler.LCNF.Decl .impure) (d : LNIR0.Decl)
        (code : Lean.Compiler.LCNF.Code .impure)
        (roots : List VarId) (ρ : LEnv) (h : Heap) (Q : Val → Heap → Prop)
        (vals : List Val) (args : List LLVMVal),
        dL ∈ lp.decls →
        lowerImpureDecl dL pkgPfx 16384 callees = .ok d →
        raw.decls.find? (·.name == fn) = some d →
        dL.value = .code code →
        InputsConform dL vals h →
        bindL? dL.params.toList vals [] = some ρ →
        (∀ env, bindParamList d.params vals [] = some env → startsFrom N startAdm fn d.params roots env h) →
        ObsUp roots Q →
        ArgsLL d.params vals args →
        ArgsNorm vals →
        LCNFEvalOn ok lp ρ [] h code Q →
        ∃ d' fnEmit,
          (selected filePath (unpackLoops raw) fb arch).findDecl? fn = some d' ∧
          (optimizeAll raw).findDecl? fn = some d' ∧
          d'.params = d.params ∧
          llEmit.fns.find? (·.name == fn) = some fnEmit ∧
          ∀ k, 4097 * (topoJ (subOf (optimizeAll raw) (closeOver fn (optimizeAll raw)))).length + 4096 ≤ k →
            ∃ lv v ty,
              execFn llEmit fnEmit args (k + 1) = .returned (some lv) ∧
              Q v h ∧ ValLL ty v lv ∧
              llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  obtain ⟨hArch, llText, llSel, llEmit, hEmit, hlSel, hParse, hEq, H⟩ :=
    build_emit_llvm_sim_fn_from L hU filePath fb fn arch hOK
  refine ⟨hArch, llText, llSel, llEmit, hEmit, hlSel, hParse, hEq, ?_⟩
  intro dL d code roots ρ h Q vals args hd hlow hdRaw hcode hI hbind hAdm hObs hArgsLL hArgsN hEv
  obtain ⟨envN, hbindN, hOmni, _⟩ :=
    ingest_sound hP hPF hX hXA hO hOA hShim hm hs fapLocalSim_holds fapExtSim_holds hd hlow hcode hI hbind hEv
  exact H d roots envN h Q vals args hdRaw (hAdm envN hbindN) hObs hbindN hArgsLL hArgsN hOmni

/-- `lcnf_build_emit_llvm_sim_fn_from_on` for runs that store into constructors only. -/
theorem lcnf_build_emit_llvm_sim_fn_from : type_of% (@lcnf_build_emit_llvm_sim_fn_from_on CtorObj) :=
  @lcnf_build_emit_llvm_sim_fn_from_on CtorObj

/-- `lcnf_build_emit_llvm_sim_fn_from_on` without a condition on stores. -/
theorem lcnf_build_emit_llvm_sim_fn_from_any : type_of% (@lcnf_build_emit_llvm_sim_fn_from_on AnyObj) :=
  @lcnf_build_emit_llvm_sim_fn_from_on AnyObj

/-- The stage leaves `SipRound` as it is, so the theorems about its optimized module are about what a build runs. -/
theorem unpackLoops_sipRound : unpackLoops sipRoundRawModule = sipRoundRawModule :=
  runModule_idle (List.isEmpty_iff.1 (by decide +kernel)) (List.isEmpty_iff.1 (by decide +kernel))

end LeanNative.Proofs.Continuity
