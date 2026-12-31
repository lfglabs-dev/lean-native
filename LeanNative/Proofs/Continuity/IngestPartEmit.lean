import LeanNative.Proofs.Ingest.IngestPart
import LeanNative.Proofs.Continuity.EmitContinuity

/-!
# From a part of the source to the parsed LLVM text (`LeanNative.Proofs.Continuity.IngestPartEmit`)

`ingest_sound_closed` followed by `pipeline_emit_llvm_sim_fn`. `lcnf_pipeline_emit_llvm_sim_fn` says the same for a
module whose every declaration is in the ingestion fragment; here only `keep` has to be. The premises about optimization
and emission still speak of the whole module. The form `_world` also takes
functions with a world parameter. The theorems `_on` hold for runs whose in-place stores go into objects with `ok`; the names
without `_on` are the case `CtorObj`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Transform LeanNative.Proofs.Ingest
open LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.ExtOn (ExtRenameOn extCallsIn)
open LeanNative.Proofs.Passes.ValNorm LeanNative.Proofs.Passes.InlOwn

/-- `lcnf_part_emit_llvm_sim_fn` with world tokens. The lowered function gets the arguments that are none. -/
theorem lcnf_part_emit_llvm_sim_fn_world_on {ok : HeapObj → Prop} {lp : LProg} {ext : ExtOracle} {extSig : Sig}
    (pkgPfx filePath : String) (raw : Module) (callees : List (Lean.Name × CalleeInfo)) (keep : List Lean.Name)
    (fb : List (String × String)) (S : List String) (dL : Lean.Compiler.LCNF.Decl .impure) (arch : TargetArch)
    (hC : closedPartOKW pkgPfx callees lp.decls keep raw.decls = true) (hd : dL ∈ part keep lp.decls)
    (hXc : ExtResultsConform callees lp.extCall) (hXA : ApplyResultsConform lp.applyCall)
    (hO : OracleAgree callees lp.extCall (progOf ext raw).extCall) (hOA : ApplyAgree lp.applyCall (progOf ext raw).extCall)
    (hShim : ShimAgreeOn ok (progOf ext raw))
    {A : String → Bool} (hRen : ∀ n₀, ExtRenameOn A ext n₀) (hCalls : extCallsIn A raw = true)
    (hNorm : ∀ m, ExtNorm (progOf ext m))
    (hSet : LeanNative.Proofs.Passes.PipelineRefines.InitOK ext (LeanNative.Transform.InlineGuard.runModule raw))
    (hOwn : ExtOwnSig extSig ext) (hDet : ∀ m, ExternDet (progOf ext m))
    (hOK : pipeEmitFnOK extSig filePath raw fb S (mangleDeclName pkgPfx dL.name) arch = true) :
    ∃ llText llEmit d,
      emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧ parseModule llText = some llEmit ∧
      raw.decls.find? (·.name == mangleDeclName pkgPfx dL.name) = some d ∧
      ∀ (code : Lean.Compiler.LCNF.Code .impure) (roots : List VarId) (ρ : LEnv) (h : Heap) (Q : Val → Heap → Prop)
        (vals : List Val) (args : List LLVMVal),
        dL.value = .code code → InputsConform dL vals h → bindL? dL.params.toList vals [] = some ρ →
        (∀ env, bindParamList d.params (eraseWorld dL.params.toList vals) [] = some env →
          pipeOwnAdm (mangleDeclName pkgPfx dL.name) d.params roots env h) →
        ObsClosed roots Q →
          ArgsLL d.params (eraseWorld dL.params.toList vals) args → ArgsNorm (eraseWorld dL.params.toList vals) →
          LCNFEvalOn ok lp ρ [] h code Q →
        ∃ d' fnEmit,
          (selected filePath raw fb arch).findDecl? (mangleDeclName pkgPfx dL.name) = some d' ∧
          llEmit.fns.find? (·.name == mangleDeclName pkgPfx dL.name) = some fnEmit ∧
          ∀ k, 4097 * (topoJ (subOf (optimizeModule raw).1
              (closeOver (mangleDeclName pkgPfx dL.name) (optimizeModule raw).1))).length + 4096 ≤ k →
            ∃ lv v ty, execFn llEmit fnEmit args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
              llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  obtain ⟨-, llText, llSel, llEmit, hEmit, -, hParse, -, H⟩ :=
    pipeline_emit_llvm_sim_fn (ext := ext) filePath raw fb S _ arch hRen hCalls hNorm hSet hOwn hDet hOK
  have hL := hC
  simp only [closedPartOKW, partOKW, Bool.and_eq_true] at hL
  obtain ⟨d, -, hdRaw⟩ := loweredIn_find hL.1.2 hd
  refine ⟨llText, llEmit, d, hEmit, hParse, hdRaw, ?_⟩
  intro code roots ρ h Q vals args hcode hI hbind hAdm hObs hLL hN hEv
  obtain ⟨d2, env, hd2, hb, hOmni, -⟩ :=
    ingest_sound_closed_world_on (p := progOf ext raw) hC hXc hXA hO hOA hShim hd hcode hI hbind hEv
  cases hdRaw.symm.trans hd2
  obtain ⟨d', fnEmit, h1, -, -, h4, h5⟩ := H d roots env h Q _ args hdRaw (hAdm env hb) hObs hb hLL hN hOmni
  exact ⟨d', fnEmit, h1, h4, h5⟩

/-- `lcnf_part_emit_llvm_sim_fn_world_on` for runs that store into constructors only. -/
theorem lcnf_part_emit_llvm_sim_fn_world : type_of% (@lcnf_part_emit_llvm_sim_fn_world_on CtorObj) :=
  @lcnf_part_emit_llvm_sim_fn_world_on CtorObj

/-- `lcnf_part_emit_llvm_sim_fn_world_on` without a condition on stores. -/
theorem lcnf_part_emit_llvm_sim_fn_world_any : type_of% (@lcnf_part_emit_llvm_sim_fn_world_on AnyObj) :=
  @lcnf_part_emit_llvm_sim_fn_world_on AnyObj

/-- **One function, from its `.impure` LCNF to the parsed LLVM text.** `keep` holds the function and passes
`closedPartOK`. The conclusion is at the entry heap: `pipeEmitFnOK` admits no function that changes it. -/
theorem lcnf_part_emit_llvm_sim_fn_on {ok : HeapObj → Prop} {lp : LProg} {ext : ExtOracle} {extSig : Sig}
    (pkgPfx filePath : String) (raw : Module) (callees : List (Lean.Name × CalleeInfo)) (keep : List Lean.Name)
    (fb : List (String × String)) (S : List String) (dL : Lean.Compiler.LCNF.Decl .impure) (arch : TargetArch)
    (hC : closedPartOK pkgPfx callees lp.decls keep raw.decls = true) (hd : dL ∈ part keep lp.decls)
    (hXc : ExtResultsConform callees lp.extCall) (hXA : ApplyResultsConform lp.applyCall)
    (hO : OracleAgree callees lp.extCall (progOf ext raw).extCall) (hOA : ApplyAgree lp.applyCall (progOf ext raw).extCall)
    (hShim : ShimAgreeOn ok (progOf ext raw))
    {A : String → Bool} (hRen : ∀ n₀, ExtRenameOn A ext n₀) (hCalls : extCallsIn A raw = true)
    (hNorm : ∀ m, ExtNorm (progOf ext m))
    (hSet : LeanNative.Proofs.Passes.PipelineRefines.InitOK ext (LeanNative.Transform.InlineGuard.runModule raw))
    (hOwn : ExtOwnSig extSig ext) (hDet : ∀ m, ExternDet (progOf ext m))
    (hOK : pipeEmitFnOK extSig filePath raw fb S (mangleDeclName pkgPfx dL.name) arch = true) :
    ∃ llText llEmit d,
      emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧ parseModule llText = some llEmit ∧
      raw.decls.find? (·.name == mangleDeclName pkgPfx dL.name) = some d ∧
      ∀ (code : Lean.Compiler.LCNF.Code .impure) (roots : List VarId) (ρ : LEnv) (h : Heap) (Q : Val → Heap → Prop)
        (vals : List Val) (args : List LLVMVal),
        dL.value = .code code → InputsConform dL vals h → bindL? dL.params.toList vals [] = some ρ →
        (∀ env, bindParamList d.params vals [] = some env →
          pipeOwnAdm (mangleDeclName pkgPfx dL.name) d.params roots env h) →
        ObsClosed roots Q → ArgsLL d.params vals args → ArgsNorm vals → LCNFEvalOn ok lp ρ [] h code Q →
        ∃ d' fnEmit,
          (selected filePath raw fb arch).findDecl? (mangleDeclName pkgPfx dL.name) = some d' ∧
          llEmit.fns.find? (·.name == mangleDeclName pkgPfx dL.name) = some fnEmit ∧
          ∀ k, 4097 * (topoJ (subOf (optimizeModule raw).1
              (closeOver (mangleDeclName pkgPfx dL.name) (optimizeModule raw).1))).length + 4096 ≤ k →
            ∃ lv v ty, execFn llEmit fnEmit args (k + 1) = .returned (some lv) ∧ Q v h ∧ ValLL ty v lv ∧
              llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  obtain ⟨llText, llEmit, d, h1, h2, h3, H⟩ := lcnf_part_emit_llvm_sim_fn_world_on pkgPfx filePath raw callees keep fb S dL
    arch (closedPartOKW_of_closedPartOK hC) hd hXc hXA hO hOA hShim hRen hCalls hNorm hSet hOwn hDet hOK
  refine ⟨llText, llEmit, d, h1, h2, h3, ?_⟩
  intro code roots ρ h Q vals args hcode hI hbind hAdm hObs hLL hN hEv
  simp only [closedPartOK, Bool.and_eq_true] at hC
  have he := partOK_args hC.1 hd hcode hbind
  have H := H code roots ρ h Q vals args hcode hI hbind
  rw [he] at H
  exact H hAdm hObs hLL hN hEv

/-- `lcnf_part_emit_llvm_sim_fn_on` for runs that store into constructors only. -/
theorem lcnf_part_emit_llvm_sim_fn : type_of% (@lcnf_part_emit_llvm_sim_fn_on CtorObj) :=
  @lcnf_part_emit_llvm_sim_fn_on CtorObj

/-- `lcnf_part_emit_llvm_sim_fn_on` without a condition on stores. -/
theorem lcnf_part_emit_llvm_sim_fn_any : type_of% (@lcnf_part_emit_llvm_sim_fn_on AnyObj) :=
  @lcnf_part_emit_llvm_sim_fn_on AnyObj

end LeanNative.Proofs.Continuity
