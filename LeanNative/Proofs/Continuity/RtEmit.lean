import LeanNative.Proofs.Lowering.RtSim
import LeanNative.Proofs.Lowering.ObjPipe
import LeanNative.Proofs.Continuity.EmitContinuity
import LeanNative.Proofs.Continuity.ObjInterproc
import LeanNative.Proofs.Passes.OptStep

/-!
# The emitted code of functions that call the runtime (`RtEmit`)

`rtEmitOK` decides, for a set `T` of functions and a table `sig` of declared functions, that selection keeps
`T`, that every function of `T` is in the fragment `rtCode`, and that emission succeeds. Then
`pipeline_emit_llvm_rt_from` says of the module that the parser reads back from the emitted text: a run of the
LNIR0 function before optimization is a run of the emitted function, from every memory that `Rel` relates to
the heap, with an oracle that obeys `RtLaws` for the calls of the runtime. The run of the function after optimization has to stay
in `Safe`, where LNIR0 counts references as C does; `keeps_true` gives this for `Safe := fun _ => True`. It also has to read
fields of constructor objects only, and reuse no other object (`ReadsCtors`). `RunsTo.execFn` is the same for `execFn`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs LeanNative.Semantics LeanNative.Transform
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.OptStep
open LeanNative.Proofs.Passes.ObsUp LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.PipelineUp LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Lowering.RtSim

/-- The declared functions that code may call: name, LLVM argument types, LNIR0 result type. -/
abbrev RtTable := List (String × List LLVMType × LNIRType)

/-- The signature of a declared function. -/
def rtTable (sig : RtTable) (f : String) : Option (List LLVMType × LNIRType) := List.lookup f sig

/-- `T` with the signatures it has in `m`, and the declared functions of `sig`. -/
def rtSigs (m : Module) (T : List String) (sig : RtTable) : Sigs where
  loc f := if T.contains f then (m.findDecl? f).map fun d => (d.params.map (·.ty), d.retTy) else none
  ext := rtTable sig

/-- The types of the parameters of `d`, as `rtCode` wants them. -/
def paramTys (d : Decl) : TyEnv := d.params.foldl (fun g p => (p.id, p.ty) :: g) []

/-- Every function of `T` is in the fragment, and no name of `sig` is a function of `m`. -/
def rtModOK (m : Module) (T : List String) (sig : RtTable) : Bool :=
  (m.decls.all fun d => !d.name.startsWith "lean_native_rt_" && (rtTable sig d.name).isNone) &&
    T.all fun f => match m.findDecl? f with
      | some d => rtCode (rtSigs m T sig) d.retTy (paramTys d) [] d.body
      | none => false

/-- The decided premise of the emission theorem. -/
def rtEmitOK (filePath : String) (raw : Module) (fb : List (String × String)) (T : List String) (sig : RtTable)
    (arch : TargetArch := .x86_64) : Bool :=
  rtModOK (optimizeModuleCore raw) T sig && reachableGuard filePath raw fb T arch &&
    (emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch).isSome

theorem mem_decls_of_fn {m : Module} {ll : LLVMModule} {arch : TargetArch} (hl : lowerModuleChecked m arch = some ll) :
    ll.globals = [] ∧ ∀ fn ∈ ll.fns, ∃ d ∈ m.decls, d.name = fn.name := by
  simp only [lowerModuleChecked, Option.bind] at hl
  cases ha : assembleModule m arch with
  | none => simp [ha] at hl
  | some l0 =>
    simp only [ha] at hl
    rw [verify_eq hl]
    obtain ⟨hg, -, hsrc, -⟩ := assemble_inv_arch' ha
    refine ⟨hg, fun fn hf => ?_⟩
    obtain ⟨d, hd, e, hx⟩ := hsrc fn hf
    exact ⟨d, hd, (lowerDeclToFn_name hx).symm⟩

/-- The lowering of a selection `s` of `o` meets the premises of the lowering theorem for the program `o`. -/
theorem modOK_of {o s : Module} {T : List String} {sig : RtTable} {arch : TargetArch} {ll : LLVMModule}
    (hc : rtModOK o T sig = true) (hsub : ∀ d ∈ s.decls, d ∈ o.decls)
    (hlk : ∀ f ∈ T, ∃ d, s.findDecl? f = some d ∧ o.findDecl? f = some d)
    (hl : lowerModuleChecked s arch = some ll) (ext : ExtOracle) : ModOK ll (progOf ext o) (rtSigs o T sig) := by
  simp only [rtModOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hn, hT⟩ := hc
  have hsrc := (mem_decls_of_fn hl).2
  refine ⟨noShimFns_of (List.all_eq_true.2 fun fn hf => ?_), fun f ptys rty hf => ?_, fun f s _ hs => ⟨?_, ?_⟩⟩
  · obtain ⟨d, hd, he⟩ := hsrc fn hf
    rw [← he, (hn d (hsub _ hd)).1]; rfl
  · simp only [rtSigs] at hf
    split at hf
    · rename_i hfT
      have hfT : f ∈ T := by simpa using hfT
      obtain ⟨d, h1, h2⟩ := hlk f hfT
      rw [h2] at hf
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
      have h3 := hT f hfT
      rw [h2] at h3
      have hdn : d.name = f := by simpa using List.find?_some h1
      obtain ⟨fn, e, h4, h5⟩ := fn_of_declC_arch hl (List.mem_of_find?_eq_some h1)
      rw [hdn] at h4
      exact ⟨d, fn, _, _, _, e, h2, hf.1, hf.2, h4, h5, h3⟩
    · cases hf
  · rw [show (progOf ext o).decls = o.decls from rfl, List.find?_eq_none]
    intro d hd he
    have := (hn d hd).2
    simp only [beq_iff_eq] at he
    simp only [rtSigs] at hs
    rw [he, hs] at this; cases this
  · rw [List.find?_eq_none]
    intro fn hfn he
    obtain ⟨d, hd, hdn⟩ := hsrc fn hfn
    have := (hn d (hsub _ hd)).2
    simp only [beq_iff_eq] at he
    simp only [rtSigs] at hs
    rw [hdn, he, hs] at this; cases this

/-- The run of function `fn` of `ll` from memory `mem`, for all large fuels. Either all its calls have answers and it ends
with a result in `G`, or it stops at its first call without an answer, and the C function does not return from that call.
`Runs` names the calls that it makes, in order. -/
def RunsTo (ll : LLVMModule) (oracle : Oracle) (Stops : StopsAt) (fn : LLVMFn) (args : List LLVMVal) (mem : ByteMem)
    (globals : List (GlobalSym × BitVec 64)) (G : CalleeRes → Prop) : Prop :=
  ∃ entry rest σ, fn.blocks = entry :: rest ∧
    bindArgs { mem := mem, globals := globals } fn.params args = some σ ∧ Ends ll oracle Stops fn σ entry G

theorem RunsTo.annotated {ll : LLVMModule} {oracle : Oracle} {Stops : StopsAt} {fn : LLVMFn} {args : List LLVMVal} {mem : ByteMem}
    {globals : List (GlobalSym × BitVec 64)} {G : CalleeRes → Prop} (arch : TargetArch)
    (H : RunsTo ll oracle Stops fn args mem globals G) :
    RunsTo (annotateExtAttrs arch ll) oracle Stops (annotated arch fn) args mem globals G := by
  obtain ⟨entry, rest, σ, h1, h2, h3⟩ := H
  refine ⟨annotBlockOf arch entry, rest.map (annotBlockOf arch), σ, by rw [annotated_blocks, h1]; rfl,
    by rw [binding_eq]; exact h2,
    Runs.map id h3 (fun K => ⟨K, fun N k hN hk => ⟨N, k, hN, hk, fun o => ?_⟩⟩) rfl fun _ g => g⟩
  rw [blocks_exec_eq]
  dsimp only [id]
  congr 1
  funext s d c r g a
  exact calls_exec_eq arch ll N o s d c r g a

/-- `RunsTo` from the start memory of the module, for `execFn`. -/
theorem RunsTo.execFn {ll : LLVMModule} {oracle : Oracle} {Stops : StopsAt} {fn : LLVMFn} {args : List LLVMVal}
    {G : CalleeRes → Prop} (hg : ll.globals = []) (H : RunsTo ll oracle Stops fn args {} [] G) :
    Runs oracle Stops (fun o k _ => execFn ll fn args k o) (.ub "unmodeled external call")
      fun r => ∃ out, G out ∧ r = calleeResToOutcome out := by
  obtain ⟨entry, rest, σ, h1, h2, h3⟩ := H
  refine Runs.map calleeResToOutcome h3 (fun K => ⟨K, fun N _ hN _ => ⟨N, N, hN, hN, fun o => ?_⟩⟩) rfl fun out g => ⟨out, g, rfl⟩
  simp only [LeanNative.Backend.LLVMAst.execFn, initGlobals, hg, initGlobalsAux, List.reverse_nil, h1, h2, execBlock]

theorem annot_globals {arch : TargetArch} {ll : LLVMModule} (h : ll.globals = []) :
    (annotateExtAttrs arch ll).globals = [] := by
  unfold annotateExtAttrs; split <;> exact h

/-- The emitted module `annotateExtAttrs arch ll`, against the program `o`. -/
theorem emitted_rt {o : Module} {T : List String} {sig : RtTable} {arch : TargetArch} {ll : LLVMModule}
    {ext : ExtOracle} {oracle : Oracle} {Stops : StopsAt} {Safe : SafeHeap} {Rel : MemRel}
    (hM : ModOK ll (progOf ext o) (rtSigs o T sig)) (C : RtLaws oracle Stops Safe Rel (rtTable sig) ext)
    {fn : String} {d : Decl} (hT : fn ∈ T) (h2 : o.findDecl? fn = some d) :
    ∃ fnEmit, (annotateExtAttrs arch ll).fns.find? (·.name == fn) = some fnEmit ∧
      ∀ env h Q vals args φ mem globals, bindParamList d.params vals [] = some env →
        TysO φ (d.params.map (·.ty)) vals args → ValsBelow h.nextAddr vals → Rel φ h mem →
        OmniEval (progOf ext o) env [] h d.body Q → Keeps Safe (progOf ext o) env h d.body → ReadsCtors (progOf ext o) env h d.body →
        RunsTo (annotateExtAttrs arch ll) oracle Stops fnEmit args mem globals (Good Rel d.retTy φ h Q) := by
  have hloc : (rtSigs o T sig).loc fn = some (d.params.map (·.ty), d.retTy) := by
    simp only [rtSigs, h2, Option.map_some, List.contains_iff_mem.2 hT, ↓reduceIte]
  obtain ⟨_, fnS, _, _, _, _, -, -, -, h4, -, -⟩ := hM.loc fn _ _ hloc
  exact ⟨annotated arch fnS, by rw [lookup_annot, h4]; rfl, fun env h Q vals args φ mem globals hb hty hbel hrel hO hS hC =>
    RunsTo.annotated arch (rt_sim hM C hloc h2 h4 hty hbel hrel hb hO hS hC)⟩

/-- `pipeline_emit_llvm_rt_from`, from any optimizer result `hR`. -/
theorem pipeline_emit_llvm_rt_of {ext : ExtOracle} {raw : Module} {P : String → Prop} {Adm : DeclAdmitted}
    {K : List Addr → (Val → Heap → Prop) → Prop} (hR : OptStep P ext Adm K raw (optimizeModule raw).1)
    (filePath : String) (fb : List (String × String)) (T : List String) (sig : RtTable) (arch : TargetArch)
    (hOK : rtEmitOK filePath raw fb T sig arch = true)
    {oracle : Oracle} {Stops : StopsAt} {Safe : SafeHeap} {Rel : MemRel} (C : RtLaws oracle Stops Safe Rel (rtTable sig) ext) :
    arch ≠ .hostUnknown ∧
    ∃ llText llEmit,
      emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧
      parseModule llText = some llEmit ∧ llEmit.globals = [] ∧
      ∀ fn d, raw.decls.find? (·.name == fn) = some d → P fn → fn ∈ T →
        ∃ d' fnEmit, (selected filePath raw fb arch).findDecl? fn = some d' ∧
          (optimizeModule raw).1.findDecl? fn = some d' ∧ d'.params = d.params ∧
          llEmit.fns.find? (·.name == fn) = some fnEmit ∧
          ∀ roots env h Q vals args φ mem globals, Adm fn d.params roots env h → K roots Q →
            bindParamList d.params vals [] = some env → TysO φ (d.params.map (·.ty)) vals args →
            ValsBelow h.nextAddr vals → Rel φ h mem → OmniEval (progOf ext raw) env [] h d.body Q →
            Keeps Safe (progOf ext (optimizeModule raw).1) env h d'.body →
            ReadsCtors (progOf ext (optimizeModule raw).1) env h d'.body →
            RunsTo llEmit oracle Stops fnEmit args mem globals (Good Rel d'.retTy φ h Q) := by
  simp only [rtEmitOK, optimizeModuleCore_eq, Bool.and_eq_true] at hOK
  obtain ⟨⟨hMod, hReach⟩, hEmitSome⟩ := hOK
  obtain ⟨llText, hEmit⟩ := Option.isSome_iff_exists.1 hEmitSome
  obtain ⟨hArch, llSel, hlSel, hParse, -, -⟩ := emitExtAttr_continuity (selected filePath raw fb arch) arch llText hEmit
  have hM := modOK_of hMod (fun d h => (selected_sublist filePath raw fb arch).subset h)
    (guarded_lookup filePath raw fb T arch hReach) hlSel ext
  refine ⟨hArch, llText, annotateExtAttrs arch llSel, hEmit, hParse, annot_globals (mem_decls_of_fn hlSel).1, ?_⟩
  intro fn d hd hP hT
  obtain ⟨d', h1, h2⟩ := guarded_lookup filePath raw fb T arch hReach fn hT
  obtain ⟨d2, h3, hps, hrun⟩ := hR fn d hd hP
  obtain rfl : d2 = d' := Option.some.inj (h3.symm.trans h2)
  obtain ⟨fnE, h4, H⟩ := emitted_rt (arch := arch) hM C hT h2
  refine ⟨d2, fnE, h1, h2, hps, h4, fun roots env h Q vals args φ mem globals hA hK hb hty hbel hrel hO hS hC => ?_⟩
  exact H env h Q vals args φ mem globals (hps ▸ hb) (hps ▸ hty) hbel hrel (hrun roots env h Q hA hK hO) hS hC

/-- **The emitted code of functions that call the runtime.** `L` holds the laws of `ext`, the LNIR0 meaning of the
    runtime functions, and `C` says that the oracle, which stands for the C code, does the same. The run of the optimized
    function has to stay in `Safe` and to read fields of constructor objects only: `C` says nothing about another step. -/
theorem pipeline_emit_llvm_rt_from {A : String → Bool} {ext : ExtOracle} {N : Nat} {raw : Module}
    (L : RuntimeLawsFrom A ext N raw)
    (filePath : String) (fb : List (String × String)) (T : List String) (sig : RtTable) (arch : TargetArch)
    (hOK : rtEmitOK filePath raw fb T sig arch = true)
    {oracle : Oracle} {Stops : StopsAt} {Safe : SafeHeap} {Rel : MemRel} (C : RtLaws oracle Stops Safe Rel (rtTable sig) ext) :
    arch ≠ .hostUnknown ∧
    ∃ llText llEmit,
      emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧
      parseModule llText = some llEmit ∧ llEmit.globals = [] ∧
      ∀ fn d, raw.decls.find? (·.name == fn) = some d → fn ∈ T →
        ∃ d' fnEmit, (selected filePath raw fb arch).findDecl? fn = some d' ∧
          (optimizeModule raw).1.findDecl? fn = some d' ∧ d'.params = d.params ∧
          llEmit.fns.find? (·.name == fn) = some fnEmit ∧
          ∀ roots env h Q vals args φ mem globals, startsFrom N startAdm fn d.params roots env h → ObsUp roots Q →
            bindParamList d.params vals [] = some env → TysO φ (d.params.map (·.ty)) vals args →
            ValsBelow h.nextAddr vals → Rel φ h mem → OmniEval (progOf ext raw) env [] h d.body Q →
            Keeps Safe (progOf ext (optimizeModule raw).1) env h d'.body →
            ReadsCtors (progOf ext (optimizeModule raw).1) env h d'.body →
            RunsTo llEmit oracle Stops fnEmit args mem globals (Good Rel d'.retTy φ h Q) := by
  obtain ⟨h1, t, l, h2, h3, h4, H⟩ := pipeline_emit_llvm_rt_of (optStep_from L) filePath fb T sig arch hOK C
  exact ⟨h1, t, l, h2, h3, h4, fun fn d hd hT => H fn d hd trivial hT⟩

end LeanNative.Proofs.Continuity
