import LeanNative.Proofs.Continuity.RtEmit
import LeanNative.Proofs.Lowering.RtReads

/-!
# The emission theorem with decided checks in place of `Keeps` and `ReadsCtors` (`RtCount`)

`countsOK m grow W` decides that `W` bounds the references that each of its functions takes (`incs`). `grow` has a bound on how
much a declared function raises any one count; that they respect it is the assumption `ExtRaises`. A declared function that is not in `grow`
is refused. `readsOK m grow W` decides that the same functions read fields only of variables that stand for a constructor
object, and reuse no others. That the functions in `grow` keep constructor objects is the assumption `ExtTags`.
`pipeline_emit_llvm_rt_counts` is `pipeline_emit_llvm_rt_from` for `Safe := CountsAgree Pers`, the condition for `lean.h`.
Its premises are about the start only: there is room for the counts, and the arguments do not reach a cell in `Pers`. An
object with the persistent mark needs neither: with `Pers` and `P` empty the theorem covers functions that reach such objects. The check conservatively rejects positive-cost cycles, and `loop_leaves` exhibits a loop for which no initial headroom
suffices. A read of a parameter
without a `cases` before is refused too, and `param_read` says why. For such a function the premise `ReadsCtors` of
`pipeline_emit_llvm_rt_from` is left, and `keeps_of_countsOK` still gives `Keeps`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs LeanNative.Semantics LeanNative.Transform
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.OptStep
open LeanNative.Proofs.Passes.ObsUp LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.PipelineUp LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Lowering.RtSim

/-- Bounds for functions, by name. -/
abbrev Bounds := List (String × Nat)

/-- The bound of a function that code calls: from `W` for a function of `m`, else from `grow`. -/
def callIncs (m : Module) (grow W : Bounds) (f : String) : Option Nat :=
  if (m.findDecl? f).isSome then W.lookup f else grow.lookup f

/-- Every bound in `W` holds, if the functions in `grow` respect theirs. -/
def countsOK (m : Module) (grow W : Bounds) : Bool :=
  W.all fun (f, w) => match m.findDecl? f with
    | some d => (incs (callIncs m grow W) [] d.body).any (· ≤ w)
    | none => false

/-- A candidate for `W` with the functions `T`: start at 0 and raise the bounds `|T| + 1` times. `countsOK` checks it. -/
def findBounds (m : Module) (grow : Bounds) (T : List String) : Bounds :=
  (List.range (T.length + 1)).foldl (fun W _ => T.filterMap fun f =>
    (m.findDecl? f).bind fun d => (incs (callIncs m grow W) [] d.body).map (f, ·)) (T.map (·, 0))

/-- `Safe` for `lean.h`: every count is one that C holds too. A cell with the persistent mark has no count and never looks exclusive, so
nothing is asked of it. The cells in `Pers` stand for persistent objects without having the mark: none of them looks exclusive. -/
def CountsAgree (Pers : Addr → Prop) (h : Heap) : Prop :=
  ∀ c ∈ h.cells, c.2.pers = false → c.2.rc < 2 ^ 31 ∧ (Pers c.1 → 2 ≤ c.2.rc)

theorem lookup_mem {W : Bounds} {f : String} {w : Nat} (h : W.lookup f = some w) : (f, w) ∈ W := by
  induction W with
  | nil => cases h
  | cons p W ih =>
    obtain ⟨g, u⟩ := p
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hg
      cases h
      rw [eq_of_beq hg]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- **The check gives `Keeps`** for a function `fn` of the module, from a start heap with room for `w` more references to
each object outside `P` that has no persistent mark, with arguments outside `P`. The cells in `Pers` are in `P`, and so is what reaches one. -/
theorem keeps_of_countsOK {m : Module} {grow W : Bounds} (hc : countsOK m grow W = true) {fn : String} {d : Decl} {w : Nat}
    (hd : m.findDecl? fn = some d) (hw : W.lookup fn = some w) {ext : ExtOracle} {P Pers : Addr → Prop}
    (hP : ∀ a, Pers a → P a) (hX : ExtRaises (grow.lookup ·) P ext) {env : VarEnv} {h : Heap} {vals : List Val}
    (hb : bindParamList d.params vals [] = some env) (hv : ∀ v ∈ vals, Outside P v) (hs : CountsAgree Pers h)
    (hr : Room P h w h) : Keeps (CountsAgree Pers) (progOf ext m) env h d.body := by
  have hW : ∀ f d w, m.findDecl? f = some d → callIncs m grow W f = some w →
      ∃ w', incs (callIncs m grow W) [] d.body = some w' ∧ w' ≤ w := by
    intro f d w hd hw
    simp only [callIncs, hd, Option.isSome_some, ↓reduceIte] at hw
    have := List.all_eq_true.1 hc _ (lookup_mem hw)
    simpa only [hd, Option.any_eq_true, decide_eq_true_eq] using this
  obtain ⟨w', h1, h2⟩ := hW fn d w hd (by simp only [callIncs, hd, Option.isSome_some, ↓reduceIte, hw])
  refine keeps_of_incs (P := P) (h0 := h) (grow := (grow.lookup ·)) (fun h' H c hc hm => ?_) hW (fun f hf => ?_) hX h1 (hr.mono h2)
    (EnvOutside.params (fun _ hx => by cases hx) hv hb)
  · by_cases hp : P c.1
    · exact hs c ((H.held c hp).1 hc) hm
    · exact ⟨(H.free c hc hp).1 hm, fun h => absurd (hP _ h) hp⟩
  · have hf : m.findDecl? f = none := hf
    simp only [callIncs, hf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- Every function of `W` reads fields only of variables that stand for a constructor object and reuses no others, and it
calls only functions of `W` and declared functions of `grow`. -/
def readsOK (m : Module) (grow W : Bounds) : Bool :=
  W.all fun (f, _) => match m.findDecl? f with
    | some d => readsKnown (fun g => (callIncs m grow W g).isSome) [] d.body
    | none => false

/-- **The check gives `ReadsCtors`** for a function `fn` of the module, if the functions in `grow` keep constructor objects. -/
theorem reads_of_readsOK {m : Module} {grow W : Bounds} (hc : readsOK m grow W = true) {fn : String} {d : Decl} {w : Nat}
    (hd : m.findDecl? fn = some d) (hw : W.lookup fn = some w) {ext : ExtOracle}
    (hX : ExtTags (fun f => (grow.lookup f).isSome) ext) {env : VarEnv} {h : Heap} (hL : LiveBelow h) :
    ReadsCtors (progOf ext m) env h d.body := by
  have hW : ∀ f d, m.findDecl? f = some d → (callIncs m grow W f).isSome = true →
      readsKnown (fun g => (callIncs m grow W g).isSome) [] d.body = true := by
    intro f d hd hw
    simp only [callIncs, hd, Option.isSome_some, ↓reduceIte] at hw
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw
    have := List.all_eq_true.1 hc _ (lookup_mem hw)
    simpa only [hd] using this
  refine reads_of_known hW (hX.mono fun f hf => ?_)
    (hW fn d hd (by simp only [callIncs, hd, Option.isSome_some, ↓reduceIte, hw])) hL
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hf
  have hn : m.findDecl? f = none := hf.2
  simpa only [callIncs, hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using hf.1

/-- **The emitted code of functions that call the runtime.** They may reach objects with the persistent mark. They reach no cell in
`Pers`, which stands for a persistent object without having the mark. The three checks are decided. The
rest is assumed of the runtime (`L`, `C`, `hX` and `hY`) or asked of the start (`hv`, `hs` and `hr`). -/
theorem pipeline_emit_llvm_rt_counts {A : String → Bool} {ext : ExtOracle} {N : Nat} {raw : Module}
    (L : RuntimeLawsFrom A ext N raw)
    (filePath : String) (fb : List (String × String)) (T : List String) (sig : RtTable) (arch : TargetArch)
    (hOK : rtEmitOK filePath raw fb T sig arch = true)
    {grow W : Bounds} (hc : countsOK (optimizeModuleCore raw) grow W = true) (hf : readsOK (optimizeModuleCore raw) grow W = true)
    {oracle : Oracle} {Stops : StopsAt} {Pers : Addr → Prop} {Rel : MemRel}
    (C : RtLaws oracle Stops (CountsAgree Pers) Rel (rtTable sig) ext) :
    arch ≠ .hostUnknown ∧
    ∃ llText llEmit,
      emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧
      parseModule llText = some llEmit ∧ llEmit.globals = [] ∧
      ∀ fn d w, raw.decls.find? (·.name == fn) = some d → fn ∈ T → W.lookup fn = some w →
        ∃ d' fnEmit, (selected filePath raw fb arch).findDecl? fn = some d' ∧
          (optimizeModule raw).1.findDecl? fn = some d' ∧ d'.params = d.params ∧
          llEmit.fns.find? (·.name == fn) = some fnEmit ∧
          ∀ P roots env h Q vals args φ mem globals, startsFrom N startAdm fn d.params roots env h → ObsUp roots Q →
            bindParamList d.params vals [] = some env → TysO φ (d.params.map (·.ty)) vals args →
            ValsBelow h.nextAddr vals → Rel φ h mem → OmniEval (progOf ext raw) env [] h d.body Q →
            (∀ a, Pers a → P a) → ExtRaises (grow.lookup ·) P ext →
            ExtTags (fun f => (grow.lookup f).isSome) ext → (∀ v ∈ vals, Outside P v) → CountsAgree Pers h →
            Room P h w h →
            RunsTo llEmit oracle Stops fnEmit args mem globals (Good Rel d'.retTy φ h Q) := by
  obtain ⟨h1, t, l, h2, h3, h4, H⟩ := pipeline_emit_llvm_rt_from L filePath fb T sig arch hOK C
  refine ⟨h1, t, l, h2, h3, h4, fun fn d w hd hT hw => ?_⟩
  obtain ⟨d', fnE, a1, a2, a3, a4, H⟩ := H fn d hd hT
  refine ⟨d', fnE, a1, a2, a3, a4, fun P roots env h Q vals args φ mem globals hA hK hb hty hbel hrel hO hP hX hY hv hs hr => ?_⟩
  rw [optimizeModuleCore_eq] at hc hf
  exact H roots env h Q vals args φ mem globals hA hK hb hty hbel hrel hO
    (keeps_of_countsOK hc a2 hw hP hX (a3 ▸ hb) hv hs hr)
    (reads_of_readsOK hf a2 hw hY fun a o e => ((C.wf φ h mem hrel).1 a o e).1)

end LeanNative.Proofs.Continuity
