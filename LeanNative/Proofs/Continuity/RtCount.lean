import LeanNative.Proofs.Continuity.RtEmit
import LeanNative.Proofs.Lowering.RtCounts

/-!
# The emission theorem with a decided check in place of `Keeps` (`RtCount`)

`countsOK m grow W` decides that `W` bounds how often each of its functions raises the count of one object. `grow` has such
a bound for declared functions; that they respect it is the assumption `ExtRaises`. A declared function that is not in `grow`
is refused. `pipeline_emit_llvm_rt_counts` is `pipeline_emit_llvm_rt_from` for `Safe := CountsAgree Pers`, the condition for
`lean.h`. Its premises are about the start only: there is room for the counts, and the arguments do not reach a persistent
object. A loop or a recursion that raises a count in its rounds is refused, and `loop_leaves` says why.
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

/-- `Safe` for `lean.h`, if the cells in `Pers` stand for the persistent objects: every count is one that C holds too, and
no persistent object looks exclusive. -/
def CountsAgree (Pers : Addr → Prop) (h : Heap) : Prop := ∀ c ∈ h.cells, c.2.rc < 2 ^ 31 ∧ (Pers c.1 → 2 ≤ c.2.rc)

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
each object outside `P`, with arguments outside `P`. The persistent objects are in `P`, and so is what reaches one. -/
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
  refine keeps_of_incs (P := P) (h0 := h) (grow := (grow.lookup ·)) (fun h' H c hc => ?_) hW (fun f hf => ?_) hX h1 (hr.mono h2)
    (EnvOutside.params (fun _ hx => by cases hx) hv hb)
  · by_cases hp : P c.1
    · exact hs c (H.held c hc hp)
    · exact ⟨(H.free c hc hp).1, fun h => absurd (hP _ h) hp⟩
  · have hf : m.findDecl? f = none := hf
    simp only [callIncs, hf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- **The emitted code of functions that call the runtime and reach no persistent object.** The two checks are decided. The
rest is assumed of the runtime (`L`, `C` and `hX`) or asked of the start (`hv`, `hs` and `hr`). -/
theorem pipeline_emit_llvm_rt_counts {A : String → Bool} {ext : ExtOracle} {N : Nat} {raw : Module}
    (L : RuntimeLawsFrom A ext N raw)
    (filePath : String) (fb : List (String × String)) (T : List String) (sig : RtTable) (arch : TargetArch)
    (hOK : rtEmitOK filePath raw fb T sig arch = true)
    {grow W : Bounds} (hc : countsOK (optimizeModuleCore raw) grow W = true)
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
            (∀ a, Pers a → P a) → ExtRaises (grow.lookup ·) P ext → (∀ v ∈ vals, Outside P v) → CountsAgree Pers h →
            Room P h w h →
            RunsTo llEmit oracle Stops fnEmit args mem globals (Good Rel d'.retTy φ h Q) := by
  obtain ⟨h1, t, l, h2, h3, h4, H⟩ := pipeline_emit_llvm_rt_from L filePath fb T sig arch hOK C
  refine ⟨h1, t, l, h2, h3, h4, fun fn d w hd hT hw => ?_⟩
  obtain ⟨d', fnE, a1, a2, a3, a4, H⟩ := H fn d hd hT
  refine ⟨d', fnE, a1, a2, a3, a4, fun P roots env h Q vals args φ mem globals hA hK hb hty hbel hrel hO hP hX hv hs hr => ?_⟩
  rw [optimizeModuleCore_eq] at hc
  exact H roots env h Q vals args φ mem globals hA hK hb hty hbel hrel hO
    (keeps_of_countsOK hc a2 hw hP hX (a3 ▸ hb) hv hs hr)

end LeanNative.Proofs.Continuity
