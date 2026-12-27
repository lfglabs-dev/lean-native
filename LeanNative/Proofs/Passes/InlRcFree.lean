import LeanNative.Proofs.Passes.InlOwnSim
import LeanNative.Proofs.Passes.InlineFragInv

/-!
# The inlining half on the RC-free fragment (`LeanNative.Proofs.Passes.InlRcFree`)

First instance of `inline_modRefinesOn_of_inv`: the well-formedness invariant of `InlineFragInv`
(well-formed environment and join points, closed heap, RC-free code, growing heap) is closed under
evaluation (`invOK_rcFree`). Hence **`inline_modRefines_rcFree`**: with distinct declaration
names, `inlineModule` refines every `RcFree` module whose external calls stay in a set of functions
that free nothing (`growCalls`, decided), so the inlining hypothesis `hI` of
`InlineFold.inline_modRefines_of_rcFree` is now proven (`inlineCases_modRefines_rcFree`).
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.InlineFold (inlineModule inline_modRefines_of_inlineModule foldAdm
  rcFree_inlineModule)
open LeanNative.Proofs.Passes.ValNorm (ExtNorm)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup)
open LeanNative.Proofs.Passes.Own (ModRefinesOn callsIn JsCalls jsCalls_filter jsCalls_find callsIn_branch)

/-- Declared in `m`, or one of the external functions `S`. -/
def declOr (S : String → Bool) (m : Module) (fn : String) : Bool :=
  (m.decls.find? (·.name == fn)).isSome || S fn

/-- **Checked**: `m` calls no external function outside `S`. -/
def growCalls (S : String → Bool) (m : Module) : Bool := m.decls.all fun d => callsIn (declOr S m) d.body

/-- The RC-free invariant, framed by the heap at frame entry. -/
def rfI (P : String → Bool) (h₀ : Heap) (env : VarEnv) (jps : JPEnv) (h : Heap) (c : Code) : Prop :=
  (rcFreeCode c = true ∧ callsIn P c = true) ∧ EnvWF env h ∧ HeapClosed h ∧ (JpsWF h jps ∧ JsCalls P jps) ∧
    InlineFrag.Grows h₀ h

/-- What an RC-free frame returns. -/
def rfPo (h₀ : Heap) (v : Val) (h : Heap) : Prop := InlineFrag.Grows h₀ h ∧ HeapClosed h ∧ valWellFormed h v = true

theorem invOK_rcFree {S P : String → Bool} {prog : ProgEnv}
    (hP : ∀ d ∈ prog.decls, rcFreeCode d.body = true ∧ callsIn P d.body = true)
    (hPS : ∀ fn, P fn = true → prog.decls.find? (·.name == fn) = none → S fn = true) (hX : ExtGrow S prog) :
    InvOK prog (rfI P) rfPo := by
  refine ⟨?ret, ?lit, ?op, ?alloc, ?reuse, ?inc, ?dec, ?args, ?int, ?ext, ?cases, ?jp, ?jmp, ?guard⟩
  case ret => exact fun F env jps h x v ⟨_, hE, hC, _, hg⟩ hl => ⟨hg, hC, hE x v hl⟩
  case lit =>
    exact fun F env jps h d t l k ⟨hc, hE, hC, hJ, hg⟩ =>
      ⟨by simpa [rcFreeCode, callsIn] using hc, envWF_bind hE d (evalLit_wf h l), hC, hJ, hg⟩
  case op =>
    exact fun F env jps h d t op as k vs v ⟨hc, hE, hC, hJ, hg⟩ hm hp =>
      ⟨by simpa [rcFreeCode, callsIn] using hc, envWF_bind hE d (evalPrimOp_wf hC (rcFree_args_wf hE hm) hp), hC, hJ, hg⟩
  case alloc =>
    intro F env jps h h' d tag os ss k ovs sps v ⟨hc, hE, hC, ⟨hJ, hK⟩, hg⟩ _ _ ha
    obtain ⟨hg', hC', hv⟩ := heapAlloc_inv ha hC
    exact ⟨by simpa [rcFreeCode, callsIn] using hc, envWF_bind (envWF_grow hg' hE) d hv, hC',
      ⟨jpsWF_grow hg' hJ, hK⟩, grows_trans hg hg'⟩
  case reuse => intro F env jps h h' d sl slv tag os ss k ovs sps v ⟨hc, _⟩; simp [rcFreeCode] at hc
  case inc =>
    intro F env jps h h' s m k v ⟨hc, hE, hC, ⟨hJ, hK⟩, hg⟩ _ hi
    obtain ⟨hg', hC'⟩ := heapRcInc_inv hi hC
    exact ⟨by simpa [rcFreeCode, callsIn] using hc, envWF_grow hg' hE, hC', ⟨jpsWF_grow hg' hJ, hK⟩,
      grows_trans hg hg'⟩
  case dec => intro F env jps h h' s m k v ⟨hc, _⟩; simp [rcFreeCode] at hc
  case args => exact fun F env jps h d t fn as k vs ⟨_, hE, _⟩ hm => rcFree_args_wf hE hm
  case int =>
    intro F env jps h d t fn as k vs dd ce ⟨⟨hc, hS⟩, hE, hC, ⟨hJ, hK⟩, hg⟩ hm hf hb
    simp only [callsIn, Bool.and_eq_true] at hS
    refine ⟨h, ⟨hP dd (List.mem_of_find?_eq_some hf), bindParamList_wf (rcFree_args_wf hE hm) (envWF_nil h) hb,
      hC, ⟨trivial, trivial⟩, grows_refl h⟩, fun v h' ⟨hg', hC', hv⟩ => ?_⟩
    exact ⟨⟨by simpa [rcFreeCode] using hc, hS.2⟩, envWF_bind (envWF_grow hg' hE) d hv, hC',
      ⟨jpsWF_grow hg' hJ, hK⟩, grows_trans hg hg'⟩
  case ext =>
    intro F env jps h d t fn as k vs Qx ⟨⟨hc, hS⟩, hE, hC, ⟨hJ, hK⟩, hg⟩ hm hf hx
    simp only [callsIn, Bool.and_eq_true] at hS
    refine ⟨GInv h Qx, hX fn vs h Qx (hPS fn hS.1 hf) hx (rcFree_args_wf hE hm) hC, fun v h' ⟨hq, hg', hC', hv⟩ => ⟨hq, ?_⟩⟩
    exact ⟨⟨by simpa [rcFreeCode] using hc, hS.2⟩, envWF_bind (envWF_grow hg' hE) d hv, hC',
      ⟨jpsWF_grow hg' hJ, hK⟩, grows_trans hg hg'⟩
  case cases =>
    intro F env jps h s alts df sv env' br ⟨⟨hc, hS⟩, hE, hC, hJ, hg⟩ _ hmc
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    simp only [callsIn, Bool.and_eq_true] at hS
    obtain ⟨hE', hbr⟩ := matchCases_inv hC hE hmc
    refine ⟨⟨?_, callsIn_branch hS.1 hS.2 hmc⟩, hE', hC, hJ, hg⟩
    rcases hbr with ⟨a, ha, rfl⟩ | hd
    · exact rcFreeAltList_mem hc.1 ha
    · cases df with
      | none => cases hd
      | some c => cases hd; simpa [rcFreeOpt] using hc.2
  case jp =>
    intro F env jps h i ps b k ⟨⟨hc, hS⟩, hE, hC, ⟨hJ, hK⟩, hg⟩
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    simp only [callsIn, Bool.and_eq_true] at hS
    exact ⟨⟨hc.2, hS.2⟩, hE, hC, ⟨⟨⟨hE, hJ, hc.1⟩, jpsWF_filter _ hJ⟩, ⟨hS.1, hK⟩, jsCalls_filter _ hK⟩, hg⟩
  case jmp =>
    intro F env jps h i as vs ps ce cj b env' ⟨_, hE, hC, ⟨hJ, hK⟩, hg⟩ hm hf hb
    obtain ⟨hcE, hcJ, hcb⟩ := jpsWF_find hJ hf
    obtain ⟨hSb, hSj⟩ := jsCalls_find hK hf
    exact ⟨F, ⟨⟨hcb, hSb⟩, bindParamList_wf (rcFree_args_wf hE hm) hcE hb, hC,
      ⟨⟨⟨hcE, hcJ, hcb⟩, jpsWF_filter _ hcJ⟩, ⟨hSb, hSj⟩, jsCalls_filter _ hSj⟩, hg⟩, fun _ _ hp => hp⟩
  case guard =>
    intro F env jps h g f r ⟨⟨hc, hS⟩, hE, hC, hJ, hg⟩
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    simp only [callsIn, Bool.and_eq_true] at hS
    exact ⟨fun _ => ⟨⟨hc.1, hS.1⟩, hE, hC, hJ, hg⟩, fun _ => ⟨⟨hc.2, hS.2⟩, hE, hC, hJ, hg⟩⟩

/-- Entry admission of the RC-free instance: well-formed parameters only, closed heap. -/
def rfAdm : DeclAdmitted := fun _ ps _ env h =>
  EnvWF env h ∧ HeapClosed h ∧ ∀ x v, env.lookup? x = some v → x ∈ ps.map (·.id)

theorem growCalls_mem {S : String → Bool} {m : Module} (hS : growCalls S m = true) {d : Decl} (hd : d ∈ m.decls) :
    callsIn (declOr S m) d.body = true := List.all_eq_true.mp hS d hd

/-- **The inlining half of InlineCases refines every RC-free module with distinct names** that calls no external
    function outside `S`. -/
theorem inline_modRefines_rcFree {S : String → Bool} {ext : ExtOracle} {m : Module} (hN : NamesNodup m)
    (hm : RcFree m) (hS : growCalls S m = true) (hX : ExtGrow S (progOf ext m)) : ModRefines ext rfAdm m (inlineModule m) := by
  have h := inline_modRefinesOn_of_inv (ext := ext) hN (fun _ => True) rfAdm (rfI (declOr S m)) rfPo
    (invOK_rcFree (fun d hd => ⟨hm d hd, growCalls_mem hS hd⟩)
      (fun fn hP hf => by
        have hf' : m.decls.find? (·.name == fn) = none := hf
        simpa [declOr, hf'] using hP) hX)
    (fun fn d roots env h hd _ ⟨hE, hC, hdom⟩ =>
      ⟨⟨h, ⟨hm d (List.mem_of_find?_eq_some hd), growCalls_mem hS (List.mem_of_find?_eq_some hd)⟩, hE, hC,
        ⟨trivial, trivial⟩, grows_refl h⟩, hdom⟩)
  exact fun fn d hd => h fn d hd trivial

/-- **InlineCases soundness on the RC-free fragment, with no inlining hypothesis left.** -/
theorem inlineCases_modRefines_rcFree {S : String → Bool} {ext : ExtOracle} (hN0 : ∀ m, ExtNorm (progOf ext m)) {m : Module}
    (hN : NamesNodup m) (hm : RcFree m) (hS : growCalls S m = true) (hX : ExtGrow S (progOf ext m)) :
    ModRefines ext (fun fn ps roots env h => rfAdm fn ps roots env h ∧ foldAdm fn ps roots env h) m (runModule m) :=
  inline_modRefines_of_inlineModule hN0 (inline_modRefines_rcFree hN hm hS hX) (rcFree_inlineModule hm)

/-- `rcFreeModule`, whose call the pass inlines, calls no external function: for it nothing is assumed of the
    oracle but `ExtNorm`. -/
theorem inlineCases_modRefines_rcFreeModule {ext : ExtOracle} (hN0 : ∀ m, ExtNorm (progOf ext m)) :
    ModRefines ext (fun fn ps roots env h => rfAdm fn ps roots env h ∧ foldAdm fn ps roots env h)
      rcFreeModule (runModule rcFreeModule) :=
  inlineCases_modRefines_rcFree hN0 (by unfold NamesNodup; decide) rcFreeModule_rcFree
    (S := fun _ => false) (by decide) (extGrow_none _)

end LeanNative.Proofs.Passes.InlOwn
