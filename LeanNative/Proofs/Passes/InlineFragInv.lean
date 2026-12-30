import LeanNative.Proofs.Passes.InlineFrag
import LeanNative.Proofs.Passes.OwnClosure1

/-!
# RC-free evaluations keep the state well-formed (`LeanNative.Proofs.Passes.InlineFragInv`)

`rcFree_inv`: in an RC-free program whose external calls stay in a set of functions that free
nothing (`ExtGrow`, `callsIn`), every evaluation of RC-free code from a well-formed state satisfies the strengthened postcondition `GInv`: the heap
only grows, stays closed, and the result is well-formed. Together with `rcFree_args_wf` this
discharges the well-formed-arguments hypothesis of `inline_call_eval` at every call of the run
(`inline_call_eval_of_envWF`). `rcFreeModule` is a non-vacuity witness: it is `RcFree` and the
pass inlines its call (`rcFreeModule_inlines`).
-/

namespace LeanNative.Proofs.Passes.InlineFrag

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.Own (callsIn JsCalls jsCalls_filter jsCalls_find callsIn_branch)

theorem gInv_trans {h h' : Heap} {Q : Val → Heap → Prop} (hg : Grows h h') {v : Val} {h'' : Heap}
    (hq : GInv h' Q v h'') : GInv h Q v h'' :=
  ⟨hq.1, grows_trans hg hq.2.1, hq.2.2⟩

/-- **The RC-free fragment preserves well-formed states.** Every call goes to a name in `P`, and the external
    functions among them are in `S`. -/
theorem rcFree_inv {S P : String → Bool} {prog : ProgEnv}
    (hP : ∀ d ∈ prog.decls, rcFreeCode d.body = true ∧ callsIn P d.body = true)
    (hPS : ∀ fn, P fn = true → prog.decls.find? (·.name == fn) = none → S fn = true)
    (hX : ExtGrow S prog) {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog env jps h c Q) :
    rcFreeCode c = true → callsIn P c = true → EnvWF env h → HeapClosed h → JpsWF h jps → JsCalls P jps →
      OmniEval prog env jps h c (GInv h Q) := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro _ _ _ hC _ _
    exact .ret hl hw ⟨hq, grows_refl h, hC, hw⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro hc hS hE hC hJ hK
    exact .letLit (ih hc hS (envWF_bind hE dst (evalLit_wf h lit)) hC hJ hK)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro hc hS hE hC hJ hK
    exact .letOp hm he (ih hc hS (envWF_bind hE dst (evalPrimOp_wf hC (rcFree_args_wf hE hm) he)) hC hJ hK)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro hc hS hE hC hJ hK
    obtain ⟨hg, hC', hv⟩ := heapAlloc_inv ha hC
    exact .alloc hm hs ha (OmniEval.mono (ih hc hS (envWF_bind (envWF_grow hg hE) dst hv) hC'
      (jpsWF_grow hg hJ) hK) (fun _ _ hq => gInv_trans hg hq))
  | reuse => intro hc; simp [rcFreeCode] at hc
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro hc hS hE hC hJ hK
    obtain ⟨hg, hC'⟩ := heapRcInc_inv hi hC
    exact .rcInc hl hi (OmniEval.mono (ih hc hS (envWF_grow hg hE) hC' (jpsWF_grow hg hJ) hK)
      (fun _ _ hq => gInv_trans hg hq))
  | rcDec => intro hc; simp [rcFreeCode] at hc
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro hc hS hE hC hJ hK
    simp only [callsIn, Bool.and_eq_true] at hS
    have hd := hP d (List.mem_of_find?_eq_some hf)
    refine .callInternal hm hf hb (ihb hd.1 hd.2 (bindParamList_wf (rcFree_args_wf hE hm) (envWF_nil h) hb)
      hC trivial trivial) ?_
    intro v hMid ⟨hq, hg, hC', hv⟩
    exact OmniEval.mono (ihk v hMid hq hc hS.2 (envWF_bind (envWF_grow hg hE) dst hv) hC'
      (jpsWF_grow hg hJ) hK) (fun _ _ hq => gInv_trans hg hq)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro hc hS hE hC hJ hK
    simp only [callsIn, Bool.and_eq_true] at hS
    refine .callExtern hm hf (hX fn argVals h Qmid (hPS fn hS.1 hf) hx (rcFree_args_wf hE hm) hC) ?_
    intro v hMid ⟨hq, hg, hC', hv⟩
    exact OmniEval.mono (ihk v hMid hq hc hS.2 (envWF_bind (envWF_grow hg hE) dst hv) hC'
      (jpsWF_grow hg hJ) hK) (fun _ _ hq => gInv_trans hg hq)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro hc hS hE hC hJ hK
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    simp only [callsIn, Bool.and_eq_true] at hS
    obtain ⟨hE', hbr⟩ := matchCases_inv hC hE hmc
    refine .cases hl hmc (ih ?_ (callsIn_branch hS.1 hS.2 hmc) hE' hC hJ hK)
    rcases hbr with ⟨a, ha, rfl⟩ | hd
    · exact rcFreeAltList_mem hc.1 ha
    · subst hd; exact hc.2
  | @jp env jps h id params body k Q _ ih =>
    intro hc hS hE hC hJ hK
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    simp only [callsIn, Bool.and_eq_true] at hS
    exact .jp (ih hc.2 hS.2 hE hC ⟨⟨hE, hJ, hc.1⟩, jpsWF_filter _ hJ⟩ ⟨⟨hS.1, hK⟩, jsCalls_filter _ hK⟩)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro _ _ hE hC hJ hK
    obtain ⟨hcE, hcJ, hcb⟩ := jpsWF_find hJ hf
    obtain ⟨hSb, hSj⟩ := jsCalls_find hK hf
    exact .jmp hm hf hb (ih hcb hSb (bindParamList_wf (rcFree_args_wf hE hm) hcE hb) hC
      ⟨⟨hcE, hcJ, hcb⟩, jpsWF_filter _ hcJ⟩ ⟨⟨hSb, hSj⟩, jsCalls_filter _ hSj⟩)
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    intro hc hS hE hC hJ hK
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    simp only [callsIn, Bool.and_eq_true] at hS
    exact .guardTrue hg (ih hc.1 hS.1 hE hC hJ hK)
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    intro hc hS hE hC hJ hK
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    simp only [callsIn, Bool.and_eq_true] at hS
    exact .guardFalse hg (ih hc.2 hS.2 hE hC hJ hK)

open LeanNative.Proofs.Passes.InlineShift in
open LeanNative.Transform.InlineCases in
/-- `inline_call_eval` with the well-formed-arguments hypothesis discharged by a well-formed
    environment. -/
theorem inline_call_eval_of_envWF {vOff jpOff retJp : Nat} {prog : ProgEnv} {env : VarEnv}
    {jps : JPEnv} {h : Heap} {rp : Param} {args : List VarId} {k : Code} {Q : Val → Heap → Prop}
    {d : Decl} {argVals : List Val} {calleeEnv : VarEnv} {Qmid : Val → Heap → Prop}
    (hm : args.mapM env.lookup? = some argVals)
    (hb : bindParamList d.params argVals [] = some calleeEnv)
    (hbody : OmniEval prog calleeEnv [] h d.body Qmid)
    (hk : ∀ v hMid, Qmid v hMid → OmniEval prog (env.bind rp.id v)
      (.mk retJp [rp] env jps k :: jps.filter (fun e => e.id != retJp)) hMid k Q)
    (hE : EnvWF env h) (hargs : ∀ a ∈ args, a < vOff)
    (hjps : ∀ e ∈ jps, e.id < jpOff) (hB : d.body.maxJp + jpOff < retJp) :
    OmniEval prog env jps h
      (.jp retJp [rp] k (bindCopies (argCopies vOff d.params args) (tr vOff jpOff retJp d.body))) Q :=
  inline_call_eval hm hb hbody hk (rcFree_args_wf hE hm) hargs hjps hB

/-! ## Non-vacuity -/

/-- `f (x0) := x1 := g(x0); ret x1`, `g (y0) := y1 := imm 0; ret y1`. -/
def rcFreeModule : Module :=
  { moduleName := "rcfree", decls :=
    [ { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj,
        body := .call 1 .obj "g" [0] (.ret 1) },
      { name := "g", params := [{ id := 0, ty := .obj }], retTy := .obj,
        body := .letLit 1 .obj (.imm 0) (.ret 1) } ] }

theorem rcFreeModule_rcFree : RcFree rcFreeModule := by decide

open LeanNative.Transform.InlineCases in
/-- The pass does inline `g` into `f`. -/
theorem rcFreeModule_inlines :
    ((runModule rcFreeModule).decls.head?.map (·.body)) =
      some (.letOp 3 .obj .copy [0] (.letLit 4 .obj (.imm 0) (.letOp 1 .obj .copy [4] (.ret 1)))) := by
  rfl

/-! ## The oracle hypothesis: a callee that frees, and one that does not -/

/-- The external functions `wit_take` (`lean_dec(x); return lean_box(0);`, an owned parameter) and `wit_look`
    (`return lean_box(lean_obj_tag(x));`, a borrowed one). -/
def takeLookProg : ProgEnv :=
  { decls := [], extCall := fun fn args h Q =>
      (fn = "wit_take" ∧ ∃ v h', args = [v] ∧ heapRcDec h v 1 = some h' ∧ Q (.imm 0) h') ∨
      (fn = "wit_look" ∧ ∃ a o, args = [.ptr a] ∧ h.lookup? a = some o ∧ Q (.imm o.tag) h) }

/-- The law for every external function, as it was before the set `S`. -/
def FreeGrowLaw (prog : ProgEnv) : Prop :=
  ∀ fn args h Q, prog.extCall fn args h Q → (∀ v ∈ args, valWellFormed h v = true) → HeapClosed h →
    prog.extCall fn args h (GInv h Q)

theorem takeLook_extGrow : ExtGrow (· == "wit_look") takeLookProg := by
  intro fn args h Q hS hE _ hC
  have hf : fn = "wit_look" := beq_iff_eq.1 hS
  rcases hE with ⟨rfl, -⟩ | ⟨-, a, o, ha, hl, hQ⟩
  · exact absurd hf (by decide)
  · exact Or.inr ⟨hf, a, o, ha, hl, hQ, grows_refl h, hC, rfl⟩

/-- One cell with one reference: `wit_take` frees it, so the heap does not grow. -/
theorem takeLook_not_freeGrow : ¬ FreeGrowLaw takeLookProg := by
  intro hL
  let o : HeapObj := { rc := 1, tag := 0, objs := [], scalars := [] }
  let h : Heap := ({} : Heap).writeCell 0 o
  have hlk : h.lookup? 0 = some o := HeapRename.lookup_writeCell_self _ _ _ (HeapObj.minRc_new)
  have hC : HeapClosed h := by
    intro c o' hl v hv
    by_cases e : 0 = c
    · subst e; rw [hlk] at hl; cases hl; exact absurd hv List.not_mem_nil
    · rw [show h.lookup? c = ({} : Heap).lookup? c from HeapRename.lookup_writeCell_ne _ _ e] at hl
      simp [Heap.lookup?] at hl
  have hd : heapRcDec h (.ptr 0) 1 = some (h.eraseCell 0) := by
    rw [heapRcDec, show h.cells.length = 1 from rfl]
    simp [heapRcDecAux, hlk, o, heapRcDecList]
  have hw : valWellFormed h (.ptr 0) = true := by rfl
  rcases hL "wit_take" [.ptr 0] h (fun _ _ => True) (Or.inl ⟨rfl, _, _, rfl, hd, trivial⟩)
    (fun v hv => by rw [List.mem_singleton.1 hv]; exact hw) hC with ⟨-, v, h', hv, hd', -, hg, -⟩ | ⟨hf, -⟩
  · cases hv
    rw [hd] at hd'
    cases hd'
    exact absurd (hg 0 hw) (by decide)
  · exact absurd hf (by decide)

end LeanNative.Proofs.Passes.InlineFrag
