import LeanNative.Proofs.Passes.InlOwnSim
import LeanNative.Proofs.Passes.InlFoldRc2
import LeanNative.Proofs.Passes.CopyForwardProofs

/-!
# InlineCases and CopyForward together (`LeanNative.Proofs.Passes.InlineForward`)

`InlineCases` alone does not refine its input: it binds arguments by `copy`, which is stuck on a dangling
pointer (`InlineDanglingReject`). `CopyForward`, the next stage, deletes these copies. Together the two
stages refine every module on which a check succeeds, with no premise on pointers:

* `inlineForwardOK m`: distinct declaration names, no `reuse` after inlining, and no `copy` left after
  `CopyForward`. The check runs the two stages, it does not inspect the runs of the program.
* `inlineForward_modRefines`: the oracle only has to return normalized words.

Between the stages the code is evaluated with an unchecked `copy` (`Eval evalLax`). For this evaluation
the simulations of inlining, folding and forwarding need no invariant. The code at the end has no
`copy`, so there `Eval evalLax` is `OmniEval` (`omni_of_lax`).
-/

namespace LeanNative.Proofs.Passes.InlineForward

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.Lax
open LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.InlineFold (inlineDecl inlineModule runModule_eq_fold)
open LeanNative.Proofs.Passes.InlFoldRc (ReuseFree foldDecl foldModule find_foldModule fold_closed foldAdm)
open LeanNative.Proofs.Passes.InlineFold (kvalid_nil)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup)
open LeanNative.Proofs.Passes.HeapRename (altBody)
open LeanNative.Proofs.Passes.Own (matchCases_ref)

/-! ## Code without `copy` -/

export LeanNative.Transform.InlineGuard (noCopy noCopyAlts noCopyOpt inlineForwardOK)

mutual
/-- `noCopy` for a join-point closure and the closures it captured. -/
def JNoCopy : JPEntry → Prop
  | .mk _ _ _ cj b => noCopy b = true ∧ JsNoCopy cj

def JsNoCopy : List JPEntry → Prop
  | [] => True
  | e :: r => JNoCopy e ∧ JsNoCopy r
end

theorem jsNoCopy_filter (id : JoinPointId) :
    ∀ {l : List JPEntry}, JsNoCopy l → JsNoCopy (l.filter (fun e => e.id != id))
  | [], _ => by simp [JsNoCopy]
  | e :: r, h => by
    simp only [JsNoCopy] at h
    simp only [List.filter_cons]
    split
    · exact ⟨h.1, jsNoCopy_filter id h.2⟩
    · exact jsNoCopy_filter id h.2

theorem jsNoCopy_find {p : JPEntry → Bool} :
    ∀ {l : List JPEntry} {e : JPEntry}, JsNoCopy l → l.find? p = some e → JNoCopy e
  | [], _, _, hf => by simp at hf
  | e' :: r, e, h, hf => by
    simp only [JsNoCopy] at h
    simp only [List.find?_cons] at hf
    split at hf
    · cases hf; exact h.1
    · exact jsNoCopy_find h.2 hf

theorem noCopyAlts_mem : ∀ {alts : List (Alt Code)}, noCopyAlts alts = true →
    ∀ a ∈ alts, noCopy (altBody a) = true
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: r, h, a, ha => by
    cases b <;> simp only [noCopyAlts, Bool.and_eq_true] at h <;>
      rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact noCopyAlts_mem h.2 a ha
    · exact h.1
    · exact noCopyAlts_mem h.2 a ha

theorem noCopy_branch {sv : Val} {h : Heap} {env env' : VarEnv} {alts : List (Alt Code)} {d : Option Code}
    {br : Code} (hA : noCopyAlts alts = true) (hD : noCopyOpt d = true)
    (hM : matchCases sv h env alts d = some (env', br)) : noCopy br = true := by
  rcases matchCases_ref hM with ⟨rfl, -⟩ | ⟨a, ha, rfl, -⟩
  · simpa [noCopyOpt] using hD
  · exact noCopyAlts_mem hA a ha

/-- **On code without `copy`, the relaxed evaluation is `OmniEval`.** -/
theorem omni_of_lax {prog : ProgEnv} (hP : ∀ d ∈ prog.decls, noCopy d.body = true) :
    Closed evalLax prog fun env jps h c Q => noCopy c = true → JsNoCopy jps → OmniEval prog env jps h c Q := by
  intro env jps h c Q hs hc hj
  cases c <;> simp only [Step] at hs <;> simp only [noCopy, Bool.and_eq_true] at hc
  case ret => obtain ⟨v, h1, h2, h3⟩ := hs; exact .ret h1 h2 h3
  case letLit => exact .letLit (hs hc hj)
  case letOp =>
    obtain ⟨vs, v, h1, h2, h3⟩ := hs
    exact .letOp h1 ((copyOnly_lax.2 h2).resolve_right fun he => by
      rw [he.1] at hc; exact absurd hc.1 (by decide)) (h3 hc.2 hj)
  case alloc => obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := hs; exact .alloc h1 h2 h3 (h4 hc hj)
  case reuse => obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5⟩ := hs; exact .reuse h1 h2 h3 h4 (h5 hc hj)
  case rcInc => obtain ⟨_, _, h1, h2, h3⟩ := hs; exact .rcInc h1 h2 (h3 hc hj)
  case rcDec => obtain ⟨_, _, h1, h2, h3⟩ := hs; exact .rcDec h1 h2 (h3 hc hj)
  case call =>
    obtain ⟨_, _, hm, ⟨_, _, h1, h2, h3⟩ | ⟨h1, h2⟩, hk⟩ := hs
    · exact .callInternal hm h1 h2 (h3 (hP _ (List.mem_of_find?_eq_some h1)) trivial) fun v h' q => hk v h' q hc hj
    · exact .callExtern hm h1 h2 fun v h' q => hk v h' q hc hj
  case cases => obtain ⟨_, _, _, h1, h2, h3⟩ := hs; exact .cases h1 h2 (h3 (noCopy_branch hc.1 hc.2 h2) hj)
  case jp => exact .jp (hs hc.2 ⟨⟨hc.1, hj⟩, jsNoCopy_filter _ hj⟩)
  case jmp =>
    obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4⟩ := hs
    have hb := jsNoCopy_find hj h2
    simp only [JNoCopy] at hb
    exact .jmp h1 h2 h3 (h4 hb.1 ⟨⟨hb.1, hb.2⟩, jsNoCopy_filter _ hb.2⟩)
  case guard =>
    obtain ⟨b, h1, h2⟩ := hs
    cases b
    · exact .guardFalse h1 (h2 hc.2 hj)
    · exact .guardTrue h1 (h2 hc.1 hj)

/-! ## Inlining under the relaxed evaluation -/

/-- With an unchecked `copy`, the inlining simulation needs no invariant. -/
theorem invOK_lax (prog : ProgEnv) :
    InvOK (Fr := Unit) prog (fun _ _ _ _ _ => True) (fun _ _ _ => True) evalLax := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    first
    | trivial
    | rfl
    | exact ⟨(), trivial, fun _ _ _ => trivial⟩
    | exact ⟨fun _ => trivial, fun _ => trivial⟩
    | exact ⟨_, by assumption, fun _ _ hq => ⟨hq, trivial⟩⟩

/-- On entry only the parameters are bound. -/
def BoundIn (ps : List Param) (env : VarEnv) : Prop := ∀ x v, env.lookup? x = some v → x ∈ ps.map (·.id)

/-- The inlined body has every outcome of the original one, if `copy` is unchecked. -/
theorem inline_lax {ext : ExtOracle} {m : Module} (hN : NamesNodup m) {d : Decl} {env : VarEnv} {h : Heap}
    {Q : Val → Heap → Prop} (hB : BoundIn d.params env) (hev : OmniEval (progOf ext m) env [] h d.body Q) :
    Eval evalLax (progOf ext (inlineModule m)) env [] h (inlineDecl m.decls d).body Q := by
  have hdm : d.body.maxVar ≤ d.maxVar := Nat.le_max_right _ _
  exact inline_sim copyOnly_lax (eval_closed _ _) (invOK_lax _) (progInl_of_nodup ext hN) hev () 3
    (m.decls.filter (fun c => c.name != d.name && !c.recursive)) (d.maxVar + 1) (d.body.maxJp + 1) 0 0
    (d.body.maxJp + 1) 0 none env [] [] [] Q _ trivial
    (canon_filter (progR := progOf ext m) (fun d hd => canon_of_nodup (l := m.decls) hN d hd) _) (fun x v h => by simpa using h)
    (fun x v hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hB x v hx)
      have := params_le d p hp; jomega)
    (by jomega) (by jomega) (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _) (by simp) trivial trivial
    (fun j hj => by cases hj) (fun v h hq => hq.1) (by simp [modeCode, ic, shift_zero, inlineDecl])

/-! ## The two stages -/

/-- InlineCases, then CopyForward: the first two stages of the pipeline. -/
def inlineForward (m : Module) : Module := CopyForward.runModule (InlineCases.runModule m)

/-- Normalized values, and only the parameters are bound. -/
def inlineAdm : DeclAdmitted := fun fn ps roots env h => BoundIn ps env ∧ foldAdm fn ps roots env h

theorem inlineForward_eq (m : Module) :
    inlineForward m = CopyForward.runModule (foldModule (inlineModule m)) := by
  rw [inlineForward, runModule_eq_fold]

/-- What the check says. -/
theorem inlineForwardOK_iff {m : Module} : inlineForwardOK m = true ↔
    NamesNodup m ∧ ReuseFree (inlineModule m) ∧ ∀ d ∈ (inlineForward m).decls, noCopy d.body = true := by
  simp only [inlineForwardOK, InlineGuard.accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc, inlineForward_eq]
  rfl

theorem find_inlineForward {m : Module} {fn : String} {d : Decl} (hd : m.decls.find? (·.name == fn) = some d) :
    (inlineForward m).decls.find? (·.name == fn) =
      some (CopyForward.runDecl (foldDecl (inlineDecl m.decls d))) := by
  have h1 : (foldModule (inlineModule m)).decls.find? (·.name == fn) = some (foldDecl (inlineDecl m.decls d)) := by
    rw [find_foldModule, find_inlineModule, hd]; rfl
  rw [inlineForward_eq]
  show ((foldModule (inlineModule m)).decls.map CopyForward.runDecl).find? _ = _
  rw [List.find?_map]
  show ((foldModule (inlineModule m)).decls.find? (·.name == fn)).map _ = _
  rw [h1]; rfl

/-- **InlineCases followed by CopyForward refines every module that passes the check.** -/
theorem inlineForward_modRefines {ext : ExtOracle} (hN : ∀ m, ExtNorm (progOf ext m)) {m : Module}
    (hC : inlineForwardOK m = true) : ModRefines ext inlineAdm m (inlineForward m) := by
  obtain ⟨hNd, hRF, hNC⟩ := inlineForwardOK_iff.mp hC
  intro fn d hd
  have hd' := find_inlineForward hd
  rw [inlineForward_eq] at hNC hd' ⊢
  refine ⟨_, hd', rfl, ?_⟩
  rintro roots env h Q ⟨hB, hEN, hHN⟩ _ hE
  have h1 := inline_lax hNd hB hE
  have h2 := h1 _ (fold_closed copyOnly_lax (progR := progOf ext (inlineModule m))
    (progO := progOf ext (foldModule (inlineModule m))) rfl hRF
    (fun fn' d' hd' => ⟨foldDecl d', by simp only [progOf] at hd' ⊢; rw [find_foldModule, hd']; rfl, rfl, rfl⟩)
    (fun fn' h' => by simp only [progOf] at h' ⊢; rw [find_foldModule, h']; rfl) (hN _)) [] []
    (hRF _ (List.mem_of_find?_eq_some (by rw [find_inlineModule, hd]; rfl))) hEN trivial hHN (kvalid_nil _ _) trivial
  have h3 := h2 _ (CopyForwardProofs.forward_closed copyOnly_lax ext _) 
    (CopyForward.params [] d.params) id _ [] (fun _ => rfl) trivial (fun _ _ _ => Iff.rfl)
  exact (h3 _ (omni_of_lax hNC) (hNC _ (List.mem_of_find?_eq_some hd')) trivial).mono fun _ _ hq => hq.1

/-- The first pipeline stage is `InlineCases` where the check succeeds, and does nothing elsewhere. -/
theorem guard_eq (m : Module) :
    InlineGuard.runModule m = if inlineForwardOK m then InlineCases.runModule m else m := by
  rw [runModule_eq_fold]
  show { m with decls := if inlineForwardOK m then _ else m.decls } = _
  split <;> rfl

/-- **The first two pipeline stages refine every module.** -/
theorem guardForward_modRefines {ext : ExtOracle} (hN : ∀ m, ExtNorm (progOf ext m)) (m : Module) :
    ModRefines ext inlineAdm m (CopyForward.runModule (InlineGuard.runModule m)) := by
  rw [guard_eq]
  split
  · rename_i hC; exact inlineForward_modRefines hN hC
  · exact fun fn d hd => (CopyForwardProofs.copyForward_passSound ext inlineAdm m trivial).2 fn d hd

end LeanNative.Proofs.Passes.InlineForward
