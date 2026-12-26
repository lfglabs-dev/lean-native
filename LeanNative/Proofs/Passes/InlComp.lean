import LeanNative.Proofs.Passes.InlFoldRc2
import LeanNative.Proofs.Passes.InlOwnWit
import LeanNative.Proofs.Passes.PipelineRefines
import LeanNative.Proofs.Passes.SmallLoopOwn

/-!
# The default pipeline on the ownership fragment (`InlComp`)

`optimizeModule` runs `InlineCases` (= `foldModule ∘ inlineModule`), two copy/unbox rounds,
`PerceusReuse` and `WordPeephole`, in that order. `PipelineRefines.optimizeModule_refines` needs
an InlineCases admission and `LocalUnique` for the module Perceus receives. This file composes the
per-declaration ownership theorems instead, and leaves that theorem unchanged.

1. inlining: `inline_modRefinesOn_own` (`NamesNodup m`, `ownClosed extSig m S`);
2. `cases` folding: `fold_modRefinesR` (`ReuseFree (inlineModule m)`);
3. forwarding and unboxing: `twoRounds_refines` (whole module);
4. Perceus: `perceus_modRefinesOn_of_ownClosed` (`ownClosed` of the module Perceus receives);
5. word peephole: `wordPeephole_passSound` (whole module);
6. arbitrary external oracles: check that no countdown specialization fires;
7. loop copies: `SmallLoopOwn.runModule_refinesOn` (`LoopOK`).

The per-stage fragment conditions are bundled into one Boolean check on the input module,
`pipeOwnOK extSig m S`. It evaluates the passes, so `ownClosed` after inlining and unboxing is a
checked condition rather than a proved preservation lemma. The oracle hypotheses are those of
`optimizeModule_refines` plus `ExtOwnSig` and `ExternDet` (for `ExtSelf`, via `extSelf_of`).

A copied loop calls the tag test, `unbox` and `box`, which the source does not call. `LoopOK` asks
for the laws of these calls, or that the names in question do not reach them after optimization. The
second case needs no law, and every lowering fragment gives it (`optimizeModule_modRefinesOn_calls`).
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlineFold (inlineModule foldModule runModule_eq_fold foldAdm)
open LeanNative.Proofs.Passes.InlFoldRc (ReuseFree fold_modRefinesR)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup)
open LeanNative.Proofs.Passes.SmallLoopOwn (LoopOK notRt notRt_refines runModule_refinesOn)
open LeanNative.Proofs.Passes.PipelineRefines (beforeCountdown unboxAdm_wpAdm optimizeModule_fst twoRounds twoRounds_refines)

/-! ## `ModRefinesOn` algebra -/

theorem ModRefinesOn.refl (P : String → Prop) (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefinesOn P ext Adm m m :=
  fun _ d hd _ => ⟨d, hd, rfl, RefinesOn.refl _ _ _⟩

theorem ModRefinesOn.trans {P : String → Prop} {ext : ExtOracle} {Adm : DeclAdmitted} {m1 m2 m3 : Module}
    (h12 : ModRefinesOn P ext Adm m1 m2) (h23 : ModRefinesOn P ext Adm m2 m3) : ModRefinesOn P ext Adm m1 m3 := by
  intro fn d hd hP
  obtain ⟨d2, hd2, hp2, hr12⟩ := h12 fn d hd hP
  obtain ⟨d3, hd3, hp3, hr23⟩ := h23 fn d2 hd2 hP
  rw [hp2] at hr23
  exact ⟨d3, hd3, hp3.trans hp2, RefinesOn.trans hr12 hr23⟩

theorem ModRefinesOn.mono_adm {P : String → Prop} {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module}
    (hA : ∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h)
    (hR : ModRefinesOn P ext A m m') : ModRefinesOn P ext A' m m' := by
  intro fn d hd hP
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd hP
  exact ⟨d', hd', hp, fun roots env h Q hAd hQ hE => hr roots env h Q (hA _ _ _ _ _ hAd) hQ hE⟩

theorem ModRefines.toOn {P : String → Prop} {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module}
    (hR : ModRefines ext Adm m m') : ModRefinesOn P ext Adm m m' :=
  fun fn d hd _ => hR fn d hd

/-! ## The composed theorem -/

/-- The admission: the ownership admission and the unboxing admission (which implies the
    folding and peephole admissions). -/
def pipeOwnAdm : DeclAdmitted := fun fn ps roots env h => callAdm fn ps roots env h ∧ UnboxSim.unboxAdm fn ps roots env h

/-- **The checked fragment of the composed theorem**, one condition per stage, each on the
    module that stage receives. -/
def pipeOwnOK (extSig : Sig) (m : Module) (S : List String) : Bool :=
  decide (NamesNodup m) && ownClosed extSig m S && decide (ReuseFree (inlineModule m)) &&
    ownClosed extSig (twoRounds (InlineCases.runModule m)) S &&
    !NatCountdownSpec.enabled (PipelineRefines.beforeCountdown m)

/-- Off the countdown pass, the loop copy is the only stage after `beforeCountdown`. -/
private theorem optimizeModule_off {extSig : Sig} {m : Module} {S : List String}
    (hC : pipeOwnOK extSig m S = true) : (optimizeModule m).1 = SmallLoop.runModule (beforeCountdown m) := by
  simp only [pipeOwnOK, Bool.and_eq_true, Bool.not_eq_true'] at hC
  rw [optimizeModule_fst, NatCountdownSpec.runModule, hC.2]; rfl

/-- The stages before the loop copy. -/
private theorem beforeCountdown_modRefinesOn_own {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : PipelineRefines.InitOK ext (InlineCases.runModule m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeOwnOK extSig m S = true) :
    ModRefinesOn (· ∈ S) ext pipeOwnAdm m (beforeCountdown m) := by
  simp only [pipeOwnOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨hNd, hS1⟩, hRF⟩, hS2⟩, -⟩ := hC
  rw [beforeCountdown, runModule_eq_fold]
  have h1 := ModRefinesOn.mono_adm (A' := pipeOwnAdm) (fun _ _ _ _ _ hA => hA.1)
    (inline_modRefinesOn_own (ext := ext) S hNd (extOwn_of_sig hE m) (extSelf_of (hX 0 m) (hD m)) hS1)
  have h2 : ModRefinesOn (· ∈ S) ext pipeOwnAdm (inlineModule m) (foldModule (inlineModule m)) :=
    ModRefinesOn.mono_adm (fun _ _ _ _ _ hA => ⟨hA.2.2.2.2.1, hA.2.2.2.2.2⟩)
      (ModRefines.toOn (fold_modRefinesR hN _ hRF))
  rw [runModule_eq_fold] at hS2 hSet
  have h3 : ModRefinesOn (· ∈ S) ext pipeOwnAdm (foldModule (inlineModule m))
      (twoRounds (foldModule (inlineModule m))) :=
    ModRefinesOn.mono_adm (fun _ _ _ _ _ hA => hA.2)
      (ModRefines.toOn (twoRounds_refines hX hN _ hSet))
  have h4 := ModRefinesOn.mono_adm (A' := pipeOwnAdm) (fun _ _ _ _ _ hA => hA.1)
    (perceus_modRefinesOn_of_ownClosed (ext := ext) _ S (hX 0 _) (extOwn_of_sig hE _) hS2)
  have h5 : ModRefinesOn (· ∈ S) ext pipeOwnAdm _ _ :=
    ModRefinesOn.mono_adm (fun _ _ _ _ _ hA => unboxAdm_wpAdm hA.2)
      (ModRefines.toOn ((WordPeepholePass.wordPeephole_passSound hN
        (PerceusReuse.runModule (twoRounds (foldModule (inlineModule m)))) trivial).2))
  exact ModRefinesOn.trans (ModRefinesOn.trans h1 h2) (ModRefinesOn.trans h3 (ModRefinesOn.trans h4 h5))

private theorem callAdm_admitted {f : String} {ps : List Param} {r : List Addr} {e : VarEnv} {h : Heap}
    (hA : callAdm f ps r e h) : SmallLoopProofs.admitted f ps r e h := hA.2.2.2

/-- **End-to-end per-declaration refinement of the default pipeline on the ownership fragment**,
    also for modules in which the loop copy fires. -/
theorem optimizeModule_modRefinesOn_own {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : PipelineRefines.InitOK ext (InlineCases.runModule m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hL : LoopOK ext (optimizeModule m).1 S) (hC : pipeOwnOK extSig m S = true) :
    ModRefinesOn (· ∈ S) ext pipeOwnAdm m (optimizeModule m).1 := by
  rw [optimizeModule_off hC] at hL ⊢
  exact ModRefinesOn.trans (beforeCountdown_modRefinesOn_own S hX hN hSet hE hD hC)
    (ModRefinesOn.mono_adm (fun _ _ _ _ _ hA => callAdm_admitted hA.1)
      (runModule_refinesOn hL))

/-- **The same without any law for the loop calls**, for the names in `S` that also lie in a set `P`
    closed under the calls of the optimized module, none of them to the runtime. -/
theorem optimizeModule_modRefinesOn_calls {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : PipelineRefines.InitOK ext (InlineCases.runModule m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m)) (hC : pipeOwnOK extSig m S = true)
    (P : String → Bool) (cl : ∀ f d, P f = true → (optimizeModule m).1.decls.find? (·.name == f) = some d →
      callsIn P d.body = true ∧ callsIn notRt d.body = true) :
    ModRefinesOn (fun f => f ∈ S ∧ P f = true) ext pipeOwnAdm m (optimizeModule m).1 := by
  rw [optimizeModule_off hC] at cl ⊢
  exact ModRefinesOn.trans
    (fun f d hd h => beforeCountdown_modRefinesOn_own S hX hN hSet hE hD hC f d hd h.1)
    (fun f d hd h => notRt_refines (fun f d hf hd => (cl f d hf hd).1) (fun f d hf hd => (cl f d hf hd).2) f d hd h.2)

/-! ## Non-vacuity -/

/-- `inlWitModule` (`main x := f x`, `f x := dec x; ctor0`) is in the checked fragment. -/
theorem pipeOwnOK_wit (extSig : Sig) : pipeOwnOK extSig inlWitModule ["main", "f"] = true := rfl

/-- On `inlWitModule` the pipeline inlines `f` into `main`, and Perceus then fuses `dec; alloc`
    into `reuse` in both declarations. -/
theorem optimizeModule_wit_body : (optimizeModule inlWitModule).1.decls.map (·.body) =
    [.reuse 1 0 0 [] [] (.ret 1),
     .reuse 4 0 0 [] [] (.ret 4)] := by
  rw [← optimizeModuleCore_eq]; rfl

/-- **Non-vacuity of `optimizeModule_modRefinesOn_own`**: both declarations of `inlWitModule`
    are covered, through inlining and Perceus fusion. -/
theorem optimizeModule_modRefinesOn_wit (extSig : Sig) :
    ModRefinesOn (· ∈ ["main", "f"]) (fun _ _ _ _ => False) pipeOwnAdm inlWitModule
      (optimizeModule inlWitModule).1 :=
  optimizeModule_modRefinesOn_own _ UnboxSim.extRename_false WordPeepholePass.extNorm_false
    (.inl ScalarSetter.spec_none)
    (fun _ _ _ _ _ hF _ => hF.elim) (fun _ _ _ _ _ _ hF _ => hF.elim)
    (.inr (by rw [← optimizeModuleCore_eq]; rfl)) (pipeOwnOK_wit extSig)

open PipelineRefines (model')

/-! ### A module with a copied loop -/

/-- Count `n` down until the flag is set, then return `a`. -/
def loopWitModule : Module :=
  { moduleName := "loop", decls := [{
    name := "walk", params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i8 }, { id := 2, ty := .scalar .i64 }],
    retTy := .scalar .i64, recursive := true, body :=
      .cases 1 [.litAlt (.word .i8 1) (.rcDec 0 1 (.ret 2))] <| some <|
      .letLit 3 .obj (.imm 1) <| .call 4 .obj "lean_native_rt_nat_sub" [0,3] <| .rcDec 0 1 <|
      .letLit 5 .obj (.imm 0) <| .call 6 (.scalar .i8) "lean_native_rt_nat_dec_eq" [4,5] <|
      .call 7 (.scalar .i64) "walk" [4,6,2] (.ret 7) }] }

/-- The runtime calls borrow their arguments; subtraction and `box` return an object. -/
def natSig : Sig := fun f n =>
  (List.replicate n { id := 0, ty := .obj, borrow := true },
    f != "lean_native_rt_nat_sub" && f != "lean_native_rt_box")

/-- The ownership check accepts the module although the loop copy fires in it. -/
theorem natSig_ok : pipeOwnOK natSig loopWitModule ["walk"] = true := by decide +kernel

theorem loopWit_fires : (optimizeModule loopWitModule).1 = SmallLoop.runModule loopWitModule ∧
    SmallLoop.decisions loopWitModule = [("walk", none)] := by
  rw [← optimizeModuleCore_eq]; exact ⟨rfl, rfl⟩

private theorem post {ps : List Param} {vs R : List Val} {h : Heap} {rt : Bool} {v : Val}
    (np : ∀ a, v ≠ .ptr a) (os : rt = false → ObjShaped v) (hC : CallPre ps vs h R) : OPost rt R h v h := by
  have hI : RcInv h R := rcInv_sub hC.2.1 (fun a => by simp only [pc_append]; omega)
  refine ⟨rcInv_sub hC.2.1 (fun a => ?_), pres_refl hI, hC.2.2.1, fun _ => np, os⟩
  have : pc a [v] = 0 := by cases v <;> first | rfl | exact absurd rfl (np _)
  simp only [pc_append]; omega

theorem natSig_model : ExtOwnSig natSig model' := by
  intro fn args h Q R hq hC
  unfold model' at hq ⊢
  split at hq
  all_goals first
    | exact hq.elim
    | exact ⟨hq, post (fun _ e => Val.noConfusion e) (fun e => by first | trivial | exact absurd e (by decide)) hC⟩

theorem model'_det (m : Module) : ExternDet (progOf model' m) := by
  intro fn args h Q1 Q2 h1 h2
  simp only [progOf] at h1 h2 ⊢
  unfold model' at h1 h2 ⊢
  split at h1 <;> first | exact h1.elim | exact ⟨h1, h2⟩

/-- **Non-vacuity of `LoopOK` by the laws**: one oracle satisfies every premise. -/
theorem loopWit_refines :
    ModRefinesOn (· ∈ ["walk"]) model' pipeOwnAdm loopWitModule (optimizeModule loopWitModule).1 :=
  optimizeModule_modRefinesOn_own _ PipelineRefines.model'_rename PipelineRefines.model'_norm
    (.inl PipelineRefines.model'_setter) natSig_model model'_det
    (.inl ⟨PipelineRefines.model'_spec, PipelineRefines.model'_word⟩) natSig_ok

/-- **`LoopOK` cannot be dropped**: the oracle with no behavior satisfies the other premises. `walk 3 1 9`
    returns without a runtime call, while the copied loop first tests the tag. -/
theorem loopWit_needs_laws : ¬ ModRefinesOn (· ∈ ["walk"]) (fun _ _ _ _ => False) pipeOwnAdm loopWitModule
      (optimizeModule loopWitModule).1 := by
  intro r
  obtain ⟨d, hd, _, hr⟩ := r "walk" _ rfl (List.mem_singleton.mpr rfl)
  rw [loopWit_fires.1] at hd
  have : (SmallLoop.runModule loopWitModule).decls.find? (·.name == "walk") =
    some (SmallLoop.runDecl loopWitModule.decls.head!) := rfl
  cases this.symm.trans hd
  have bad := hr [] [(2, .word .i64 9), (1, .word .i8 1), (0, .imm 3)] { nextAddr := 0, cells := [] }
    (fun v _ => v = .word .i64 9) ?_ (AiPccJoinProofs.obsClosed_word 9) ?_
  · cases bad with
    | jp bad => cases bad with
      | jp bad => cases bad with
        | callExtern _ _ hx => exact hx
        | callInternal _ hf => cases hf
  · have lk : ∀ x v, VarEnv.lookup? [(2, .word .i64 9), (1, .word .i8 1), (0, .imm 3)] x = some v →
        v = .word .i64 9 ∨ v = .word .i8 1 ∨ v = .imm 3 := fun x v e => by
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp e
      have := List.mem_of_find?_eq_some hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> simp
    have np : ∀ x a, VarEnv.lookup? [(2, .word .i64 9), (1, .word .i8 1), (0, .imm 3)] x ≠ some (.ptr a) :=
      fun x a e => by rcases lk x _ e with e | e | e <;> cases e
    have em : ∀ a o, Heap.lookup? { nextAddr := 0, cells := [] } a ≠ some o := fun _ _ e => by cases e
    have wf : HeapWF { nextAddr := 0, cells := [] } :=
      ⟨fun _ h => (nomatch h), List.nodup_nil, fun _ h => (nomatch h), fun a o e => absurd e (em a o)⟩
    refine ⟨⟨⟨wf, fun x a e => absurd e (np x a), fun _ h => (nomatch h), [], ⟨wf.1, wf.2.1, fun a => Nat.le_refl 0⟩,
      fun _ h => (nomatch h), fun p _ _ a e => absurd e (np _ a), fun p _ _ => np _, ?_⟩,
      fun a o e => absurd e (em a o), ?_, ?_⟩,
      wf, fun x a e => absurd e (np x a), fun _ h => (nomatch h), ?_, fun _ h => (nomatch h)⟩
    · intro p hp ht v e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> first | (cases e; trivial) | cases ht
    · intro x hx
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [VarEnv.lookup?, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact Option.some_ne_none _
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> first | trivial | rfl
  · exact .cases rfl rfl (.rcDec (h' := { nextAddr := 0, cells := [] }) rfl (by rw [heapRcDec]; first | rfl | simp [heapRcDecAux]) (.ret rfl rfl rfl))

end LeanNative.Proofs.Passes.InlOwn
