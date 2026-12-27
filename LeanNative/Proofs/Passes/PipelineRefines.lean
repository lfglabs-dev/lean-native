import LeanNative.Proofs.Par.ParCheck
import LeanNative.Proofs.Passes.ScalarJoinArgsProofs
import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.CopyForwardProofs
import LeanNative.Proofs.Passes.WordPeepholePass
import LeanNative.Proofs.Passes.PerceusUniqPass
import LeanNative.Proofs.Passes.NatCountdownSpecProofs
import LeanNative.Proofs.Passes.RangeSpecProofs
import LeanNative.Proofs.Passes.RangeSpecWitness
import LeanNative.Proofs.Passes.JoinCasesProofs
import LeanNative.Proofs.Passes.DropTokenProofs
import LeanNative.Proofs.Passes.CloseCasesProofs
import LeanNative.Proofs.Passes.StoreDropProofs

/-!
# End-to-end refinement of the fifteen-stage default pipeline

`optimizeModule` runs `InlineCases`, two copy/unbox rounds with fresh initialization folding, `JoinCases`
and scalar join factoring in the first, `DropToken`, `PerceusReuse`, `WordPeephole`,
guarded countdown specialization, range specialization, `CloseCases` and `StoreDrop`. The two specializations require the runtime contracts,
bound parameters, and objects in the parameters declared `.obj`, when they rewrite. The no-match
corollary needs none of these.
`ModRefines.optimizeModuleCore_refines_of_passes` needs all passes to be `PassSound` for one
common `WF`. That is false for `PerceusReuse` with `WF := True` (`perceus_not_passSound_anyOracle`).
So this file chains the stages directly, and every side condition is stated on the module that
stage actually receives:

* **`optimizeModule_refines`**: if
  1. the oracle is address-insensitive (`ExtRename`) and normalizing (`ExtNorm`),
  2. `InlineCases.runModule m` refines `m` under some admission `AdmI` (the single admitted stage,
     to be discharged by the InlineCases simulation), and
  3. the module that is fused, `SinkBoxDrop.runModule (tokens m)`, is
     `LocalUnique` (decidable, and implied by `FusionFree`), and
  4. the external oracle satisfies `ScalarSetter.SetterSpec`, `NatShimSpec` and `RangeShimSpec`, and
  5. the functions outside `m` keep to their C signatures (`ObjExt`): given objects they return an object
     where the signature says so, and they leave only objects in the object fields of the heap, and
  6. `DropToken` changes nothing, or the functions outside `m` leave cells alone that they cannot reach (`ExtFrame`), and
  7. `StoreDrop` changes nothing, or `lean_native_rt_ctor_set_dec` does what a store followed by `dec` does (`StoreDropSpec`),

  then `(optimizeModule m).1` refines `m` under `pipelineAdm AdmI`, `admitted` and `entryAdm`.
* **`optimizeModule_refines_of_inlineId`**: the no-countdown theorem when InlineCases is
  the identity on `m`, requiring only the unboxing admission.
* **`optimizeModule_refines_witness`**: non-vacuity on `pipeModule`, where the whole pipeline really fuses
  `dec x; alloc` into `reuse` (`optimizeModule_pipe_fuses`).
-/

namespace LeanNative.Proofs.Passes.PipelineRefines

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec admitted natCountdownSpec_passSound)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Passes.StoreDropProofs (StoreDropSpec storeDrop_modRefines)
open LeanNative.Proofs.Passes.DropTokenSim (ExtFrame dropToken_modRefines)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec entryAdm runModule_passSound idle runModule_idle)
open LeanNative.Analysis (RangePlan.plan)

/-- `ModRefines` is antitone in the admission: a smaller admission set gives a weaker claim. -/
theorem ModRefines.mono_adm {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module}
    (hA : ∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h)
    (hR : ModRefines ext A m m') : ModRefines ext A' m m' := by
  intro fn d hd
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd
  exact ⟨d', hd', hp, fun roots env h Q hAd hQ hE => hr roots env h Q (hA _ _ _ _ _ hAd) hQ hE⟩

/-- The pipeline admission: the InlineCases admission plus `unboxAdm`. -/
def pipelineAdm (AdmI : DeclAdmitted) : DeclAdmitted := fun fn ps roots env h =>
  AdmI fn ps roots env h ∧ UnboxSim.unboxAdm fn ps roots env h

theorem unboxAdm_perceusAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : UnboxSim.unboxAdm fn ps roots env h) : PerceusSim.perceusAdm fn ps roots env h :=
  ⟨hA.1, hA.2.1, hA.2.2.1⟩

theorem unboxAdm_wpAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : UnboxSim.unboxAdm fn ps roots env h) : WordPeepholePass.wpAdm fn ps roots env h :=
  ⟨hA.2.2.2.1, hA.2.2.2.2⟩

def copyUnbox (m : Module) := UnboxScalarTuple.runModule (CopyForward.runModule m)
def initializers (m : Module) := ScalarJoinArgs.factorModule (JoinCases.runModule (FoldScalarInit.runModule m))
def firstRound (m : Module) := UnboxScalarTuple.runModule (initializers (CopyForward.runModule m))
def twoRounds (m : Module) := copyUnbox (firstRound m)

/-- Oracles without a setter contract can still use the pipeline when the
    exact input to the initializer stages is unchanged by their composition. -/
def InitOK (ext : ExtOracle) (m : Module) : Prop :=
  ScalarSetter.SetterSpec ext ∨
    initializers (CopyForward.runModule m) = CopyForward.runModule m

theorem twoRounds_refines {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (m : Module) (hSet : InitOK ext m) :
    ModRefines ext UnboxSim.unboxAdm m (twoRounds m) := by
  have one (n : Module) : ModRefines ext UnboxSim.unboxAdm n (copyUnbox n) :=
    (CopyForwardProofs.copyForward_passSound ext _ n trivial).2.trans
      (UnboxSim.unbox_passSound hX hN _ trivial).2
  have fold : ModRefines ext UnboxSim.unboxAdm (CopyForward.runModule m)
      (initializers (CopyForward.runModule m)) := by
    rcases hSet with law | off
    · exact (FoldScalarInitProofs.foldScalarInit_passSound law _ _ trivial).2.trans
        ((JoinCasesSim.joinCases_modRefines ext _ _).trans (ScalarJoinArgsProofs.factor_passSound law _ _ trivial).2)
    · rw [off]; exact ModRefines.refl _ _ _
  have first : ModRefines ext UnboxSim.unboxAdm m (firstRound m) :=
    (CopyForwardProofs.copyForward_passSound ext _ m trivial).2.trans
      (fold.trans
        (UnboxSim.unbox_passSound hX hN _ trivial).2)
  exact first.trans (one (firstRound m))

/-- What `DropToken` leaves to the fusion. -/
def tokens (m : Module) := DropToken.runModule (twoRounds (InlineCases.runModule m))

/-- Code without a drop to move needs no law for `DropToken`. -/
def TokenOK (ext : ExtOracle) (m : Module) : Prop :=
  (∀ m, ExtFrame (progOf ext m)) ∨ DropToken.idle (twoRounds (InlineCases.runModule m)) = true

theorem tokens_refines {ext : ExtOracle} {m : Module} (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hT : TokenOK ext m) :
    ModRefines ext PerceusSim.perceusAdm (twoRounds (InlineCases.runModule m)) (tokens m) := by
  rcases hT with hF | off
  · exact dropToken_modRefines hX hF _
  · rw [tokens, DropToken.runModule_idle off]; exact ModRefines.refl _ _ _

def beforeCountdown (m : Module) := WordPeephole.runModule (PerceusReuse.runModule (tokens m))

/-- What `StoreDrop` receives. -/
def closed (m : Module) :=
  CloseCases.runModule (RangeSpec.runModule RangePlan.plan (NatCountdownSpec.runModule (beforeCountdown m)))

/-- Code without a store into an object field needs no law for `StoreDrop`. -/
def StoreOK (ext : ExtOracle) (m : Module) : Prop := StoreDropSpec ext ∨ StoreDrop.idle (closed m) = true

/-- Identify the actual input of each stage, ignoring receipts. -/
theorem optimizeModule_fst (m : Module) :
    (optimizeModule m).1 =
      StoreDrop.runModule (closed m) := by
  rw [← optimizeModuleCore_eq]
  simp only [optimizeModuleCore, defaultPasses, List.foldl_cons, List.foldl_nil, closed, beforeCountdown, tokens,
    twoRounds, copyUnbox, firstRound, initializers]

/-- No stage changes the signatures of the functions outside the module. -/
theorem beforeCountdown_externSigs (m : Module) : (beforeCountdown m).externSigs = m.externSigs := by
  have hJ (n : Module) : (JoinCases.runModule n).externSigs = n.externSigs := by
    unfold JoinCases.runModule JoinCases.runChecked; repeat (first | rfl | split)
  have hD (n : Module) : (DropToken.runModule n).externSigs = n.externSigs := by
    unfold DropToken.runModule DropToken.runChecked; repeat (first | rfl | split)
  have hC (n : Module) : (CopyForward.runModule n).externSigs = n.externSigs := rfl
  have hU (n : Module) : (UnboxScalarTuple.runModule n).externSigs = n.externSigs := rfl
  have hF (n : Module) : (FoldScalarInit.runModule n).externSigs = n.externSigs := rfl
  have hS (n : Module) : (ScalarJoinArgs.factorModule n).externSigs = n.externSigs := rfl
  have hP (n : Module) : (WordPeephole.runModule (PerceusReuse.runModule n)).externSigs = n.externSigs := rfl
  have hI (n : Module) : (InlineCases.runModule n).externSigs = n.externSigs := rfl
  rw [beforeCountdown, hP, tokens, hD, twoRounds, copyUnbox, hU, hC, firstRound, hU, initializers, hS, hJ, hF, hC, hI]

private theorem before_refines {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hInline : ModRefines ext AdmI m (InlineCases.runModule m))
    (hT : TokenOK ext m) (hLU : LocalUnique (SinkBoxDrop.runModule (tokens m))) :
    ModRefines ext (pipelineAdm AdmI) m (beforeCountdown m) := by
  have h1 := ModRefines.mono_adm (A' := pipelineAdm AdmI) (fun _ _ _ _ _ hA => hA.1) hInline
  have h2 := ModRefines.mono_adm (A' := pipelineAdm AdmI) (fun _ _ _ _ _ hA => hA.2)
    (twoRounds_refines hX hN (InlineCases.runModule m) (.inl hSet))
  have h3 := ModRefines.mono_adm (A' := pipelineAdm AdmI) (fun _ _ _ _ _ hA => unboxAdm_perceusAdm hA.2)
    ((tokens_refines hX hT).trans (perceusReuse_modRefines_of_localUnique hX _ hLU))
  have h4 := ModRefines.mono_adm (A' := pipelineAdm AdmI)
    (fun _ _ _ _ _ hA => unboxAdm_wpAdm hA.2)
    ((WordPeepholePass.wordPeephole_passSound hN
      (PerceusReuse.runModule (tokens m)) trivial).2)
  exact (h1.trans h2).trans (h3.trans h4)

/-- All fifteen stages refine the input under the shim laws, `ObjExt` and the entry admissions. -/
theorem optimizeModule_refines {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hInline : ModRefines ext AdmI m (InlineCases.runModule m))
    (hT : TokenOK ext m) (hLU : LocalUnique (SinkBoxDrop.runModule (tokens m))) (spec : NatShimSpec ext)
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) (hD : StoreOK ext m) :
    ModRefines ext (fun f ps r e h => pipelineAdm AdmI f ps r e h ∧ admitted f ps r e h ∧ entryAdm f ps r e h)
      m (optimizeModule m).1 := by
  rw [optimizeModule_fst]
  refine ModRefines.trans ?_ (storeDrop_modRefines _ _ hD)
  have count := natCountdownSpec_passSound spec (beforeCountdown m) (show ObjExt (beforeCountdown m).externSigs ext by
    rw [beforeCountdown_externSigs]; exact objects)
  exact (((ModRefines.mono_adm (fun _ _ _ _ _ ha => ha.1) (before_refines hX hN hSet hInline hT hLU)).trans
    (ModRefines.mono_adm (fun _ _ _ _ _ ha => ha.2.1) count.2)).trans
    (ModRefines.mono_adm (fun _ _ _ _ _ ha => ha.2.2) (runModule_passSound range _ _ count.1).2)).trans
    (CloseCasesProofs.closeCases_modRefines ext _ _)

theorem optimizeModule_refines_noCountdown {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hInline : ModRefines ext AdmI m (InlineCases.runModule m))
    (hT : TokenOK ext m) (hLU : LocalUnique (SinkBoxDrop.runModule (tokens m)))
    (off : NatCountdownSpec.enabled (beforeCountdown m) = false)
    (keep : idle RangePlan.plan (beforeCountdown m) = true) (hD : StoreOK ext m) :
    ModRefines ext (pipelineAdm AdmI) m (optimizeModule m).1 := by
  rw [optimizeModule_fst]
  refine ModRefines.trans ?_ (storeDrop_modRefines _ _ hD)
  rw [closed, NatCountdownSpec.runModule, off]
  simp only [Bool.false_eq_true, ↓reduceIte, runModule_idle keep]
  exact (before_refines hX hN hSet hInline hT hLU).trans (CloseCasesProofs.closeCases_modRefines ext _ _)

/-- When InlineCases leaves `m` unchanged, no InlineCases admission is needed. -/
theorem optimizeModule_refines_of_inlineId {ext : ExtOracle} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hId : InlineCases.runModule m = m) (hT : TokenOK ext m) (hLU : LocalUnique (SinkBoxDrop.runModule (tokens m)))
    (off : NatCountdownSpec.enabled (beforeCountdown m) = false)
    (keep : idle RangePlan.plan (beforeCountdown m) = true) (hD : StoreOK ext m) :
    ModRefines ext UnboxSim.unboxAdm m (optimizeModule m).1 := by
  have hR := optimizeModule_refines_noCountdown (AdmI := fun _ _ _ _ _ => True) hX hN hSet
    (by rw [hId]; exact ModRefines.refl _ _ _) hT hLU off keep hD
  exact ModRefines.mono_adm (fun _ _ _ _ _ hA => ⟨trivial, hA⟩) hR

/-- Witness module `f () := let x1 := 7; x0 := ctor0 [] [x1]; x3 := x0.scalar[8]; dec x0;
    x2 := ctor0 [] [x3]; ret x2`. The slot is read before the `dec`, so `UnboxScalarTuple` keeps it. -/
def pipeCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
    (.letOp 3 (.scalar .i64) (.projScalar 8 .i64) [0] (.rcDec 0 1 (.alloc 2 0 [] [(3, .i64)] (.ret 2)))))

def pipeModule : Module :=
  { moduleName := "pipe", decls := [{ name := "f", params := [], retTy := .obj, body := pipeCode }] }

theorem pipeModule_inlineId : InlineCases.runModule pipeModule = pipeModule := rfl

theorem pipeModule_unbox_localUnique : LocalUnique (SinkBoxDrop.runModule (tokens pipeModule)) := by
  decide

/-- The pipeline output on `pipeModule` really contains the fused `reuse`. -/
theorem optimizeModule_pipe_fuses : (optimizeModule pipeModule).1.decls.map (·.body) =
    [.letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
      (.letOp 3 (.scalar .i64) (.projScalar 8 .i64) [0] (.reuse 2 0 0 [] [(3, .i64)] (.ret 2))))] := by
  rw [← optimizeModuleCore_eq]; rfl

/-- **Non-vacuity**: the whole pipeline refines `pipeModule`, on which Perceus fuses. -/
theorem optimizeModule_refines_witness :
    ModRefines (fun _ _ _ _ => False) UnboxSim.unboxAdm pipeModule (optimizeModule pipeModule).1 :=
  optimizeModule_refines_of_inlineId PerceusSim.perceus_extRename_false (fun _ _ _ _ _ hF _ _ => hF)
    ScalarSetter.spec_none pipeModule_inlineId (.inr rfl) pipeModule_unbox_localUnique rfl rfl (.inl fun _ _ _ _ _ hF _ => hF)

open LeanNative.Transform.NatCountdownSpec LeanNative.Proofs.Passes.NatCountdownSpecProofs
open LeanNative.Transform.RangeSpec (ofNat sizes)

/-- What unboxing yields; any word would do for a value that is not immediate. -/
def tag : Val → Nat
  | .imm n => n
  | _ => 0

/-- Omit the mutant countermodel's address-sensitive pointer clause for heap renaming. -/
def model' : ExtOracle
  | "lean_native_rt_is_scalar", [v], h, q => q (.word .i8 (if small v then 1 else 0)) h
  | "lean_native_rt_unbox", [v], h, q => q (word (tag v)) h
  | "lean_native_rt_box", [.word .i64 w], h, q => q (.imm w.toNat) h
  | "lean_native_rt_nat_dec_eq", [.imm n,.imm b], h, q => q (.word .i8 (if n = b then 1 else 0)) h
  | "lean_native_rt_nat_sub", [.imm n,.imm b], h, q => q (.imm (n-b)) h
  | "lean_native_rt_nat_add", [.imm n,.imm b], h, q => q (.imm (n+b)) h
  | "lean_native_rt_nat_dec_lt", [.imm n,.imm b], h, q => q (.word .i8 (if n < b then 1 else 0)) h
  | "lean_native_rt_uint64_of_nat", [.imm n], h, q => q (word n) h
  | _, _, _, _ => False

theorem model'_spec : NatShimSpec model' := by constructor <;> intros <;> rfl

theorem model'_range : RangeShimSpec model' where
  test _ _ _ _ hq := hq
  unbox v _ := ⟨_, fun _ hv _ => by rw [hv]; rfl, fun _ hq => hq⟩
  box n hn h Q hq := by
    show Q (.imm (BitVec.ofNat 64 n).toNat) h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hq
  arith op n m _ _ _ h Q hc := by cases op <;> first | exact hc | exact False.elim hc
  cmp op n m _ _ h Q hc := by
    cases op
    · simpa [LeanNative.Analysis.RangeFacts.Cmp.eval] using (show Q (.word .i8 (if n < m then 1 else 0)) h from hc)
    · exact False.elim hc
    · simpa [LeanNative.Analysis.RangeFacts.Cmp.eval] using (show Q (.word .i8 (if n = m then 1 else 0)) h from hc)
  ofNat f s hf n _ h Q hc := by
    simp only [ofNat, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | (rw [AiPccJoinProofs.i64_clamp]; exact hc) | exact False.elim hc
  toNat f s hf v h Q hc := by
    simp only [RangeSpec.toNat, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact False.elim hc
  size f hi hf v h Q hc := by
    simp only [sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact False.elim hc

/-- The model keeps to the C signatures, so `ObjExt` can be met together with the shim laws. -/
theorem model'_objExt (sigs) : ObjExt sigs model' := by
  intro f s hs vs h Q _ hh he
  unfold model' at he
  split at he <;> first
    | exact he.elim
    | (cases hs; exact ⟨he, fun hb => (by first | rfl | exact absurd hb (by decide)), hh⟩)

private theorem small_rel {ρ : AMap} {v w : Val} (hr : ValRel ρ v w) : small w = small v := by
  cases v <;> simp only [ValRel] at hr
  · subst hr; rfl
  · subst hr; rfl
  · obtain ⟨b, _, rfl⟩ := hr; rfl
  · subst hr; rfl

private theorem tag_rel {ρ : AMap} {v w : Val} (hr : ValRel ρ v w) : tag w = tag v := by
  cases v <;> simp only [ValRel] at hr
  · subst hr; rfl
  · subst hr; rfl
  · obtain ⟨b, _, rfl⟩ := hr; rfl
  · subst hr; rfl

theorem model'_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf model' m) := by
  intro fn args args' hR hO ρ Q hc hH hV
  have keep : ∀ r, Q r hR → (∀ ρ', ValRel ρ' r r) → Lift n₀ ρ Q r hO :=
    fun r hq hv => ⟨ρ, aext_refl ρ, r, hR, hq, hv ρ, hH⟩
  simp only [progOf] at hc ⊢
  unfold model' at hc
  split at hc
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, and_true] at hV
      show Lift n₀ ρ Q (.word .i8 (if small w then 1 else 0)) hO
      rw [small_rel hV]
      exact keep _ hc (fun _ => rfl)
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, and_true] at hV
      show Lift n₀ ρ Q (word (tag w)) hO
      rw [tag_rel hV]
      exact keep _ hc (fun _ => rfl)
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; subst hV
      exact keep _ hc (fun _ => rfl)
  · match args', hV with
    | [w1, w2], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; obtain ⟨rfl, rfl⟩ := hV
      exact keep _ hc (fun _ => rfl)
  iterate 3
    · match args', hV with
      | [w1, w2], hV =>
        simp only [ValsRel, ValRel, and_true] at hV; obtain ⟨rfl, rfl⟩ := hV
        exact keep _ hc (fun _ => rfl)
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; subst hV
      exact keep _ hc (fun _ => rfl)
  · exact absurd hc id

private theorem i8bit (c : Prop) [Decidable c] : ValNorm (.word .i8 (if c then 1 else 0)) := by
  show ScalarTy.i8.clamp (if c then 1 else 0) = (if c then 1 else 0)
  split <;> decide

theorem model'_norm (m : Module) : ExtNorm (progOf model' m) := by
  intro fn args h Q hc _ hh
  simp only [progOf] at hc ⊢
  unfold model' at hc
  split at hc
  · exact ⟨hc, i8bit _, hh⟩
  · exact ⟨hc, AiPccJoinProofs.i64_clamp _, hh⟩
  · exact ⟨hc, trivial, hh⟩
  · exact ⟨hc, i8bit _, hh⟩
  · exact ⟨hc, trivial, hh⟩
  · exact ⟨hc, trivial, hh⟩
  · exact ⟨hc, i8bit _, hh⟩
  · exact ⟨hc, AiPccJoinProofs.i64_clamp _, hh⟩
  · exact absurd hc id

/-- No function of the model changes the heap or returns a pointer. -/
theorem model'_frame (m : Module) : ExtFrame (progOf model' m) := by
  intro fn args G h Q _ _ hH hc
  have keep : ∀ r, (∀ a, r ≠ .ptr a) → Q r (BlankCells.strip G h) →
      Q r (BlankCells.strip G h) ∧ BlankCells.Keep G h h ∧ h.nextAddr ≤ h.nextAddr ∧
        DropTokenSim.NoRef G r ∧ DropTokenSim.HeapNoRef G (BlankCells.strip G h) :=
    fun r hr hq => ⟨hq, BlankCells.keep_refl G h, Nat.le_refl _, fun a e => absurd e (hr a), hH⟩
  simp only [progOf] at hc ⊢
  unfold model' at hc
  split at hc <;> first
    | exact absurd hc id
    | exact keep _ (fun _ => Val.noConfusion) hc

theorem model'_setter : ScalarSetter.SetterSpec model' := by
  intro s fn h tag os pre post old off v Q hf _ _ hc
  cases s <;> cases hf <;> exact False.elim hc

theorem model'_store : StoreDropSpec model' := fun _ _ _ _ _ hF _ => False.elim hF

/-- The pipeline premises hold together on an input that reaches the guarded loop. -/
theorem joint_firing :
    ModRefines model'
      (fun f ps r e h => pipelineAdm (fun _ _ _ _ _ => True) f ps r e h ∧ admitted f ps r e h ∧ entryAdm f ps r e h)
      ref (optimizeModule ref).1 ∧
    (optimizeModule ref).1 = CloseCases.runModule (singleton (guarded (source exampleTail) inner)) := by
  refine ⟨optimizeModule_refines model'_rename model'_norm model'_setter ?_ (.inl model'_frame) ?_ model'_spec model'_range
    (model'_objExt _) (.inl model'_store), ?_⟩
  · have : InlineCases.runModule ref = ref := rfl
    rw [this]; exact ModRefines.refl _ _ _
  · decide
  · rw [← optimizeModuleCore_eq]; rfl

/-- `f i n acc := if i < n then f (i + 1) n (acc + 1) else acc`. -/
def counting : Module := RangeSpecWitness.alone RangeSpecWitness.count

/-- The same premises hold together on a loop that the range stage rewrites and the countdown stage does not. -/
theorem range_firing :
    ModRefines model'
      (fun f ps r e h => pipelineAdm (fun _ _ _ _ _ => True) f ps r e h ∧ admitted f ps r e h ∧ entryAdm f ps r e h)
      counting (optimizeModule counting).1 ∧
    NatCountdownSpec.enabled (beforeCountdown counting) = false ∧
    ((optimizeModule counting).1.decls.map (·.body) ==
      (CloseCases.runModule (NatCountdownSpec.runModule (beforeCountdown counting))).decls.map (·.body)) = false := by
  refine ⟨optimizeModule_refines model'_rename model'_norm model'_setter ?_ (.inl model'_frame) ?_ model'_spec model'_range
    (model'_objExt _) (.inl model'_store), ?_, ?_⟩
  · have : InlineCases.runModule counting = counting := by rfl
    rw [this]; exact ModRefines.refl _ _ _
  · decide
  · decide +kernel
  · rw [optimizeModule_fst]; decide +kernel

/-- A real setter, projection and drop, with no countdown or inlining. -/
def initModule : Module :=
  { moduleName := "init", decls := [{
    name := "read", params := [{ id := 0, ty := .scalar .i32 }],
    retTy := .scalar .i32, body :=
      .letLit 1 (.scalar .i32) (.word .i32 0) <|
      .alloc 2 3 [] [(1,.i32)] <|
      .letLit 3 (.scalar .i32) (.word .i32 0) <|
      .call 4 .unit "lean_native_rt_ctor_set_uint32" [2,3,0] <|
      .letOp 5 (.scalar .i32) (.projScalar 0 .i32) [2] <| .rcDec 2 1 (.ret 5) }] }

theorem init_firing :
    ModRefines ScalarSetter.model UnboxSim.unboxAdm initModule (optimizeModule initModule).1 ∧
    (optimizeModule initModule).1.decls.map (·.body) =
      [.letLit 1 (.scalar .i32) (.word .i32 0) <|
       .letLit 3 (.scalar .i32) (.word .i32 0) <| .letLit 4 .unit .unit (.ret 0)] := by
  refine ⟨optimizeModule_refines_of_inlineId ScalarSetter.model_extRename ScalarSetter.model_extNorm
    ScalarSetter.model_spec rfl (.inr rfl) ?_ rfl rfl (.inr rfl), ?_⟩
  · decide
  · rw [← optimizeModuleCore_eq]; rfl

/-- A literal dispatch with one direct tuple and one reverse-order initializer. -/
def joinModule : Module :=
  { moduleName := "join", decls := [{
    name := "choose", params := [{ id := 0, ty := .scalar .i8 },
      { id := 1, ty := .scalar .i64 }, { id := 2, ty := .scalar .i32 }],
    retTy := .scalar .i32, body :=
      .jp 1 [{ id := 3, ty := .obj }]
        (.letOp 4 (.scalar .i32) (.projScalar 8 .i32) [3] <| .rcDec 3 1 (.ret 4)) <|
      .cases 0 [
        .litAlt (.word .i8 0) (.alloc 5 0 [] [(1,.i64),(2,.i32)] (.jmp 1 [5])),
        .litAlt (.word .i8 1) <|
          .letLit 6 (.scalar .i64) (.word .i64 0) <|
          .letLit 7 (.scalar .i32) (.word .i32 0) <|
          .alloc 8 0 [] [(6,.i64),(7,.i32)] <|
          .letLit 9 (.scalar .i32) (.word .i32 8) <|
          .call 10 .unit "lean_native_rt_ctor_set_uint32" [8,9,2] <|
          .letLit 11 (.scalar .i32) (.word .i32 0) <|
          .call 12 .unit "lean_native_rt_ctor_set_uint64" [8,11,1] (.jmp 1 [8])] none }] }

theorem oneBody {bs : List Code} {c : Code}
    (h : (match bs with | [b] => b.exactEq c | _ => false) = true) : bs = [c] := by
  split at h
  · rw [Code.exactEq_sound _ _ h]
  · contradiction

theorem join_firing :
    ModRefines ScalarSetter.model UnboxSim.unboxAdm joinModule (optimizeModule joinModule).1 ∧
    (optimizeModule joinModule).1.decls.map (·.body) =
      [.jp 1 [{ id := 4, ty := .scalar .i32 }] (.ret 4) <|
        .cases 0 [.litAlt (.word .i8 0) (.jmp 1 [2])]
          (some <| .letLit 6 (.scalar .i64) (.word .i64 0) <|
            .letLit 7 (.scalar .i32) (.word .i32 0) <| .letLit 9 (.scalar .i32) (.word .i32 8) <|
            .letLit 10 .unit .unit <| .letLit 11 (.scalar .i32) (.word .i32 0) <|
            .letLit 12 .unit .unit (.jmp 1 [2]))] := by
  refine ⟨optimizeModule_refines_of_inlineId ScalarSetter.model_extRename ScalarSetter.model_extNorm
    ScalarSetter.model_spec rfl (.inr (by decide +kernel)) ?_ (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel)), ?_⟩
  · decide +kernel
  · rw [← optimizeModuleCore_eq]; exact oneBody (by decide +kernel)

end LeanNative.Proofs.Passes.PipelineRefines
