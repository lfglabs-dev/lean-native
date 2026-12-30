import LeanNative.Proofs.Passes.DeadPass
import LeanNative.Proofs.Passes.InlineForward
import LeanNative.Proofs.Passes.PipelineRefines

/-!
# The sixteen-stage default pipeline refines every module (`LeanNative.Proofs.Passes.PipelineUp`)

`optimizeModule_refinesUp` has no premise on inlining and none on the cells that Perceus reuses:

* The first two stages (`InlineGuard` followed by `CopyForward`) refine every module via
  `InlineForward.guardForward_modRefines`.
* Under `ArrayShimSpec` and `ExtRenameOn`, `UnboxScalarArray` and `BitpackArray` refine every module
  between the two copy/unbox rounds.
* Under `ExtDeadOn`, `PerceusReuse` refines every module in `ModRefinesUp` (`perceus_upFrom_contract`).
* All sixteen stages are composed declaratively through `PassContractUp` (`PassContract.up`,
  `up_seq`, `up_seqSame`, `up_weaken`, `up_weakenAdm`, `up_onExtOn`) with zero manual
  `ModRefinesUp.mono_adm` calls, and compose directly with `DagLand.landDagModule`
  (`optimizeThenLandDag_refinesUp`).
-/

namespace LeanNative.Proofs.Passes.PipelineUp

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes (PassContract PassContractUp)
open LeanNative.Proofs.Passes.PassContract
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.PipelineRefines
open LeanNative.Proofs.Passes.InlineForward (BoundIn guardForward_modRefines)
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec admitted)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Passes.ArrayShim (ArrayShimSpec)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec entryAdm)

/-- **The entry states of the pipeline theorem.** The parameters are bound and nothing else, those
    declared `.obj` hold objects, words are normalized, and the heap has no pointer to an address that
    was never allocated. -/
def startAdm : DeclAdmitted := fun fn ps roots env h =>
  BoundIn ps env ∧ UnboxSim.unboxAdm fn ps roots env h ∧ entryAdm fn ps roots env h

theorem startAdm_admitted {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv} {h : Heap}
    (hA : startAdm fn ps roots env h) : admitted fn ps roots env h := by
  refine ⟨?_, hA.2.2.2⟩
  rintro nId accId n a rfl
  obtain ⟨v, hv⟩ := hA.2.2.1 accId (by simp [NatCountdownSpec.paramsAt])
  simp [hv]

/-- **Checked**: the module calls only external functions named by `A`, on entry or after the first two stages. -/
def callsLawful (A : String → Bool) (m : Module) : Prop :=
  extCallsIn A m = true ∨ extCallsIn A (CopyForward.runModule (InlineGuard.runModule m)) = true

/-- `PassContractUp` for the first two stages (`InlineGuard ∘ CopyForward`) on every module. -/
theorem guardForward_up_contract {ext : ExtOracle} (N : Nat) (hN : ∀ m, ExtNorm (progOf ext m)) :
    PassContractUp ext (startsFrom N startAdm) (fun _ => True) (fun _ => True)
      (fun m => CopyForward.runModule (InlineGuard.runModule m)) :=
  up_weakenAdm (fun _ _ _ _ _ hA => ⟨hA.1.1, hA.1.2.1.2.2.2⟩)
    (up (fun m _ => ⟨trivial, guardForward_modRefines hN m⟩))

/-- `PassContractUp` for stages 3–14 (`CopyForward (InlineGuard m) ↦ beforeCountdown m`) under
    an oracle satisfying `ExtRename` and `ExtDeadFrom` from `N` onwards. -/
theorem postForward_upFrom_contract {ext : ExtOracle} {N : Nat}
    (hX : ∀ n₀, N ≤ n₀ → ∀ m, ExtRename n₀ (progOf ext m))
    (hXD : ∀ m, ExtDeadFrom N (progOf ext m))
    (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext) :
    PassContractUp ext (startsFrom N startAdm) (fun _ => True) (fun _ => True)
      (fun m => postPerceus (PerceusReuse.runModule (copyUnbox (arrayRep (UnboxScalarTuple.runModule (initializers m)))))) := by
  have h1 : PassContractUp ext (startsFrom N UnboxSim.unboxAdm)
      (fun m => (ScalarSetter.SetterSpec ext ∨ initializers m = m) ∧
        (ArrayShimSpec ext ∨ arrayRep (UnboxScalarTuple.runModule (initializers m)) =
          UnboxScalarTuple.runModule (initializers m)))
      (fun _ => True)
      (fun m => copyUnbox (arrayRep (UnboxScalarTuple.runModule (initializers m)))) :=
    up (forwarded_contractFrom hX hN)
  have h2 : PassContractUp ext (startsFrom N UnboxSim.unboxAdm) (fun _ => True) (fun _ => True)
      PerceusReuse.runModule :=
    up_weakenAdm (fun _ _ _ _ _ hA => ⟨unboxAdm_perceusAdm hA.1, hA.2⟩)
      (perceus_upFrom_contract (hX N (Nat.le_refl N)) hXD)
  have h3 : PassContractUp ext (startsFrom N UnboxSim.unboxAdm) (fun _ => True) (fun _ => True)
      postPerceus :=
    up_weakenAdm (fun _ _ _ _ _ hA => hA.1) (up (postPerceus_contract hN))
  exact up_weaken (fun _ _ _ _ _ hA => (⟨hA.1.2.1, hA.2⟩ : startsFrom N UnboxSim.unboxAdm _ _ _ _ _))
    (fun _ _ => ⟨.inl hSet, .inl hArr⟩) (fun _ h => h)
    (up_seqSame (up_seqSame h1 h2) h3)

/-- The first fourteen stages, for runs that start with all addresses below `N` allocated. -/
theorem beforeCountdown_refinesUpFrom {ext : ExtOracle} {m : Module} {A : String → Bool} {N : Nat}
    (hX : ExtRenameFrom A ext N) (hXD : ExtDeadOnFrom A ext N) (hCalls : callsLawful A m)
    (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext) :
    ModRefinesUp ext (startsFrom N startAdm) m (beforeCountdown m) := by
  have hRest := postForward_upFrom_contract
    (fun n₀ hn => extRename_extOn (hX n₀ hn))
    (extDeadFrom_extOn hXD)
    (extNorm_extOn A hN)
    (fun s fn h tag os pre post old off v Q hf hb ha hx =>
      hSet s fn h tag os pre post old off v Q hf hb ha hx.2)
    (ArrayShim.arrayShimSpec_extOn A hArr)
  unfold beforeCountdown twoRounds firstRound
  rcases hCalls with h | h
  · exact (up_onExtOn (up_seqSame (guardForward_up_contract N (extNorm_extOn A hN)) hRest)
      m ⟨h, trivial⟩).2
  · exact (rel_seqGuardedSame modRefinesUpLaw
      (guardForward_up_contract N hN)
      (up_onExtOn hRest)
      m ⟨trivial, h, trivial⟩).2

/-- **All sixteen stages refine every module, also one that calls functions which return a held object.** -/
theorem optimizeModule_refinesUpFrom {ext : ExtOracle} {m : Module} {A : String → Bool} {N : Nat}
    (hX : ExtRenameFrom A ext N) (hXD : ExtDeadOnFrom A ext N) (hCalls : callsLawful A m)
    (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) :
    ModRefinesUp ext (startsFrom N startAdm) m (optimizeModule m).1 := by
  rw [optimizeModule_fst]
  have hObj : ObjExt (beforeCountdown m).externSigs ext := by
    rw [beforeCountdown_externSigs]; exact objects
  exact (rel_seqGuardedSame modRefinesUpLaw
    (rel_ofPointwise (pass := beforeCountdown) (beforeCountdown_refinesUpFrom hX hXD hCalls hN hSet hArr))
    (up_weakenAdm (fun _ _ _ _ _ hA => hA.1.2.2)
      (up (afterCountdown_contract range)))
    m ⟨rfl, hObj⟩).2

theorem startsFrom_zero {Adm : DeclAdmitted} {ext : ExtOracle} {m m' : Module}
    (h : ModRefinesUp ext (startsFrom 0 Adm) m m') :
    ModRefinesUp ext Adm m m' :=
  (up_weakenAdm (fun _ _ _ _ _ hA => ⟨hA, Nat.zero_le _⟩)
    (rel_ofPointwise (pass := fun _ => m') h) m rfl).2

/-- The first fourteen stages. -/
theorem beforeCountdown_refinesUp {ext : ExtOracle} {m : Module} {A : String → Bool}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hXD : ExtDeadOn A ext) (hCalls : callsLawful A m)
    (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext) :
    ModRefinesUp ext startAdm m (beforeCountdown m) :=
  have ⟨hX, hXD⟩ := laws_from 0 hX hXD
  startsFrom_zero (beforeCountdown_refinesUpFrom hX hXD hCalls hN hSet hArr)

/-- **All sixteen stages refine every module.** This is `optimizeModule_refinesUpFrom` for `N = 0`. -/
theorem optimizeModule_refinesUp {ext : ExtOracle} {m : Module} {A : String → Bool}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hXD : ExtDeadOn A ext) (hCalls : callsLawful A m)
    (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) :
    ModRefinesUp ext startAdm m (optimizeModule m).1 :=
  have ⟨hX, hXD⟩ := laws_from 0 hX hXD
  startsFrom_zero (optimizeModule_refinesUpFrom hX hXD hCalls hN hSet hArr range objects)

/-- **Cross-subsystem composition (`PassContractUp` Application 4)**:
    composes the sixteen-stage `optimizeModule_refinesUp` theorem with `DagLand.landDagModule`. -/
theorem optimizeThenLandDag_refinesUp (producer : DagEmbed.Embedded → DagLand.Candidate)
    (skip : List String) (allowed : Bool)
    {ext : ExtOracle} {m : Module} {A : String → Bool}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hXD : ExtDeadOn A ext) (hCalls : callsLawful A m)
    (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) :
    ModRefinesUp ext startAdm m (DagLand.landDagModule producer skip allowed (optimizeModule m).1) :=
  (up_seqSame
    (rel_ofPointwise (pass := fun x => (optimizeModule x).1)
      (optimizeModule_refinesUp hX hXD hCalls hN hSet hArr range objects))
    (landDagModule_up_contract producer skip allowed ext _ _)
    m rfl).2

/-! ## Witness -/

theorem model'_dead (m : Module) : ExtDead (progOf model' m) := by
  intro fn args args' hR hO ρ Q hc H hV
  obtain ⟨r, hq, hr, hk⟩ := model'_rel hc hV
  exact hk hO _ ⟨ρ, aext_refl ρ, r, hR, hq, hr ρ, H⟩

/-- The law allows functions that write: the model of the scalar setters satisfies it. -/
theorem setter_dead (m : Module) : ExtDead (progOf ScalarSetter.model m) := by
  intro fn args args' hR hO ρ Q hc H hv
  obtain ⟨a, off, s, w, tag, os, pre, post, old, rfl, hs, hb, hal, hl, hQ⟩ := hc
  obtain ⟨b, hab, rfl⟩ : ∃ b, ρ a = some b ∧ args' = [.ptr b, .word .i32 off, .word s w] := by
    cases args' with
    | nil => cases hv
    | cons v vs =>
      obtain ⟨⟨b, hab, rfl⟩, ht⟩ := hv
      exact ⟨b, hab, congrArg _ (valsRel_noPtr (by simp [NoPtr]) ht)⟩
  obtain ⟨⟨rc, tg, objs, fs, _⟩, hl', hr⟩ := H.look a b _ hab hl
  simp only [ObjRel] at hr
  obtain ⟨rfl, rfl, rfl, hvs, rfl⟩ := hr
  refine ⟨b, off, s, w, tg, objs, pre, post, old, rfl, hs, by rw [valsRel_length hvs]; exact hb, hal, hl',
    ρ, aext_refl ρ, .unit, _, hQ, rfl, ?_⟩
  exact drel_write H hab (H.owns hab (by simp [Heap.isLive, hl])) (HeapObj.minRc_new) ⟨rfl, rfl, rfl, hvs, rfl⟩

/-- `f x p := let c := x.field[0]; inc c; dec x; let w := c.scalar[0]; dec c; let y := ctor0 [] [w];
    let v := p.scalar[0]; dec p; let q := ctor0 [] [v]; ctor1 [y, q]`. -/
def projCode : Code :=
  .letOp 2 .obj (.projObj 0) [0] <| .rcInc 2 1 <| .rcDec 0 1 <|
    .letOp 3 (.scalar .i64) (.projScalar 0 .i64) [2] <| .rcDec 2 1 <| .alloc 4 0 [] [(3, .i64)] <|
    .letOp 5 (.scalar .i64) (.projScalar 0 .i64) [1] <| .rcDec 1 1 <| .alloc 6 0 [] [(5, .i64)] <|
    .alloc 7 1 [4, 6] [] (.ret 7)

def projModule : Module :=
  { moduleName := "proj", decls := [{
    name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }], retTy := .obj,
    body := projCode }] }

/-- The pipeline reuses the cell read from the field of `x0`, and the cell of the parameter `x1`. -/
theorem projModule_reuses : (optimizeModule projModule).1.decls.map (·.body) =
    [.letOp 2 .obj (.projObj 0) [0] <| .rcInc 2 1 <| .rcDec 0 1 <|
      .letOp 3 (.scalar .i64) (.projScalar 0 .i64) [2] <| .reuse 4 2 0 [] [(3, .i64)] <|
      .letOp 5 (.scalar .i64) (.projScalar 0 .i64) [1] <| .reuse 6 1 0 [] [(5, .i64)] <|
      .alloc 7 1 [4, 6] [] (.ret 7)] := by
  rw [← optimizeModuleCore_eq]; exact oneBody (by decide +kernel)

/-- `LocalUnique` refuses the module, so `optimizeModule_refines` says nothing about it. -/
theorem projModule_not_localUnique :
    ¬ PerceusUniq.LocalUnique (SinkBoxDrop.runModule (twoRounds (InlineGuard.runModule projModule))) := by
  decide +kernel

/-- **Non-vacuity**: all premises hold together on a module that reuses cells from outside. -/
theorem projModule_refinesUp :
    ModRefinesUp model' startAdm projModule (optimizeModule projModule).1 :=
  optimizeModule_refinesUp (extRenameOn_all model'_rename) (extDeadOn_all model'_dead) (.inl (extCallsIn_all _))
    model'_norm model'_setter model'_array model'_range (model'_objExt _)

/-- `x0` is a cell whose field is the box of 5; `x1` is the box of 6. All counts are 1. -/
def projHeap : Heap :=
  { cells := [(0, { rc := 1, tag := 1, objs := [.ptr 1], scalars := [] }),
      (1, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 5)] }),
      (2, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 6)] })], nextAddr := 3 }

def projEnv : VarEnv := [(0, .ptr 0), (1, .ptr 2)]

/-- The result is a pair of the boxes of 5 and 6. -/
def projPost : Val → Heap → Prop := fun v h =>
  denote h v = some (.node 1 [.node 0 [] (layoutScalars [(.i64, 5)]), .node 0 [] (layoutScalars [(.i64, 6)])] [])

theorem projModule_ref : OmniEval (progOf model' projModule) projEnv [] projHeap projCode projPost := by
  refine .letOp rfl rfl (.rcInc rfl rfl ?_)
  refine .rcDec rfl (by
    simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell,
      projHeap]
    rfl) ?_
  iterate 2
    refine .letOp rfl rfl ?_
    refine .rcDec rfl (by
        simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell]
        rfl) ?_
    refine .alloc rfl rfl rfl ?_
  refine .alloc rfl rfl rfl ?_
  exact .ret rfl rfl (by
    simp [projPost, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.writeCell, ScalarTy.clamp]
    decide)

theorem projHeap_adm : UnboxSim.unboxAdm "f" [] [] projEnv projHeap := by
  refine ⟨⟨by unfold CellsPos; decide, by unfold KeysNodup; decide, fun a ha => ?_, fun a o ho b hb => ?_⟩,
    fun x a hx => ?_, by simp, ?_, ?_⟩
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    have := lookup_mem ho
    simp only [projHeap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  · have := lookup_mem ho
    simp only [projHeap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp at hb
    subst hb; decide
  · unfold VarEnv.lookup? at hx
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hx
    have := List.mem_of_find?_eq_some hp
    simp only [projEnv, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> cases he <;> decide
  · intro p hp
    simp only [projEnv, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> trivial
  · intro c hc v hv
    simp only [projHeap, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp at hv
    subst hv; trivial

/-- **The theorem used on a run**: the optimized code, which reuses two cells from outside, returns the
    pair that the reference returns. -/
theorem projModule_run : ∃ d', (optimizeModule projModule).1.decls.find? (·.name == "f") = some d' ∧
    OmniEval (progOf model' (optimizeModule projModule).1) projEnv [] projHeap d'.body projPost := by
  obtain ⟨d', hd', -, hr⟩ := projModule_refinesUp "f" _ rfl
  have hO : ObjTypes.objAdm "f" [{ id := 0, ty := .obj }, { id := 1, ty := .obj }] [] projEnv projHeap := by
    refine ⟨fun x hx => ?_, by unfold LeanNative.Proofs.Ingest.HeapConf; decide⟩
    replace hx : x ∈ [1, 0] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  refine ⟨d', hd', hr [] _ _ _ ⟨fun x v hx => ?_, projHeap_adm, fun x hx => ?_, hO⟩ (fun _ _ _ _ he hq => he.1 _ hq) projModule_ref⟩
  · obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp hx
    have he := List.find?_some hp
    have := List.mem_of_find?_eq_some hp
    simp only [projEnv, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp_all
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩

/-- `f := let x := 0; case x of 0 => x | _ => bad()`. -/
def foldModule : Module :=
  { moduleName := "fold", decls := [{
    name := "f", params := [], retTy := .obj,
    body := .letLit 0 .obj (.imm 0)
      (.cases 0 [.litAlt (.imm 0) (.ret 0)] (some (.call 1 .obj "bad" [] (.ret 1)))) }] }

/-- **A call that the first stages delete needs no law**: `foldModule` calls `bad` for which nothing is assumed, and
    `callsLawful` holds because the first stage folds the `cases`. -/
theorem foldModule_calls : extCallsIn (fun _ => false) foldModule = false ∧
    callsLawful (fun _ => false) foldModule := by
  exact ⟨by decide +kernel, .inr (by decide +kernel)⟩

end LeanNative.Proofs.Passes.PipelineUp
