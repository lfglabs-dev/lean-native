import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.PerceusUniqPass
import LeanNative.Proofs.Passes.PerceusHeapAliasReject
import LeanNative.Proofs.Passes.DeadPass
import LeanNative.Proofs.Passes.DagLandProofs

/-!
# Relation-Parametric Heterogeneous Pass Composition (`LeanNative.Proofs.Passes.PassContract`)

`ModRefines.PassSound ext Adm WF pass` requires one invariant `WF : Module → Prop` preserved from
input to output, one shared admission `Adm : DeclAdmitted`, and fixes the refinement relation to
`ModRefines`. That uniform shape cannot express:
1. passes that consume a module invariant without re-establishing it (`PerceusReuse.runModule`,
   which maps `(fun m => LocalUnique (SinkBoxDrop.runModule m)) → True`, while
   `perceus_not_passSound_anyOracle` refutes `WF := True`),
2. pipelines whose stages carry distinct call-configuration admissions (`AdmI`, `unboxAdm`,
   `perceusAdm`, `wpAdm`, `admitted`, `entryAdm`), intermediate decidable checks
   (`LocalUnique (SinkBoxDrop.runModule (twoRounds m))`), or oracle-scoping guards
   (`extCallsIn A m = true`),
3. composition across both `ModRefines` (`PipelineRefines`) and defined-result `ModRefinesUp`
   (`PipelineUp`), or
4. certified sub-cone e-graph passes (`DagLand.landDagModule`) composed with `LNIR0` module passes.

`RelPassContract R ext Adm PreWF PostWF pass` generalizes `PassSound` over any module refinement
preorder `R` satisfying `ModuleRelLaw R` (`ModRefines` and `ModRefinesUp`), distinct input/output
module invariants `PreWF`, `PostWF`, contravariant admission/precondition weakening, sequential
composition (`seq`, `seqSame`, `seqGuarded`, `seqGuardedSame`), and `extOn` oracle lifting
(`onExtOn`), while remaining definitionally equal to `PassSound` on the `ModRefines` diagonal.
-/

namespace LeanNative.Proofs.Passes

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.PerceusReuseReject
open LeanNative.Proofs.Passes.PerceusHeapAliasReject
open LeanNative.Proofs.Passes.DagLandProofs

/-- Algebraic laws of a whole-module refinement relation parameterized by `(ext, Adm)`:
    reflexivity, transitivity, contravariance in `Adm`, and `extOn` restriction elimination. -/
structure ModuleRelLaw (R : ExtOracle → DeclAdmitted → Module → Module → Prop) : Prop where
  refl : ∀ (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module), R ext Adm m m
  trans : ∀ {ext : ExtOracle} {Adm : DeclAdmitted} {m1 m2 m3 : Module},
    R ext Adm m1 m2 → R ext Adm m2 m3 → R ext Adm m1 m3
  mono_adm : ∀ {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module},
    (∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h) →
    R ext A m m' → R ext A' m m'
  of_extOn : ∀ {A : String → Bool} {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module},
    extCallsIn A m = true → R (extOn A ext) Adm m m' → R ext Adm m m'

/-- Relation-parametric heterogeneous module-pass contract (`PreWF → PostWF` under `R ext Adm`). -/
def RelPassContract (R : ExtOracle → DeclAdmitted → Module → Module → Prop)
    (ext : ExtOracle) (Adm : DeclAdmitted)
    (PreWF PostWF : Module → Prop) (pass : Module → Module) : Prop :=
  ∀ m, PreWF m → PostWF (pass m) ∧ R ext Adm m (pass m)

/-- `ModRefines` heterogeneous module-pass contract. -/
abbrev PassContract := RelPassContract ModRefines

/-- `ModRefinesUp` heterogeneous module-pass contract (for defined-result postconditions `ObsUp`). -/
abbrev PassContractUp := RelPassContract ModRefinesUp

namespace PassContract

/-- Pointwise conjunction of two declaration-level call-configuration admissions. -/
def conjAdm (A1 A2 : DeclAdmitted) : DeclAdmitted := fun fn ps roots env h =>
  A1 fn ps roots env h ∧ A2 fn ps roots env h

/-- `ModRefines` is contravariant in the call-configuration admission predicate. -/
theorem modRefines_mono_adm {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module}
    (hA : ∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h)
    (hR : ModRefines ext A m m') : ModRefines ext A' m m' := by
  intro fn d hd
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd
  exact ⟨d', hd', hp, fun roots env h Q hAd hQ hE => hr roots env h Q (hA _ _ _ _ _ hAd) hQ hE⟩

/-- `ModRefinesUp` is reflexive. -/
theorem modRefinesUp_refl (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefinesUp ext Adm m m :=
  ModRefines.up (ModRefines.refl ext Adm m)

/-- `ModRefines` satisfies `ModuleRelLaw`. -/
theorem modRefinesLaw : ModuleRelLaw ModRefines where
  refl := ModRefines.refl
  trans := ModRefines.trans
  mono_adm := modRefines_mono_adm
  of_extOn := modRefines_of_extOn

/-- `ModRefinesUp` satisfies `ModuleRelLaw`. -/
theorem modRefinesUpLaw : ModuleRelLaw ModRefinesUp where
  refl := modRefinesUp_refl
  trans := ModRefinesUp.trans
  mono_adm := ModRefinesUp.mono_adm
  of_extOn := modRefinesUp_of_extOn

/-! ## Generic `RelPassContract` Combinators -/

section Generic
variable {R : ExtOracle → DeclAdmitted → Module → Module → Prop}

/-- Identity contract for any `ModuleRelLaw`. -/
theorem rel_id (L : ModuleRelLaw R) (ext : ExtOracle) (Adm : DeclAdmitted) (WF : Module → Prop) :
    RelPassContract R ext Adm WF WF (fun m => m) :=
  fun m hm => ⟨hm, L.refl ext Adm m⟩

/-- Lift a pointwise refinement `R ext Adm m₀ (pass m₀)` into a `RelPassContract`. -/
theorem rel_ofPointwise {ext : ExtOracle} {Adm : DeclAdmitted} {pass : Module → Module}
    {m₀ : Module} (hR : R ext Adm m₀ (pass m₀)) :
    RelPassContract R ext Adm (fun m => m = m₀) (fun m => m = pass m₀) pass := by
  intro m hm
  subst hm
  exact ⟨rfl, hR⟩

/-- Variance: contravariant in `Adm` and `PreWF`, covariant in `PostWF`. -/
theorem rel_weaken (L : ModuleRelLaw R) {ext : ExtOracle} {Adm Adm' : DeclAdmitted}
    {Pre Pre' Post Post' : Module → Prop} {pass : Module → Module}
    (hAdm : ∀ fn ps roots env h, Adm' fn ps roots env h → Adm fn ps roots env h)
    (hPre : ∀ m, Pre' m → Pre m)
    (hPost : ∀ m, Post m → Post' m)
    (hc : RelPassContract R ext Adm Pre Post pass) :
    RelPassContract R ext Adm' Pre' Post' pass := by
  intro m hm
  obtain ⟨hpost, href⟩ := hc m (hPre m hm)
  exact ⟨hPost (pass m) hpost, L.mono_adm hAdm href⟩

/-- Specialize admission contravariantly while keeping `PreWF` and `PostWF`. -/
theorem rel_weakenAdm (L : ModuleRelLaw R) {ext : ExtOracle} {Adm Adm' : DeclAdmitted}
    {Pre Post : Module → Prop} {pass : Module → Module}
    (hAdm : ∀ fn ps roots env h, Adm' fn ps roots env h → Adm fn ps roots env h)
    (hc : RelPassContract R ext Adm Pre Post pass) :
    RelPassContract R ext Adm' Pre Post pass :=
  rel_weaken L hAdm (fun _ h => h) (fun _ h => h) hc

/-- Heterogeneous composition across distinct invariants (`W0 → W1 → W2`) and admissions (`conjAdm A1 A2`). -/
theorem rel_seq (L : ModuleRelLaw R) {ext : ExtOracle} {A1 A2 : DeclAdmitted}
    {W0 W1 W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : RelPassContract R ext A1 W0 W1 p1)
    (h2 : RelPassContract R ext A2 W1 W2 p2) :
    RelPassContract R ext (conjAdm A1 A2) W0 W2 (fun m => p2 (p1 m)) := by
  intro m hm0
  obtain ⟨hm1, hr1⟩ := h1 m hm0
  obtain ⟨hm2, hr2⟩ := h2 (p1 m) hm1
  exact ⟨hm2, L.trans
    (L.mono_adm (fun _ _ _ _ _ h => h.1) hr1)
    (L.mono_adm (fun _ _ _ _ _ h => h.2) hr2)⟩

/-- Same-admission sequential composition across heterogeneous invariants (`W0 → W1 → W2`). -/
theorem rel_seqSame (L : ModuleRelLaw R) {ext : ExtOracle} {Adm : DeclAdmitted}
    {W0 W1 W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : RelPassContract R ext Adm W0 W1 p1)
    (h2 : RelPassContract R ext Adm W1 W2 p2) :
    RelPassContract R ext Adm W0 W2 (fun m => p2 (p1 m)) :=
  rel_weakenAdm L (fun _ _ _ _ _ h => ⟨h, h⟩) (rel_seq L h1 h2)

/-- Guarded composition when `p2`'s input invariant `WMid` is verified directly on `p1 m`. -/
theorem rel_seqGuarded (L : ModuleRelLaw R) {ext : ExtOracle} {A1 A2 : DeclAdmitted}
    {W0 W1 WMid W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : RelPassContract R ext A1 W0 W1 p1)
    (h2 : RelPassContract R ext A2 WMid W2 p2) :
    RelPassContract R ext (conjAdm A1 A2) (fun m => W0 m ∧ WMid (p1 m)) W2 (fun m => p2 (p1 m)) := by
  intro m ⟨hm0, hmid⟩
  obtain ⟨_, hr1⟩ := h1 m hm0
  obtain ⟨hm2, hr2⟩ := h2 (p1 m) hmid
  exact ⟨hm2, L.trans
    (L.mono_adm (fun _ _ _ _ _ h => h.1) hr1)
    (L.mono_adm (fun _ _ _ _ _ h => h.2) hr2)⟩

/-- Same-admission variant of `rel_seqGuarded`. -/
theorem rel_seqGuardedSame (L : ModuleRelLaw R) {ext : ExtOracle} {Adm : DeclAdmitted}
    {W0 W1 WMid W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : RelPassContract R ext Adm W0 W1 p1)
    (h2 : RelPassContract R ext Adm WMid W2 p2) :
    RelPassContract R ext Adm (fun m => W0 m ∧ WMid (p1 m)) W2 (fun m => p2 (p1 m)) :=
  rel_weakenAdm L (fun _ _ _ _ _ h => ⟨h, h⟩) (rel_seqGuarded L h1 h2)

/-- Lift a contract proved on the restricted oracle `extOn A ext` to `ext` on modules satisfying
    the decidable call-footprint check `extCallsIn A m = true`. -/
theorem rel_onExtOn (L : ModuleRelLaw R) {A : String → Bool} {ext : ExtOracle} {Adm : DeclAdmitted}
    {Pre Post : Module → Prop} {pass : Module → Module}
    (hc : RelPassContract R (extOn A ext) Adm Pre Post pass) :
    RelPassContract R ext Adm (fun m => extCallsIn A m = true ∧ Pre m) Post pass := by
  intro m ⟨hCalls, hPre⟩
  obtain ⟨hPost, hR⟩ := hc m hPre
  exact ⟨hPost, L.of_extOn hCalls hR⟩

end Generic

/-! ## `ModRefines` Specializations & `ModRefinesUp` Bridge -/

/-- Diagonal equivalence: `PassSound` is `PassContract` when `PreWF` and `PostWF` coincide. -/
theorem iff_passSound (ext : ExtOracle) (Adm : DeclAdmitted) (WF : Module → Prop)
    (pass : Module → Module) :
    PassContract ext Adm WF WF pass ↔ PassSound ext Adm WF pass :=
  Iff.rfl

/-- Lift any `PassSound` theorem directly into a `PassContract`. -/
theorem ofPassSound {ext : ExtOracle} {Adm : DeclAdmitted} {WF : Module → Prop}
    {pass : Module → Module} (h : PassSound ext Adm WF pass) :
    PassContract ext Adm WF WF pass :=
  h

/-- Lift any `PassContract` (`ModRefines`) into a `PassContractUp` (`ModRefinesUp`). -/
theorem up {ext : ExtOracle} {Adm : DeclAdmitted} {Pre Post : Module → Prop}
    {pass : Module → Module} (hc : PassContract ext Adm Pre Post pass) :
    PassContractUp ext Adm Pre Post pass :=
  fun m hm => let ⟨hp, hr⟩ := hc m hm; ⟨hp, ModRefines.up hr⟩

/-- Identity `PassContract`. -/
theorem id_contract (ext : ExtOracle) (Adm : DeclAdmitted) (WF : Module → Prop) :
    PassContract ext Adm WF WF (fun m => m) :=
  rel_id modRefinesLaw ext Adm WF

/-- Lift a single-module refinement witness `ModRefines ext Adm m₀ (pass m₀)` into a `PassContract`. -/
theorem ofPointwise {ext : ExtOracle} {Adm : DeclAdmitted} {pass : Module → Module}
    {m₀ : Module} (hR : ModRefines ext Adm m₀ (pass m₀)) :
    PassContract ext Adm (fun m => m = m₀) (fun m => m = pass m₀) pass :=
  rel_ofPointwise hR

/-- Variance for `PassContract`. -/
theorem weaken {ext : ExtOracle} {Adm Adm' : DeclAdmitted}
    {Pre Pre' Post Post' : Module → Prop} {pass : Module → Module}
    (hAdm : ∀ fn ps roots env h, Adm' fn ps roots env h → Adm fn ps roots env h)
    (hPre : ∀ m, Pre' m → Pre m)
    (hPost : ∀ m, Post m → Post' m)
    (hc : PassContract ext Adm Pre Post pass) :
    PassContract ext Adm' Pre' Post' pass :=
  rel_weaken modRefinesLaw hAdm hPre hPost hc

/-- Contravariant admission weakening for `PassContract`. -/
theorem weakenAdm {ext : ExtOracle} {Adm Adm' : DeclAdmitted}
    {Pre Post : Module → Prop} {pass : Module → Module}
    (hAdm : ∀ fn ps roots env h, Adm' fn ps roots env h → Adm fn ps roots env h)
    (hc : PassContract ext Adm Pre Post pass) :
    PassContract ext Adm' Pre Post pass :=
  rel_weakenAdm modRefinesLaw hAdm hc

/-- Sequential composition for `PassContract`. -/
theorem seq {ext : ExtOracle} {A1 A2 : DeclAdmitted}
    {W0 W1 W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContract ext A1 W0 W1 p1)
    (h2 : PassContract ext A2 W1 W2 p2) :
    PassContract ext (conjAdm A1 A2) W0 W2 (fun m => p2 (p1 m)) :=
  rel_seq modRefinesLaw h1 h2

/-- Same-admission sequential composition for `PassContract`. -/
theorem seqSame {ext : ExtOracle} {Adm : DeclAdmitted}
    {W0 W1 W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContract ext Adm W0 W1 p1)
    (h2 : PassContract ext Adm W1 W2 p2) :
    PassContract ext Adm W0 W2 (fun m => p2 (p1 m)) :=
  rel_seqSame modRefinesLaw h1 h2

/-- Guarded composition for `PassContract`. -/
theorem seqGuarded {ext : ExtOracle} {A1 A2 : DeclAdmitted}
    {W0 W1 WMid W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContract ext A1 W0 W1 p1)
    (h2 : PassContract ext A2 WMid W2 p2) :
    PassContract ext (conjAdm A1 A2) (fun m => W0 m ∧ WMid (p1 m)) W2 (fun m => p2 (p1 m)) :=
  rel_seqGuarded modRefinesLaw h1 h2

/-- Same-admission guarded composition for `PassContract`. -/
theorem seqGuardedSame {ext : ExtOracle} {Adm : DeclAdmitted}
    {W0 W1 WMid W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContract ext Adm W0 W1 p1)
    (h2 : PassContract ext Adm WMid W2 p2) :
    PassContract ext Adm (fun m => W0 m ∧ WMid (p1 m)) W2 (fun m => p2 (p1 m)) :=
  rel_seqGuardedSame modRefinesLaw h1 h2

/-- `extOn` oracle lifting for `PassContract`. -/
theorem onExtOn {A : String → Bool} {ext : ExtOracle} {Adm : DeclAdmitted}
    {Pre Post : Module → Prop} {pass : Module → Module}
    (hc : PassContract (extOn A ext) Adm Pre Post pass) :
    PassContract ext Adm (fun m => extCallsIn A m = true ∧ Pre m) Post pass :=
  rel_onExtOn modRefinesLaw hc

/-! ## `ModRefinesUp` Specializations -/

theorem up_weaken {ext : ExtOracle} {Adm Adm' : DeclAdmitted}
    {Pre Pre' Post Post' : Module → Prop} {pass : Module → Module}
    (hAdm : ∀ fn ps roots env h, Adm' fn ps roots env h → Adm fn ps roots env h)
    (hPre : ∀ m, Pre' m → Pre m)
    (hPost : ∀ m, Post m → Post' m)
    (hc : PassContractUp ext Adm Pre Post pass) :
    PassContractUp ext Adm' Pre' Post' pass :=
  rel_weaken modRefinesUpLaw hAdm hPre hPost hc

theorem up_weakenAdm {ext : ExtOracle} {Adm Adm' : DeclAdmitted}
    {Pre Post : Module → Prop} {pass : Module → Module}
    (hAdm : ∀ fn ps roots env h, Adm' fn ps roots env h → Adm fn ps roots env h)
    (hc : PassContractUp ext Adm Pre Post pass) :
    PassContractUp ext Adm' Pre Post pass :=
  rel_weakenAdm modRefinesUpLaw hAdm hc

theorem up_seq {ext : ExtOracle} {A1 A2 : DeclAdmitted}
    {W0 W1 W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContractUp ext A1 W0 W1 p1)
    (h2 : PassContractUp ext A2 W1 W2 p2) :
    PassContractUp ext (conjAdm A1 A2) W0 W2 (fun m => p2 (p1 m)) :=
  rel_seq modRefinesUpLaw h1 h2

theorem up_seqSame {ext : ExtOracle} {Adm : DeclAdmitted}
    {W0 W1 W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContractUp ext Adm W0 W1 p1)
    (h2 : PassContractUp ext Adm W1 W2 p2) :
    PassContractUp ext Adm W0 W2 (fun m => p2 (p1 m)) :=
  rel_seqSame modRefinesUpLaw h1 h2

theorem up_onExtOn {A : String → Bool} {ext : ExtOracle} {Adm : DeclAdmitted}
    {Pre Post : Module → Prop} {pass : Module → Module}
    (hc : PassContractUp (extOn A ext) Adm Pre Post pass) :
    PassContractUp ext Adm (fun m => extCallsIn A m = true ∧ Pre m) Post pass :=
  rel_onExtOn modRefinesUpLaw hc

/-! ## Application 1: `PerceusReuse` (`LocalUnique`, `FusionFree`, and `ModRefinesUp`) -/

/-- `PerceusReuse.fuseModule` satisfies a heterogeneous `PassContract` from `LocalUnique` to `True`. -/
theorem perceus_fuse_localUnique_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) :
    PassContract ext perceusAdm LocalUnique (fun _ => True) PerceusReuse.fuseModule :=
  fun m hm => ⟨trivial, perceus_modRefines_of_localUnique hX m hm⟩

/-- `PerceusReuse.runModule` (`SinkBoxDrop` followed by `fuseModule`) satisfies a heterogeneous
    `PassContract` from `(fun m => LocalUnique (SinkBoxDrop.runModule m))` to `True`, even though
    `PassSound` fails on `True`. -/
theorem perceus_localUnique_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) :
    PassContract ext perceusAdm (fun m => LocalUnique (SinkBoxDrop.runModule m)) (fun _ => True)
      PerceusReuse.runModule :=
  fun m hm => ⟨trivial, perceusReuse_modRefines_of_localUnique hX m hm⟩

/-- `PerceusReuse.fuseModule` also satisfies a heterogeneous `PassContract` from `FusionFree` to `True`. -/
theorem perceus_fusionFree_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) :
    PassContract ext perceusAdm FusionFree (fun _ => True) PerceusReuse.fuseModule :=
  fun m hm => ⟨trivial, perceus_modRefines_of_fusionFree hX m hm⟩

/-- Under `ModRefinesUp`, `PerceusReuse.runModule` satisfies an unconditional `PassContractUp`
    (`True → True`) for every module once the oracle satisfies `ExtRename n₀` and `ExtDeadFrom n₀`. -/
theorem perceus_upFrom_contract {ext : ExtOracle} {n₀ : Nat}
    (hX : ∀ m, ExtRename n₀ (progOf ext m))
    (hXD : ∀ m, ExtDeadFrom n₀ (progOf ext m))
    (WF : Module → Prop := fun _ => True) :
    PassContractUp ext (startsFrom n₀ perceusAdm) WF (fun _ => True) PerceusReuse.runModule :=
  fun m _ => ⟨trivial, perceusReuse_modRefinesUpFrom hX hXD m⟩

/-- **Two-sided separation**: any input invariant `Pre` that admits `heapAliasModule` (including
    `Pre := fun _ => True` or `SlotUnread`) violates `PassContract` for every external oracle. -/
theorem perceus_not_contract_of_heapAlias (ext : ExtOracle) (Pre Post : Module → Prop)
    (hPre : Pre heapAliasModule) :
    ¬ PassContract ext strongAdm Pre Post PerceusReuse.runModule :=
  fun hc => perceus_not_modRefines_heapAlias ext (hc heapAliasModule hPre).2

/-! ## Application 2: `CongruenceDag` / `DagLand` Sub-Cone Landing (`PassContract` & `PassContractUp`) -/

/-- Bridge `DagLandProofs.landDagModule_refinesOn` into whole-module `ModRefines`. -/
theorem landDagModule_modRefines (producer : DagEmbed.Embedded → DagLand.Candidate)
    (skip : List String) (allowed : Bool) (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefines ext Adm m (DagLand.landDagModule producer skip allowed m) := by
  intro fn d hd
  exact landDagModule_refinesOn producer skip allowed m ext (Adm fn d.params) hd

/-- Certified e-graph DAG landing satisfies an unconditional `PassContract` for any oracle and
    any call-configuration admission, enabling direct composition with `LNIR0` module passes. -/
theorem landDagModule_contract (producer : DagEmbed.Embedded → DagLand.Candidate)
    (skip : List String) (allowed : Bool) (ext : ExtOracle) (Adm : DeclAdmitted)
    (WF : Module → Prop := fun _ => True) :
    PassContract ext Adm WF (fun _ => True) (DagLand.landDagModule producer skip allowed) :=
  fun m _ => ⟨trivial, landDagModule_modRefines producer skip allowed ext Adm m⟩

/-- Certified e-graph DAG landing also satisfies an unconditional `PassContractUp`. -/
theorem landDagModule_up_contract (producer : DagEmbed.Embedded → DagLand.Candidate)
    (skip : List String) (allowed : Bool) (ext : ExtOracle) (Adm : DeclAdmitted)
    (WF : Module → Prop := fun _ => True) :
    PassContractUp ext Adm WF (fun _ => True) (DagLand.landDagModule producer skip allowed) :=
  up (landDagModule_contract producer skip allowed ext Adm WF)

/-- Non-vacuous mutant rejection: replacing a returned literal violates `PassContract`. -/
theorem retLitMutant_not_contract :
    ¬ PassContract (fun _ _ _ _ => False) (fun _ _ _ _ _ => True)
      (fun m => m = retLitModule 1#64) (fun _ => True) (fun _ => retLitModule 2#64) :=
  fun hc => retLitMutant_not_modRefines (hc (retLitModule 1#64) rfl).2

end PassContract

end LeanNative.Proofs.Passes
