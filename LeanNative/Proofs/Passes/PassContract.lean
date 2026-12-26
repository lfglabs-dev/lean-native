import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.PerceusUniqPass
import LeanNative.Proofs.Passes.PerceusHeapAliasReject
import LeanNative.Proofs.Passes.DagLandProofs

/-!
# Relational Heterogeneous Pass Composition (`LeanNative.Proofs.Passes.PassContract`)

`ModRefines.PassSound ext Adm WF pass` requires one invariant `WF : Module → Prop` preserved from
input to output and one admission `Adm : DeclAdmitted` shared across composed passes. That uniform
shape cannot express:
1. passes that consume a module invariant without re-establishing it (`PerceusReuse.runModule`,
   which maps `LocalUnique → True` and `FusionFree → True`, while `perceus_not_passSound_anyOracle`
   refutes `WF := True`),
2. pipelines whose stages carry distinct call-configuration admissions (`AdmI`, `unboxAdm`,
   `perceusAdm`, `wpAdm`, `admitted`) or intermediate decidable checks (`LocalUnique (p1 m)`), or
3. certified sub-cone e-graph passes (`DagLand.landDagModule`) composed with `LNIR0` module passes.

`PassContract ext Adm PreWF PostWF pass` generalizes `PassSound` to distinct input/output module
invariants `PreWF`, `PostWF` with contravariant admission/precondition weakening and sequential
composition (`seq`, `seqSame`, `seqGuarded`), while remaining definitionally equal to `PassSound`
on the diagonal (`PreWF = PostWF`).
-/

namespace LeanNative.Proofs.Passes

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.PerceusReuseReject
open LeanNative.Proofs.Passes.PerceusHeapAliasReject
open LeanNative.Proofs.Passes.DagLandProofs

/-- Relational module-pass contract with distinct input (`PreWF`) and output (`PostWF`) invariants. -/
def PassContract (ext : ExtOracle) (Adm : DeclAdmitted)
    (PreWF PostWF : Module → Prop) (pass : Module → Module) : Prop :=
  ∀ m, PreWF m → PostWF (pass m) ∧ ModRefines ext Adm m (pass m)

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

/-- Identity pass contract. -/
theorem id_contract (ext : ExtOracle) (Adm : DeclAdmitted) (WF : Module → Prop) :
    PassContract ext Adm WF WF (fun m => m) :=
  fun m hm => ⟨hm, ModRefines.refl ext Adm m⟩

/-- Lift a single-module refinement witness `ModRefines ext Adm m₀ (pass m₀)` into a contract. -/
theorem ofPointwise {ext : ExtOracle} {Adm : DeclAdmitted} {pass : Module → Module}
    {m₀ : Module} (hR : ModRefines ext Adm m₀ (pass m₀)) :
    PassContract ext Adm (fun m => m = m₀) (fun m => m = pass m₀) pass := by
  intro m hm
  subst hm
  exact ⟨rfl, hR⟩

/-- Variance: contravariant in `Adm` and `PreWF`, covariant in `PostWF`. -/
theorem weaken {ext : ExtOracle} {Adm Adm' : DeclAdmitted}
    {Pre Pre' Post Post' : Module → Prop} {pass : Module → Module}
    (hAdm : ∀ fn ps roots env h, Adm' fn ps roots env h → Adm fn ps roots env h)
    (hPre : ∀ m, Pre' m → Pre m)
    (hPost : ∀ m, Post m → Post' m)
    (hc : PassContract ext Adm Pre Post pass) :
    PassContract ext Adm' Pre' Post' pass := by
  intro m hm
  obtain ⟨hpost, href⟩ := hc m (hPre m hm)
  exact ⟨hPost (pass m) hpost, modRefines_mono_adm hAdm href⟩

/-- Specialize admission contravariantly while keeping `PreWF` and `PostWF`. -/
theorem weakenAdm {ext : ExtOracle} {Adm Adm' : DeclAdmitted}
    {Pre Post : Module → Prop} {pass : Module → Module}
    (hAdm : ∀ fn ps roots env h, Adm' fn ps roots env h → Adm fn ps roots env h)
    (hc : PassContract ext Adm Pre Post pass) :
    PassContract ext Adm' Pre Post pass :=
  weaken hAdm (fun _ h => h) (fun _ h => h) hc

/-- Heterogeneous composition across both distinct invariants (`W0 → W1 → W2`) and distinct
    admissions (`conjAdm A1 A2`). -/
theorem seq {ext : ExtOracle} {A1 A2 : DeclAdmitted}
    {W0 W1 W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContract ext A1 W0 W1 p1)
    (h2 : PassContract ext A2 W1 W2 p2) :
    PassContract ext (conjAdm A1 A2) W0 W2 (fun m => p2 (p1 m)) := by
  intro m hm0
  obtain ⟨hm1, hr1⟩ := h1 m hm0
  obtain ⟨hm2, hr2⟩ := h2 (p1 m) hm1
  have s1 : ModRefines ext (conjAdm A1 A2) m (p1 m) :=
    modRefines_mono_adm (fun _ _ _ _ _ h => h.1) hr1
  have s2 : ModRefines ext (conjAdm A1 A2) (p1 m) (p2 (p1 m)) :=
    modRefines_mono_adm (fun _ _ _ _ _ h => h.2) hr2
  exact ⟨hm2, ModRefines.trans s1 s2⟩

/-- Same-admission sequential composition across heterogeneous invariants (`W0 → W1 → W2`). -/
theorem seqSame {ext : ExtOracle} {Adm : DeclAdmitted}
    {W0 W1 W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContract ext Adm W0 W1 p1)
    (h2 : PassContract ext Adm W1 W2 p2) :
    PassContract ext Adm W0 W2 (fun m => p2 (p1 m)) :=
  weakenAdm (fun _ _ _ _ _ h => ⟨h, h⟩) (seq h1 h2)

/-- Compose `p1` with `p2` when `p2`'s input invariant `WMid` is verified directly on `p1 m`
    (such as decidable `LocalUnique (twoRounds m)` before `PerceusReuse`). -/
theorem seqGuarded {ext : ExtOracle} {A1 A2 : DeclAdmitted}
    {W0 W1 WMid W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContract ext A1 W0 W1 p1)
    (h2 : PassContract ext A2 WMid W2 p2) :
    PassContract ext (conjAdm A1 A2) (fun m => W0 m ∧ WMid (p1 m)) W2 (fun m => p2 (p1 m)) := by
  intro m ⟨hm0, hmid⟩
  obtain ⟨_, hr1⟩ := h1 m hm0
  obtain ⟨hm2, hr2⟩ := h2 (p1 m) hmid
  have s1 : ModRefines ext (conjAdm A1 A2) m (p1 m) :=
    modRefines_mono_adm (fun _ _ _ _ _ h => h.1) hr1
  have s2 : ModRefines ext (conjAdm A1 A2) (p1 m) (p2 (p1 m)) :=
    modRefines_mono_adm (fun _ _ _ _ _ h => h.2) hr2
  exact ⟨hm2, ModRefines.trans s1 s2⟩

/-- Same-admission variant of `seqGuarded`. -/
theorem seqGuardedSame {ext : ExtOracle} {Adm : DeclAdmitted}
    {W0 W1 WMid W2 : Module → Prop} {p1 p2 : Module → Module}
    (h1 : PassContract ext Adm W0 W1 p1)
    (h2 : PassContract ext Adm WMid W2 p2) :
    PassContract ext Adm (fun m => W0 m ∧ WMid (p1 m)) W2 (fun m => p2 (p1 m)) :=
  weakenAdm (fun _ _ _ _ _ h => ⟨h, h⟩) (seqGuarded h1 h2)

/-! ## Application 1: `PerceusReuse` (`LocalUnique → True` and `FusionFree → True`) -/

/-- `PerceusReuse.runModule` satisfies a heterogeneous `PassContract` from `LocalUnique` to `True`
    (including `rcDec; alloc ↦ reuse` slot fusion), even though `PassSound` fails on `True`. -/
theorem perceus_localUnique_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) :
    PassContract ext perceusAdm LocalUnique (fun _ => True) PerceusReuse.runModule :=
  fun m hm => ⟨trivial, perceus_modRefines_of_localUnique hX m hm⟩

/-- `PerceusReuse.runModule` also satisfies a heterogeneous `PassContract` from `FusionFree` to `True`. -/
theorem perceus_fusionFree_contract {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) :
    PassContract ext perceusAdm FusionFree (fun _ => True) PerceusReuse.runModule :=
  fun m hm => ⟨trivial, perceus_modRefines_of_fusionFree hX m hm⟩

/-- **Two-sided separation**: any input invariant `Pre` that admits `heapAliasModule` (including
    `Pre := fun _ => True` or `SlotUnread`) violates `PassContract` for every external oracle. -/
theorem perceus_not_contract_of_heapAlias (ext : ExtOracle) (Pre Post : Module → Prop)
    (hPre : Pre heapAliasModule) :
    ¬ PassContract ext strongAdm Pre Post PerceusReuse.runModule :=
  fun hc => perceus_not_modRefines_heapAlias ext (hc heapAliasModule hPre).2

/-! ## Application 2: `CongruenceDag` / `DagLand` Sub-Cone Landing as a Composable `PassContract` -/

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

/-- Non-vacuous mutant rejection: replacing a returned literal violates `PassContract`. -/
theorem retLitMutant_not_contract :
    ¬ PassContract (fun _ _ _ _ => False) (fun _ _ _ _ _ => True)
      (fun m => m = retLitModule 1#64) (fun _ => True) (fun _ => retLitModule 2#64) :=
  fun hc => retLitMutant_not_modRefines (hc (retLitModule 1#64) rfl).2

end PassContract

end LeanNative.Proofs.Passes
