import LeanNative.Proofs.Passes.PerceusPass
import LeanNative.Proofs.Passes.ExtOn

/-!
# Refinement for specifications of defined results (`LeanNative.Proofs.Passes.ObsUp`)

`RefinesOn` transports each postcondition that respects `ObsEquiv`. Such a postcondition may also say
that a result is *undefined*: `denote h v = none` holds when `v` reaches a freed cell. Reuse can turn
an undefined result into a defined one, because the freed cell is written again. Counterexample #110
(`PerceusHeapAliasReject`) uses exactly this postcondition, and it breaks `ModRefines` for every
oracle.

`ObsLe roots v1 h1 v2 h2` is the order in which only that may happen: each value tree that exists in
the first state exists in the second and is the same, for the result and for each root. `ObsUp`
postconditions are closed under it, and `ModRefinesUp` is `ModRefines` for them.

* `ModRefines.up`, `ModRefinesUp.trans`: it composes with the refinements of the other passes;
* `obsUp_defined`: a postcondition `Q` that respects `ObsEquiv`, together with "the result and the
  roots have value trees", is `ObsUp`. So nothing is lost for a run after which the result
  and all roots have value trees (`ModRefinesUp.defined`). A freed root, a dangling pointer or a cycle has none.
-/

namespace LeanNative.Proofs.Passes.ObsUp

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ExtOn

/-- What `v` denotes in `h1`, `w` denotes in `h2`. -/
def TreeLe (h1 : Heap) (v : Val) (h2 : Heap) (w : Val) : Prop :=
  ∀ t, denote h1 v = some t → denote h2 w = some t

/-- The second state shows the caller all that the first one does. -/
def ObsLe (roots : List Addr) (v1 : Val) (h1 : Heap) (v2 : Val) (h2 : Heap) : Prop :=
  TreeLe h1 v1 h2 v2 ∧
    ∀ r ∈ roots, (h1.isLive r = true → h2.isLive r = true) ∧ TreeLe h1 (.ptr r) h2 (.ptr r)

/-- `Q` is kept when more becomes defined. -/
def ObsUp (roots : List Addr) (Q : Val → Heap → Prop) : Prop :=
  ∀ v1 h1 v2 h2, ObsLe roots v1 h1 v2 h2 → Q v1 h1 → Q v2 h2

theorem obsEquiv_iff {roots : List Addr} {v1 v2 : Val} {h1 h2 : Heap} :
    ObsEquiv roots v1 h1 v2 h2 ↔ denote h1 v1 = denote h2 v2 ∧
      ∀ r ∈ roots, h1.isLive r = h2.isLive r ∧ denote h1 (.ptr r) = denote h2 (.ptr r) := by
  simp [ObsEquiv, observe]

theorem ObsUp.closed {roots : List Addr} {Q : Val → Heap → Prop} (hQ : ObsUp roots Q) :
    ObsClosed roots Q := fun v1 h1 v2 h2 he => by
  obtain ⟨hv, hr⟩ := obsEquiv_iff.mp he
  exact hQ v1 h1 v2 h2 ⟨fun t ht => hv ▸ ht, fun r hm =>
    ⟨fun hl => (hr r hm).1 ▸ hl, fun t ht => (hr r hm).2 ▸ ht⟩⟩

/-- The result and all roots have value trees: the caller sees no freed root, dangling pointer or cycle. -/
def Defined (roots : List Addr) (v : Val) (h : Heap) : Prop :=
  (denote h v).isSome = true ∧ ∀ r ∈ roots, (denote h (.ptr r)).isSome = true

theorem live_of_denote {h : Heap} {r : Addr} (hd : (denote h (.ptr r)).isSome = true) :
    h.isLive r = true := by
  cases hl : h.isLive r with
  | true => rfl
  | false => rw [HeapRename.denote_dead hl] at hd; cases hd

theorem obsUp_defined {roots : List Addr} {Q : Val → Heap → Prop} (hQ : ObsClosed roots Q) :
    ObsUp roots fun v h => Q v h ∧ Defined roots v h := by
  have key : ∀ {h1 h2 : Heap} {v w : Val}, TreeLe h1 v h2 w → (denote h1 v).isSome = true →
      denote h1 v = denote h2 w := fun hle hd => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hd
    rw [ht, hle t ht]
  rintro v1 h1 v2 h2 ⟨hv, hr⟩ ⟨hq, hd, hdr⟩
  have hroots : ∀ r ∈ roots, denote h1 (.ptr r) = denote h2 (.ptr r) :=
    fun r hm => key (hr r hm).2 (hdr r hm)
  refine ⟨hQ v1 h1 v2 h2 (obsEquiv_iff.mpr ⟨key hv hd, fun r hm => ⟨?_, hroots r hm⟩⟩) hq,
    key hv hd ▸ hd, fun r hm => hroots r hm ▸ hdr r hm⟩
  rw [live_of_denote (hdr r hm), live_of_denote (hroots r hm ▸ hdr r hm)]

/-! ## Module refinement -/

/-- `ModRefines` for `ObsUp` postconditions. -/
def ModRefinesUp (ext : ExtOracle) (Adm : DeclAdmitted) (mRef mOpt : Module) : Prop :=
  ∀ fn d, mRef.decls.find? (·.name == fn) = some d →
    ∃ d', mOpt.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
      ∀ roots env h Q, Adm fn d.params roots env h → ObsUp roots Q →
        OmniEval (progOf ext mRef) env [] h d.body Q → OmniEval (progOf ext mOpt) env [] h d'.body Q

theorem ModRefines.up {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module}
    (hR : ModRefines ext Adm m m') : ModRefinesUp ext Adm m m' := fun fn d hd => by
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd
  exact ⟨d', hd', hp, fun roots env h Q hA hQ hE => hr roots env h Q hA hQ.closed hE⟩

theorem ModRefinesUp.trans {ext : ExtOracle} {Adm : DeclAdmitted} {m1 m2 m3 : Module}
    (h12 : ModRefinesUp ext Adm m1 m2) (h23 : ModRefinesUp ext Adm m2 m3) :
    ModRefinesUp ext Adm m1 m3 := by
  intro fn d hd
  obtain ⟨d2, hd2, hp2, hr12⟩ := h12 fn d hd
  obtain ⟨d3, hd3, hp3, hr23⟩ := h23 fn d2 hd2
  rw [hp2] at hr23
  exact ⟨d3, hd3, hp3.trans hp2, fun roots env h Q hA hQ hE =>
    hr23 roots env h Q hA hQ (hr12 roots env h Q hA hQ hE)⟩

theorem ModRefinesUp.mono_adm {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module}
    (hA : ∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h)
    (hR : ModRefinesUp ext A m m') : ModRefinesUp ext A' m m' := fun fn d hd => by
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd
  exact ⟨d', hd', hp, fun roots env h Q hAd hQ hE => hr roots env h Q (hA _ _ _ _ _ hAd) hQ hE⟩

theorem modRefinesUp_of_extOn {A : String → Bool} {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module}
    (hA : extCallsIn A m = true) (hR : ModRefinesUp (extOn A ext) Adm m m') : ModRefinesUp ext Adm m m' := by
  intro fn d hd
  obtain ⟨d', hd', hps, hr⟩ := hR fn d hd
  exact ⟨d', hd', hps, fun roots env h Q hAd hQ hE => omni_of_extOn
    (hr roots env h Q hAd hQ (omni_extOn hA hE (extCallsIn_mem hA (List.mem_of_find?_eq_some hd)) trivial))⟩

/-- For a run that ends with value trees for the result and the roots, every postcondition that
    respects `ObsEquiv` carries over, as in `ModRefines`. -/
theorem ModRefinesUp.defined {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module}
    (hR : ModRefinesUp ext Adm m m') {fn : String} {d : Decl}
    (hd : m.decls.find? (·.name == fn) = some d) :
    ∃ d', m'.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
      ∀ roots env h Q, Adm fn d.params roots env h → ObsClosed roots Q →
        OmniEval (progOf ext m) env [] h d.body (fun v h' => Q v h' ∧ Defined roots v h') →
        OmniEval (progOf ext m') env [] h d'.body (fun v h' => Q v h' ∧ Defined roots v h') := by
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd
  exact ⟨d', hd', hp, fun roots env h Q hA hQ hE => hr roots env h _ hA (obsUp_defined hQ) hE⟩

end LeanNative.Proofs.Passes.ObsUp
