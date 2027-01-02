import LeanNative.Proofs.Passes.UnpackSim
import LeanNative.Proofs.Passes.UnpackExt

/-!
# The pass `UnpackLoops` keeps every result

`runModule_refines`: for **every** plan, `UnpackLoops.runModule plan m` refines `m`. The plan comes from an
untrusted search (`Analysis/UnpackPlan.lean`). A plan that does not fit is refused by `build`, and then the module
stays as it is.

What the theorem asks of the functions outside the module:

* `UnpackShims`: `lean_native_rt_ctor_set` stores an object in the named field of an object that nobody shares,
  `lean_native_rt_del_object` frees one object and does nothing else, `lean_native_rt_uint64_of_nat` gives the word of a
  small `Nat`, and `RangeShimSpec` for the test, the box and the operations on small `Nat`s;
* `ExtRenameOn A`, which the other stages need too: a function in `A` does not depend on addresses;
* `ObjExt`, which the last stages need too: these functions keep to their C signatures.
-/

namespace LeanNative.Proofs.Passes.UnpackLoopsPass

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackShapes LeanNative.Proofs.Passes.UnpackCalls
open LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.UnpackSim LeanNative.Proofs.Passes.UnpackExt
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObjTypes (ObjExt objAdm typed_run)

/-- A call of a function: the heap is sound, no address is out of range, and every parameter has a value. -/
def unpackAdm : DeclAdmitted := fun _ ps roots env h =>
  HeapWF h ∧ (∀ x a, env.lookup? x = some (.ptr a) → a < h.nextAddr) ∧ (∀ r ∈ roots, r < h.nextAddr) ∧
    ∀ x ∈ ps.map (·.id), ∃ v, env.lookup? x = some v

/-- `N` says which addresses a caller may hold; `ExtLocal` is only needed for these. -/
theorem build_refines_at {ext : ExtOracle} {N : Nat → Prop} (hset : RuntimeStep ext)
    (hloc : ∀ n₀, N n₀ → ExtLocal n₀ ext) {P : Plan} {m m' : Module} (hb : build P m = some m') :
    ModRefines ext (fun f ps r e h => unpackAdm f ps r e h ∧ N h.nextAddr) m m' := by
  have B := build_ok hb
  intro fn d hd
  refine ⟨newDecl P m d, B.old fn d hd, newDecl_params .., ?_⟩
  rintro roots env h Q ⟨⟨hW, henv, hroots, hps⟩, hN₀⟩ hQ hE
  have hs : SetterOK (progOf ext m') := ⟨hset, B.free⟩
  obtain ⟨hA, hB⟩ := sim (n₀ := h.nextAddr) (progR := progOf ext m) (progO := progOf ext m') B hs (hloc _ hN₀) rfl rfl rfl hE
  have H := Rel.init hW
  have hEv := envRel_init henv
  have hA' := hA _ h env [] H hEv trivial (B.clean d (List.mem_of_find?_eq_some hd))
  have hN : OmniEval (progOf ext m') env [] h (newDecl P m d).body
      (Post h.nextAddr (idBelow h.nextAddr) Q) := by
    unfold newDecl
    split
    · split
      · rename_i body n' he
        refine hB ⟨idBelow h.nextAddr, env, [], fun _ => 0, d.maxVar + 1⟩ _ [] h _ [] [] _ _ _ body n'
          (.start H) ?_ jsr_nil (kok_nil hs _ _) he
        intro x sv hx
        obtain ⟨rfl, p, hp, rfl⟩ := get_params hx
        obtain ⟨v, hv⟩ := hps p.id (List.mem_map_of_mem hp)
        obtain ⟨w, hw, hvw⟩ := envRel_lookup hEv (by simp) hv
        exact ⟨v, hv, Nat.lt_succ_of_le (param_le_maxVar hp), w, hw, hvw⟩
      · exact hA'
    · exact hA'
  refine OmniEval.mono hN ?_
  rintro w hO ⟨ρ', v, hR, -, hq, -, hv, H'⟩
  exact hQ v hR w hO (H'.obs hv hroots) hq

theorem build_externSigs {P : Plan} {m m' : Module} (hb : build P m = some m') : m'.externSigs = m.externSigs := by
  unfold build at hb
  repeat (split at hb; · cases hb)
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨ws, -, hb⟩ := hb
  cases hb; rfl

/-- **The pass is right for every plan**, for callers that hold only addresses in `N`. -/
theorem runModule_refines_at {ext : ExtOracle} {N : Nat → Prop} (hset : RuntimeStep (wide ext))
    (hloc : ∀ n₀, N n₀ → ExtLocal n₀ ext) (plan : Module → Plan) {m : Module} (objects : ObjExt m.externSigs ext) :
    ModRefines ext (fun f ps r e h => (unpackAdm f ps r e h ∧ N h.nextAddr) ∧ objAdm f ps r e h) m
      (runModule plan m) := by
  unfold runModule
  cases hb : build (plan m) m with
  | none => exact ModRefines.refl _ _ _
  | some m' =>
    dsimp only
    split
    · rename_i ty
      rw [Bool.and_eq_true, Bool.and_eq_true] at ty
      replace ty := ty.1
      intro fn d hd
      obtain ⟨d', hd', hp, hr⟩ := build_refines_at hset (fun n₀ hn => wide_local (hloc n₀ hn)) hb fn d hd
      refine ⟨d', hd', hp, fun roots env h Q hA hQ hE => ?_⟩
      have X := wide_objExt objects
      have run := hr roots env h Q hA.1 hQ (OmniEval.mono (typed_run (runs_rules _) ty.1 X.1
        (List.mem_of_find?_eq_some hd) (roots := roots) (f := fn) hA.2 hE) fun _ _ hq => hq.1)
      refine OmniEval.mono (typed_run (runs_rules _) ty.2 ?_ (List.mem_of_find?_eq_some hd') (roots := roots) (f := fn)
        (by rw [hp]; exact hA.2) run) fun _ _ hq => hq.1
      rw [build_externSigs hb]
      exact X.2
    · exact ModRefines.refl _ _ _

/-- **The pass is right for every plan and every module** that calls only functions with the laws. -/
theorem runModule_refines {A : String → Bool} {ext : ExtOracle} (hset : ObjSetterSpec ext) (hdel : ObjDeleteSpec ext)
    (hword : NatWordSpec ext) (range : RangeSpecRules.RangeShimSpec ext) (hA : ∀ fn ∈ reserved, A fn = true)
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (plan : Module → Plan) {m : Module}
    (hCalls : extCallsIn A m = true) (objects : ObjExt m.externSigs ext) :
    ModRefines ext (fun f ps r e h => unpackAdm f ps r e h ∧ objAdm f ps r e h) m (runModule plan m) :=
  modRefines_of_extOn hCalls fun fn d hd =>
    have ⟨d', h1, h2, h3⟩ := runModule_refines_at (N := fun _ => True) (wide_step hA ⟨hset, hdel, hword, range⟩)
      (fun n₀ _ => extLocal_extOn (hX n₀)) plan (objExt_extOn A objects) fn d hd
    ⟨d', h1, h2, fun roots env h Q ha => h3 roots env h Q ⟨⟨ha.1, trivial⟩, ha.2⟩⟩

/-- The pass changes no signature of a function outside the module. -/
theorem runModule_externSigs (plan : Module → Plan) (m : Module) : (runModule plan m).externSigs = m.externSigs := by
  unfold runModule
  cases hb : build (plan m) m with
  | none => rfl
  | some m' =>
    dsimp only
    split
    · exact build_externSigs hb
    · rfl

/-- A plan without workers and without functions to change leaves the module as it is. -/
theorem runModule_idle {plan : Module → Plan} {m : Module} (hw : (plan m).workers = [])
    (hd : (plan m).decls = []) : runModule plan m = m := by
  have h (m') (hb : build (plan m) m = some m') : m' = m := by
    unfold build at hb
    have hid : newDecl (plan m) m = id := by funext d; simp [newDecl, hd]
    simp only [hw, hid, List.mapM_nil, List.map_id] at hb
    split at hb
    · cases hb
    · split at hb
      · cases hb
      · split at hb
        · cases hb
        · simp [pure, Except.pure, Except.toOption] at hb; exact hb.symm
  unfold runModule
  split
  · split
    · exact h _ (by assumption)
    · rfl
  · rfl

end LeanNative.Proofs.Passes.UnpackLoopsPass
