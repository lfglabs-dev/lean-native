import LeanNative.Proofs.Passes.UnpackSim
import LeanNative.Proofs.Passes.RangeSpecProofs

/-!
# The pass `UnpackLoops` keeps every result

`runModule_refines`: for **every** plan, `UnpackLoops.runModule plan m` refines `m`. The plan comes from an
untrusted search (`Analysis/UnpackPlan.lean`). A plan that does not fit is refused by `build`, and then the module
stays as it is.

What the theorem asks of the functions outside the module:

* `ObjSetterSpec`: `lean_native_rt_ctor_set` stores its argument in the named field of an object that nobody shares;
* `ObjDeleterSpec`: `lean_native_rt_del_object` frees the cell of such an object and nothing else;
* `ExtLocal`: such a function sees only what its arguments reach.
-/

namespace LeanNative.Proofs.Passes.UnpackLoopsPass

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackShapes LeanNative.Proofs.Passes.UnpackCalls
open LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.UnpackSim

/-- A call of a function: the heap is sound, no address is out of range, and every parameter has a value. -/
def unpackAdm : DeclAdmitted := fun _ ps roots env h =>
  HeapWF h ∧ (∀ x a, env.lookup? x = some (.ptr a) → a < h.nextAddr) ∧ (∀ r ∈ roots, r < h.nextAddr) ∧
    ∀ x ∈ ps.map (·.id), ∃ v, env.lookup? x = some v

/-- `N` says which addresses a caller may hold; `ExtLocal` is only needed for these. -/
theorem build_refines_at {ext : ExtOracle} {N : Nat → Prop} (hset : ObjSetterSpec ext) (hdel : ObjDeleterSpec ext)
    (hloc : ∀ n₀, N n₀ → ExtLocal n₀ ext) {P : Plan} {m m' : Module} (hb : build P m = some m') :
    ModRefines ext (fun f ps r e h => unpackAdm f ps r e h ∧ N h.nextAddr) m m' := by
  have B := build_ok hb
  intro fn d hd
  refine ⟨newDecl P m d, B.old fn d hd, newDecl_params .., ?_⟩
  rintro roots env h Q ⟨⟨hW, henv, hroots, hps⟩, hN₀⟩ hQ hE
  have hs : SetterOK (progOf ext m') := ⟨hset, hdel, B.setter⟩
  obtain ⟨hA, hB⟩ := sim (n₀ := h.nextAddr) (progR := progOf ext m) (progO := progOf ext m') B hs (hloc _ hN₀) rfl rfl rfl hE
  have H := Rel.init hW
  have hEv := envRel_init henv
  have hF : Frozen (fun _ => none) (fun _ => false) h := by intro a o h; cases h
  have hA' := hA _ _ _ h env [] H hF hEv trivial (B.clean d (List.mem_of_find?_eq_some hd))
  have hN : OmniEval (progOf ext m') env [] h (newDecl P m d).body
      (Post h.nextAddr (fun _ => none) (idBelow h.nextAddr) Q) := by
    unfold newDecl
    split
    · split
      · rename_i body n' he
        refine hB _ ⟨idBelow h.nextAddr, env, [], fun _ => 0, d.maxVar + 1⟩ _ [] h _ [] [] _ _ body n'
          ⟨H, fun _ _ h => by simp [Cells.get] at h, fun _ _ _ _ _ h => by simp [Cells.get] at h,
            fun _ _ h => by simp [Cells.get] at h, fun _ _ _ _ _ _ _ _ _ _ h => by simp [Cells.get] at h, hF,
            fun _ _ _ _ _ h => by simp [Cells.get] at h⟩ ?_ jsr_nil (kok_nil hs _ _) he
        intro x sv hx
        obtain ⟨rfl, p, hp, rfl⟩ := get_params hx
        obtain ⟨v, hv⟩ := hps p.id (List.mem_map_of_mem hp)
        obtain ⟨w, hw, hvw⟩ := envRel_lookup hEv (by simp) hv
        exact ⟨v, hv, Nat.lt_succ_of_le (param_le_maxVar hp), w, hw, hvw⟩
      · exact hA'
    · exact hA'
  refine OmniEval.mono hN ?_
  rintro w hO ⟨ρ', G, v, hR, -, hq, -, hv, H', -⟩
  exact hQ v hR w hO (H'.obs hv hroots) hq

theorem build_refines {ext : ExtOracle} (hset : ObjSetterSpec ext) (hdel : ObjDeleterSpec ext)
    (hloc : ∀ n₀, ExtLocal n₀ ext) {P : Plan} {m m' : Module} (hb : build P m = some m') : ModRefines ext unpackAdm m m' :=
  fun fn d hd =>
    have ⟨d', h1, h2, h3⟩ := build_refines_at (N := fun _ => True) hset hdel (fun n _ => hloc n) hb fn d hd
    ⟨d', h1, h2, fun roots env h Q ha => h3 roots env h Q ⟨ha, trivial⟩⟩

/-- **The pass is right for every plan.** -/
theorem runModule_refines {ext : ExtOracle} (hset : ObjSetterSpec ext) (hdel : ObjDeleterSpec ext) (hloc : ∀ n₀, ExtLocal n₀ ext)
    (plan : Module → Plan) (m : Module) : ModRefines ext unpackAdm m (runModule plan m) := by
  unfold runModule
  cases hb : build (plan m) m with
  | none => exact ModRefines.refl _ _ _
  | some m' => exact build_refines hset hdel hloc hb

/-- The pass changes no signature of a function outside the module. -/
theorem runModule_externSigs (plan : Module → Plan) (m : Module) : (runModule plan m).externSigs = m.externSigs := by
  unfold runModule
  cases hb : build (plan m) m with
  | none => rfl
  | some m' =>
    unfold build at hb
    repeat (split at hb; · cases hb)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨ws, -, hb⟩ := hb
    cases hb; rfl

end LeanNative.Proofs.Passes.UnpackLoopsPass
