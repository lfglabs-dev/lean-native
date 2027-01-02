import LeanNative.Proofs.Passes.PipelineUp
import LeanNative.Proofs.Passes.UnpackLoopsPass

/-!
# The build pipeline with the stage that unpacks loops

`optimizeAll_refinesUp` covers what a build runs: `UnpackLoops` and then the stages of `optimizeModule`. Its premises
are those of `optimizeModule_refinesUp` and `UnpackLawful`, which asks for nothing where the stage leaves the module as
it is. Then: one oracle that meets all premises together, and a loop that the new stage changes.
-/

namespace LeanNative.Proofs.Passes.UnpackLoopsPass

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.PipelineRefines LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.UnpackExt LeanNative.Proofs.Passes.ExtOn LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.DeadRel LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.ObjTypes (ObjExt objAdm)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec)
open LeanNative.Proofs.Passes.ArrayShim (ArrayShimSpec)

/-- What the stage `unpackLoops` asks for: nothing when it leaves `m` as it is. Otherwise the contracts of the
    runtime's functions that the new code calls or saves, that these are in `A`, and the check that `m` calls only functions
    in `A`. -/
def UnpackLawful (A : String → Bool) (ext : ExtOracle) (m : Module) : Prop :=
  unpackLoops m = m ∨ (UnpackShims ext ∧ (∀ fn ∈ reserved, A fn = true) ∧ extCallsIn A m = true)

theorem unpackLoops_externSigs (m : Module) : (unpackLoops m).externSigs = m.externSigs := runModule_externSigs _ m

/-- The stage `unpackLoops`, for callers that hold only addresses from `N` upwards. -/
theorem unpackLoops_refinesUpFrom {ext : ExtOracle} {m : Module} {A : String → Bool} {N : Nat}
    (hX : ExtRenameFrom A ext N) (hU : UnpackLawful A ext m) (objects : ObjExt m.externSigs ext) :
    ModRefinesUp ext (startsFrom N startAdm) m (unpackLoops m) := by
  rcases hU with h | ⟨hs, hA, hCalls⟩
  · rw [h]; exact ModRefines.up (ModRefines.refl _ _ _)
  · refine ModRefinesUp.mono_adm (fun _ _ _ _ _ ha => ?_) (ModRefines.up (modRefines_of_extOn hCalls
      (runModule_refines_at (N := (N ≤ ·)) (wide_step hA hs) (fun n₀ hn => extLocal_extOn (hX n₀ hn))
        (Analysis.UnpackPlan.plan optimizeModuleCore) (objExt_extOn A objects))))
    exact ⟨⟨⟨ha.1.2.1.1, ha.1.2.1.2.1, ha.1.2.1.2.2.1, ha.1.2.2.1⟩, ha.2⟩, ha.1.2.2.2⟩

/-- **What a build runs refines what ingestion made**, for callers that hold only addresses from `N` upwards.

    * `hU`: the premise of the new stage. The others are those of `optimizeModule_refinesUpFrom`.
    * `hCalls` is about the module that the new stage returns. -/
theorem optimizeAll_refinesUpFrom {ext : ExtOracle} {m : Module} {A : String → Bool} {N : Nat}
    (hX : ExtRenameFrom A ext N) (hXD : ExtDeadOnFrom A ext N) (hU : UnpackLawful A ext m)
    (hCalls : callsLawful A (unpackLoops m)) (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) :
    ModRefinesUp ext (startsFrom N startAdm) m (optimizeAll m) := by
  have h := optimizeModule_refinesUpFrom hX hXD hCalls hN hSet hArr range (by rw [unpackLoops_externSigs]; exact objects)
  rw [← optimizeModuleCore_eq] at h
  exact (unpackLoops_refinesUpFrom hX hU objects).trans h

/-- **What a build runs refines what ingestion made.** This is `optimizeAll_refinesUpFrom` for `N = 0`. -/
theorem optimizeAll_refinesUp {ext : ExtOracle} {m : Module} {A : String → Bool}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hXD : ExtDeadOn A ext) (hU : UnpackLawful A ext m)
    (hCalls : callsLawful A (unpackLoops m)) (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext)
    (hArr : ArrayShimSpec ext)
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) :
    ModRefinesUp ext startAdm m (optimizeAll m) :=
  have ⟨hX, hXD⟩ := laws_from 0 hX hXD
  startsFrom_zero (optimizeAll_refinesUpFrom hX hXD hU hCalls hN hSet hArr range objects)

/-! ## One oracle for all premises -/

/-- `lean_native_rt_ctor_set` on an object that nobody shares, and the shims of `model'`. -/
def model2 : ExtOracle := fun fn args h Q =>
  if fn = setter then ∃ a w v o, args = [.ptr a, .word .i32 w, v] ∧ h.lookup? a = some o ∧ o.rc = 1 ∧
    w.toNat < o.objs.length ∧ Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v })
  else model' fn args h Q

theorem model2_off {fn : String} (h : fn ≠ setter) : model2 fn = model' fn := by
  funext args hp Q; simp only [model2, h, ↓reduceIte]

theorem model2_store : ObjSetterSpec model2 := by
  intro a w v h o Q hl hr hi _ _ _
  simp only [model2, ↓reduceIte]
  constructor
  · rintro ⟨a', w', v', o', he, hl', -, -, hq⟩
    simp only [List.cons.injEq, Val.ptr.injEq, Val.word.injEq, true_and, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hl] at hl'; cases hl'; exact hq
  · exact fun hq => ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩

theorem model2_range : RangeShimSpec model2 where
  test v := by rw [model2_off (by decide)]; exact model'_range.test v
  unbox v := by rw [model2_off (by decide)]; exact model'_range.unbox v
  box := by rw [model2_off (by decide)]; exact model'_range.box
  arith op := by rw [model2_off (by cases op <;> decide)]; exact model'_range.arith op
  cmp op := by rw [model2_off (by cases op <;> decide)]; exact model'_range.cmp op
  ofNat f s hf := by
    have : f ≠ setter := by rintro rfl; revert hf; cases s <;> decide
    rw [model2_off this]; exact model'_range.ofNat f s hf
  toNat f s hf := by
    have : f ≠ setter := by rintro rfl; revert hf; cases s <;> decide
    rw [model2_off this]; exact model'_range.toNat f s hf
  size f hi hf := by
    have : f ≠ setter := by
      rintro rfl
      simp only [RangeSpec.sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
      rcases hf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    rw [model2_off this]; exact model'_range.size f hi hf

/-- No run of `model2` frees an object by name, so what such a call did is not in question. -/
theorem model2_shims : UnpackShims model2 where
  store := model2_store
  delete a h o Q _ _ hc := by rw [model2_off (by decide)] at hc; exact hc.elim
  word _ _ h Q hq := by rw [model2_off (by decide)]; exact hq
  range := model2_range

theorem model2_setter : ScalarSetter.SetterSpec model2 := by
  intro s fn h tag os pre post old off v Q hf
  rw [model2_off (by rintro rfl; revert hf; cases s <;> decide)]
  exact model'_setter s fn h tag os pre post old off v Q hf

theorem model2_array : ArrayShimSpec model2 where
  mkEmpty cap h Q hc := by
    rw [model2_off (by decide)] at hc ⊢; exact model'_array.mkEmpty cap h Q hc
  mkArray len n h Q hc := by
    rw [model2_off (by decide)] at hc ⊢; exact model'_array.mkArray len n h Q hc
  pushImm a elems n h Q hl ha hc := by
    rw [model2_off (by decide)] at hc ⊢; exact model'_array.pushImm a elems n h Q hl ha hc
  fgetImm fn a rc elems {_} idx v h Q hfn hl he hc := by
    have hne : fn ≠ setter := by rcases hfn with rfl | rfl <;> decide
    rw [model2_off hne] at hc; exact model'_array.fgetImm fn a rc elems idx v h Q hfn hl he hc
  ugetImm fn a rc elems {_} idxVal h Q hfn hl ha hc := by
    have hne : fn ≠ setter := by rcases hfn with rfl | rfl <;> decide
    rw [model2_off hne] at hc; exact model'_array.ugetImm fn a rc elems idxVal h Q hfn hl ha hc
  fsetPost arrVal idx n h Q hc := by
    rw [model2_off (by decide)] at hc ⊢; exact model'_array.fsetPost arrVal idx n h Q hc
  fsetReplaceImm a e1 e2 j o1 o2 n2 h1 h2 Q hl1 hl2 hlen he1 he2 hc := by
    simp only [model2_off (fn := "lean_native_rt_array_fset") (by decide)] at hc ⊢
    exact model'_array.fsetReplaceImm a e1 e2 j o1 o2 n2 h1 h2 Q hl1 hl2 hlen he1 he2 hc
  usetExclImm a elems idxVal n h Q hl ha hc := by
    rw [model2_off (by decide)] at hc; exact model'_array.usetExclImm a elems idxVal n h Q hl ha hc
  arraySize a rc elems {_} h Q hl hlt hc := by
    rw [model2_off (by decide)] at hc; exact model'_array.arraySize a rc elems h Q hl hlt hc
  arrayGetSize a rc elems {_} h Q hl hlt hc := by
    rw [model2_off (by decide)] at hc; exact model'_array.arrayGetSize a rc elems h Q hl hlt hc
  pureQuery fn args h Q hfn hc := by
    have hne : fn ≠ setter := by rcases hfn with rfl | rfl | rfl <;> decide
    rw [model2_off hne] at hc ⊢; exact model'_array.pureQuery fn args h Q hfn hc

theorem model2_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf model2 m) := by
  intro fn args args' hR hO ρ Q hc H hV
  by_cases hf : fn = setter
  · subst hf
    simp only [progOf, model2, ↓reduceIte] at hc ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩ := hc
    obtain ⟨b, v', hab, hv, rfl⟩ := setter_args hV
    obtain ⟨o', hl', h1, h2, h3, h4, h5⟩ := lookup_rel H hab hl
    refine ⟨b, w, v', o', rfl, hl', h1 ▸ hr, (valsRel_length h4) ▸ hi, ρ, aext_refl ρ, .unit, _, hq, rfl, ?_⟩
    exact heapRel_write H hab (by simp [HeapObj.minRc, hr, Heap.lookup?_one hl hr]) ⟨h1, h2, h3, valsRel_set hv _ h4, h5⟩
  · simp only [progOf, model2_off hf] at hc ⊢
    exact model'_rename n₀ m fn args args' hR hO ρ Q hc H hV

theorem model2_dead (m : Module) : ExtDead (progOf model2 m) := by
  intro fn args args' hR hO ρ Q hc H hV
  by_cases hf : fn = setter
  · subst hf
    simp only [progOf, model2, ↓reduceIte] at hc ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩ := hc
    obtain ⟨b, v', hab, hv, rfl⟩ := setter_args hV
    obtain ⟨o', hl', h1, h2, h3, h4, h5⟩ := H.look a b o hab hl
    exact ⟨b, w, v', o', rfl, hl', h1 ▸ hr, (valsRel_length h4) ▸ hi, ρ, aext_refl ρ, .unit, _, hq, rfl,
      drel_write H hab (H.owns hab (by simp [Heap.isLive, hl]))
        (by simp [HeapObj.minRc, hr, Heap.lookup?_one hl hr]) ⟨h1, h2, h3, valsRel_set hv _ h4, h5⟩⟩
  · simp only [progOf, model2_off hf] at hc ⊢
    exact model'_dead m fn args args' hR hO ρ Q hc H hV

theorem model2_norm (m : Module) : ExtNorm (progOf model2 m) := by
  intro fn args h Q hc ha hh
  by_cases hf : fn = setter
  · subst hf
    simp only [progOf, model2, ↓reduceIte] at hc ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩ := hc
    refine ⟨a, w, v, o, rfl, hl, hr, hi, hq, trivial, ?_⟩
    intro c hc x hx
    rcases List.mem_cons.mp hc with rfl | hm
    · rcases List.mem_or_eq_of_mem_set hx with h1 | rfl
      · exact lookup_objs_norm hh hl x h1
      · exact ha _ (by simp)
    · exact hh c (List.mem_filter.mp hm).1 x hx
  · simp only [progOf, model2_off hf] at hc ⊢
    exact model'_norm m fn args h Q hc ha hh

theorem model2_objExt (sigs) : ObjExt sigs model2 := by
  intro f s hs vs h Q hv hh hc
  by_cases hf : f = setter
  · subst hf
    simp only [model2, ↓reduceIte] at hc ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩ := hc
    cases hs
    refine ⟨a, w, v, o, rfl, hl, hr, hi, hq, fun hb => absurd hb (by decide), hh.writeCell a ?_⟩
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with h1 | rfl
    · exact (hh.lookup hl) x h1
    · exact hv.2.2.1 rfl
  · rw [model2_off hf] at hc ⊢
    exact model'_objExt sigs f s hs vs h Q hv hh hc

/-! ## A loop that the stage changes -/

/-- `go` counts the word in its one-field object down to zero and builds a new object in every round. -/
def loopModule : Module :=
  { moduleName := "loop", decls := [
    { name := "go", params := [{ id := 0, ty := .obj }], retTy := .scalar .i64, recursive := true, body :=
        .letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0] <| .rcDec 0 1 <|
        .cases 1 [.litAlt (.word .i64 0) (.ret 1)] (some <|
          .letLit 2 (.scalar .i64) (.word .i64 1) <| .letOp 3 (.scalar .i64) (.sub .i64) [1, 2] <|
          .alloc 4 0 [] [(3, .i64)] <| .call 5 (.scalar .i64) "go" [4] <| .ret 5) },
    { name := "run", params := [{ id := 0, ty := .scalar .i64 }], retTy := .scalar .i64, body :=
        .alloc 1 0 [] [(0, .i64)] <| .call 2 (.scalar .i64) "go" [1] <| .ret 2 }] }

/-- A plan written by hand; the theorem holds for every plan. -/
def loopPlan : Plan :=
  { workers := [{ name := "go.w", fn := "go", pats := [.cell 0 [] [.i64]] }], decls := ["go", "run"],
    keep := fun _ _ _ _ => true }

def allocs : Code → Nat
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => allocs k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => allocs k + 1
  | .cases _ _ (some d) => allocs d
  | _ => 0

/-- The premises of `runModule_refines` hold together, and the stage really takes the objects out of the loop. -/
theorem loop_firing :
    ModRefines model2 (fun f ps r e h => unpackAdm f ps r e h ∧ objAdm f ps r e h) loopModule
      (UnpackLoops.runModule (fun _ => loopPlan) loopModule) ∧
    loopModule.decls.map (fun d => (d.name, allocs d.body)) = [("go", 1), ("run", 1)] ∧
    (UnpackLoops.runModule (fun _ => loopPlan) loopModule).decls.map (fun d => (d.name, allocs d.body)) =
      [("go", 0), ("run", 0), ("go.w", 0)] :=
  ⟨runModule_refines model2_shims.store model2_shims.delete model2_shims.word model2_shims.range (fun _ _ => rfl)
    (extRenameOn_all model2_rename) _ (extCallsIn_all _) (model2_objExt _), by decide +kernel, by decide +kernel⟩

/-- **The premises of the theorem about the build hold together**, on this loop. -/
theorem loop_build :
    ModRefinesUp model2 startAdm loopModule (optimizeAll loopModule) :=
  optimizeAll_refinesUp (extRenameOn_all model2_rename) (extDeadOn_all model2_dead)
    (.inr ⟨model2_shims, fun _ _ => rfl, extCallsIn_all _⟩) (.inl (extCallsIn_all _)) model2_norm model2_setter
    model2_array model2_range (model2_objExt _)

/-- Refused: a worker with the name of a function of the module, two workers with one name, and a module that
    defines the runtime's setter itself. -/
theorem bad_plans_refused :
    (build { loopPlan with workers := [{ name := "run", fn := "go", pats := [.cell 0 [] [.i64]] }] } loopModule).isNone ∧
    (build { loopPlan with workers := loopPlan.workers ++ loopPlan.workers } loopModule).isNone ∧
    (build loopPlan { loopModule with decls := loopModule.decls ++
      [{ name := setter, params := [], retTy := .unit, body := .unreachable }] }).isNone := by
  decide +kernel

end LeanNative.Proofs.Passes.UnpackLoopsPass
