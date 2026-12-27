import LeanNative.Proofs.Passes.PipelineInline
import LeanNative.Proofs.Passes.UnpackLoopsPass

/-!
# The build pipeline with the stage that unpacks loops

`optimizeAll_refinesUp_checked` covers the whole of what a build runs: `UnpackLoops` and then the stages of
`optimizeModule`. Its premises are laws of the runtime functions, checks that evaluate to `true`, and `startAdm`. Then:
one oracle that meets all premises together, and a loop that the new stage changes.
-/

namespace LeanNative.Proofs.Passes.UnpackLoopsPass

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.PipelineRefines LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec)
open LeanNative.Proofs.Passes.UnpackExt LeanNative.Proofs.Passes.ExtOn LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.DeadRel LeanNative.Proofs.Passes.InlineForward
open LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.PipelineInline (startAdm optimizeModule_refinesUp_checked)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt objAdm)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec)

/-- **What a build runs refines what ingestion made**, for every module that passes the checks.

    * `hX`, `hXD`, `hF`: laws of the functions in `A`. `hstore` with `hA`: the contract of the runtime's setter.
    * `hN`, `hSet`, `spec`, `range`, `objects`: the other laws of the runtime, as in `optimizeModule_refinesUp_checked`.
    * `hCalls₀`: the module calls only functions in `A`.
    * `hC`, `hCalls`: the two checks of `optimizeModule_refinesUp_checked`, on the module that `UnpackLoops` returns. -/
theorem optimizeAll_refinesUp_checked {ext : ExtOracle} {m : Module} {A : String → Bool}
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hXD : ExtDeadOn A ext) (hF : ExtFrameOn A ext)
    (hstore : ObjSetterSpec ext) (hA : A setter = true)
    (hN : ∀ m, ExtNorm (progOf ext m)) (hSet : ScalarSetter.SetterSpec ext) (spec : NatShimSpec ext)
    (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext)
    (hCalls₀ : extCallsIn A m = true) (hC : inlineForwardOK (unpackLoops m) = true)
    (hCalls : extCallsIn A (inlineForward (unpackLoops m)) = true) :
    ModRefinesUp ext startAdm m (optimizeAll m) := by
  have h1 : ModRefines ext (fun f ps r e h => unpackAdm f ps r e h ∧ objAdm f ps r e h) m (unpackLoops m) :=
    runModule_refines hstore hA hX hF (Analysis.UnpackPlan.plan optimizeModuleCore) hCalls₀ objects
  have h2 := optimizeModule_refinesUp_checked (m := unpackLoops m) hX hXD hC hCalls hN hSet spec range
    (by rw [show (unpackLoops m).externSigs = m.externSigs from runModule_externSigs _ m]; exact objects)
  rw [← optimizeModuleCore_eq] at h2
  exact (ModRefinesUp.mono_adm (fun _ _ _ _ _ ha =>
    ⟨⟨ha.2.1.1, ha.2.1.2.1, ha.2.1.2.2.1, ha.2.2.1⟩, ha.2.2.2⟩) (ModRefines.up h1)).trans h2

/-! ## One oracle for all premises -/

/-- `lean_native_rt_ctor_set` on an object that nobody shares, and the shims of `model'`. -/
def model2 : ExtOracle := fun fn args h Q =>
  if fn = setter then ∃ a w v o, args = [.ptr a, .word .i32 w, v] ∧ h.lookup? a = some o ∧ o.rc = 1 ∧
    w.toNat < o.objs.length ∧ Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v })
  else model' fn args h Q

theorem model2_off {fn : String} (h : fn ≠ setter) : model2 fn = model' fn := by
  funext args hp Q; simp only [model2, h, ↓reduceIte]

theorem model2_store : ObjSetterSpec model2 := by
  intro a w v h o Q hl hr hi
  simp only [model2, ↓reduceIte]
  constructor
  · rintro ⟨a', w', v', o', he, hl', -, -, hq⟩
    simp only [List.cons.injEq, Val.ptr.injEq, Val.word.injEq, true_and, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hl] at hl'; cases hl'; exact hq
  · exact fun _ _ _ hq => ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩

theorem model2_spec : NatShimSpec model2 := by
  constructor <;> intros <;> rw [model2_off (by decide)] <;> rfl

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

theorem model2_setter : ScalarSetter.SetterSpec model2 := by
  intro s fn h tag os pre post old off v Q hf
  rw [model2_off (by rintro rfl; revert hf; cases s <;> decide)]
  exact model'_setter s fn h tag os pre post old off v Q hf

theorem model2_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf model2 m) := by
  intro fn args args' hR hO ρ Q hc H hV
  by_cases hf : fn = setter
  · subst hf
    simp only [progOf, model2, ↓reduceIte] at hc ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩ := hc
    obtain ⟨b, v', hab, hv, rfl⟩ := setter_args hV
    obtain ⟨o', hl', h1, h2, h3, h4⟩ := lookup_rel H hab hl
    refine ⟨b, w, v', o', rfl, hl', h1 ▸ hr, (valsRel_length h4) ▸ hi, ρ, aext_refl ρ, .unit, _, hq, rfl, ?_⟩
    exact heapRel_write H hab (by simp [hr]) ⟨h1, h2, h3, valsRel_set hv _ h4⟩
  · simp only [progOf, model2_off hf] at hc ⊢
    exact model'_rename n₀ m fn args args' hR hO ρ Q hc H hV

/-- `model'` reads no heap and changes none. -/
theorem model'_pure {fn : String} {args : List Val} {h : Heap} {Q : Val → Heap → Prop} (hc : model' fn args h Q) :
    ∃ v, (∀ ρ : AMap, ValRel ρ v v) ∧ Q v h ∧ ∀ {ρ : AMap} {args' : List Val} {h' : Heap} {R : Val → Heap → Prop},
      ValsRel ρ args args' → R v h' → model' fn args' h' R := by
  unfold model' at hc
  split at hc
  · refine ⟨_, ?_, hc, fun {ρ args' h' R} hV hr => ?_⟩; · intro ρ; exact rfl
    match args', hV with
    | [w], hV =>
      simp only [ValsRel, and_true] at hV
      show R (.word .i8 (if NatCountdownSpecProofs.small w then 1 else 0)) h'
      rw [small_rel hV]; exact hr
  · refine ⟨_, ?_, hc, fun {ρ args' h' R} hV hr => ?_⟩; · intro ρ; exact rfl
    match args', hV with
    | [w], hV =>
      simp only [ValsRel, and_true] at hV
      show R (NatCountdownSpecProofs.word (tag w)) h'
      rw [tag_rel hV]; exact hr
  · refine ⟨_, ?_, hc, fun {ρ args' h' R} hV hr => ?_⟩; · intro ρ; exact rfl
    match args', hV with
    | [w], hV => simp only [ValsRel, ValRel, and_true] at hV; subst hV; exact hr
  iterate 4
    · refine ⟨_, ?_, hc, fun {ρ args' h' R} hV hr => ?_⟩; · intro ρ; exact rfl
      match args', hV with
      | [w1, w2], hV => simp only [ValsRel, ValRel, and_true] at hV; obtain ⟨rfl, rfl⟩ := hV; exact hr
  · refine ⟨_, ?_, hc, fun {ρ args' h' R} hV hr => ?_⟩; · intro ρ; exact rfl
    match args', hV with
    | [w], hV => simp only [ValsRel, ValRel, and_true] at hV; subst hV; exact hr
  · exact hc.elim

theorem model2_dead (m : Module) : ExtDead (progOf model2 m) := by
  intro fn args args' hR hO ρ Q hc H hV
  by_cases hf : fn = setter
  · subst hf
    simp only [progOf, model2, ↓reduceIte] at hc ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩ := hc
    obtain ⟨b, v', hab, hv, rfl⟩ := setter_args hV
    obtain ⟨o', hl', h1, h2, h3, h4⟩ := H.look a b o hab hl
    exact ⟨b, w, v', o', rfl, hl', h1 ▸ hr, (valsRel_length h4) ▸ hi, ρ, aext_refl ρ, .unit, _, hq, rfl,
      drel_write H hab (H.owns hab (by simp [Heap.isLive, hl])) (by simp [hr]) ⟨h1, h2, h3, valsRel_set hv _ h4⟩⟩
  · simp only [progOf, model2_off hf] at hc ⊢
    exact model'_dead m fn args args' hR hO ρ Q hc H hV

theorem valsRel_self : ∀ vs : List Val, ValsRel some vs vs
  | [] => trivial
  | v :: vs => ⟨by cases v <;> first | exact ⟨_, rfl, rfl⟩ | exact rfl, valsRel_self vs⟩

theorem model2_frame : ExtFrameOn (fun _ => true) model2 := by
  intro fn args h G Q _ hc X
  by_cases hf : fn = setter
  · subst hf
    simp only [model2, ↓reduceIte] at hc ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩ := hc
    have hg : G a = false := X.vals a (by simp)
    refine ⟨a, w, v, o, rfl, by rw [lookup_hide, hg]; exact hl, hr, hi, _, hq, (hide_write hg h _).symm, ?_, ?_⟩
    · exact fun c hc => lookup_writeCell_ne _ _ fun e => by rw [e, hc] at hg; cases hg
    · refine ⟨by simp, fun c o' hl' hc b hb => ?_, X.old, cellsPos_writeCell X.pos a (by simp [hr]),
        keysNodup_writeCell X.nodup a _⟩
      by_cases e : a = c
      · subst e
        rw [lookup_writeCell_self _ _ _ (by simp [hr])] at hl'; cases hl'
        rcases List.mem_or_eq_of_mem_set hb with h1 | rfl
        · exact X.cells a o hl hg b h1
        · exact X.vals b (by simp)
      · rw [lookup_writeCell_ne _ _ e] at hl'
        exact X.cells c o' hl' hc b hb
  · rw [model2_off hf] at hc ⊢
    obtain ⟨v, hp, hq, k⟩ := model'_pure hc
    refine k (valsRel_self args) ⟨h, hq, rfl, Same.refl _ _, fun a ha => ?_, X.cells, X.old, X.pos, X.nodup⟩
    cases List.mem_singleton.mp ha
    obtain ⟨_, hn, -⟩ := hp (fun _ => none); cases hn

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
  ⟨runModule_refines model2_store rfl (extRenameOn_all model2_rename) model2_frame _ (extCallsIn_all _)
    (model2_objExt _), by decide +kernel, by decide +kernel⟩

/-- **The premises of the theorem about the build hold together**, on this loop. -/
theorem loop_build :
    ModRefinesUp model2 startAdm loopModule (optimizeAll loopModule) :=
  optimizeAll_refinesUp_checked (extRenameOn_all model2_rename) (extDeadOn_all model2_dead) model2_frame model2_store rfl
    model2_norm model2_setter model2_spec model2_range (model2_objExt _) (extCallsIn_all _)
    (by decide +kernel) (extCallsIn_all _)

/-- Refused: a worker with the name of a function of the module, two workers with one name, and a module that
    defines the runtime's setter itself. -/
theorem bad_plans_refused :
    (build { loopPlan with workers := [{ name := "run", fn := "go", pats := [.cell 0 [] [.i64]] }] } loopModule).isNone ∧
    (build { loopPlan with workers := loopPlan.workers ++ loopPlan.workers } loopModule).isNone ∧
    (build loopPlan { loopModule with decls := loopModule.decls ++
      [{ name := setter, params := [], retTy := .unit, body := .unreachable }] }).isNone := by
  decide +kernel

end LeanNative.Proofs.Passes.UnpackLoopsPass
