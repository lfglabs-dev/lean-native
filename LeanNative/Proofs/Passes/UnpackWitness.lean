import LeanNative.Proofs.Passes.PipelineRefines
import LeanNative.Proofs.Passes.UnpackLoopsPass

/-!
# The build pipeline with the stage that unpacks loops

`optimizeAll_refines`: what a build runs refines what ingestion made. The premises on the module are now on
`unpackLoops m`, which is what the eleven stages receive. Then: one oracle that meets all premises together, and a
loop that the new stage changes.
-/

namespace LeanNative.Proofs.Passes.UnpackLoopsPass

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.PipelineRefines LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec admitted)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec entryAdm)

theorem optimizeAll_refines {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    (hstore : ObjSetterSpec ext) (hdel : ObjDeleterSpec ext) (hloc : ∀ n₀, ExtLocal n₀ ext)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hInline : ModRefines ext AdmI (unpackLoops m) (InlineCases.runModule (unpackLoops m)))
    (hLU : LocalUnique (SinkBoxDrop.runModule (twoRounds (InlineCases.runModule (unpackLoops m)))))
    (spec : NatShimSpec ext) (range : RangeShimSpec ext) (objects : ObjExt m.externSigs ext) :
    ModRefines ext (fun f ps r e h => pipelineAdm AdmI f ps r e h ∧ admitted f ps r e h ∧ entryAdm f ps r e h)
      m (optimizeAll m) := by
  have h1 := runModule_refines hstore hdel hloc Analysis.UnpackPlan.plan m
  have h2 := optimizeModule_refines hX hN hSet hInline hLU spec range
    (by rw [show (unpackLoops m).externSigs = m.externSigs from runModule_externSigs _ m]; exact objects)
  rw [← optimizeModuleCore_eq] at h2
  exact (ModRefines.mono_adm (fun _ _ _ _ _ ha => ⟨ha.1.2.1, ha.1.2.2.1, ha.1.2.2.2.1, ha.2.2.1⟩) h1).trans h2

/-! ## One oracle for all premises -/

/-- `lean_native_rt_ctor_set` and `lean_native_rt_del_object` on an object that nobody shares, and the shims of `model'`. -/
def model2 : ExtOracle := fun fn args h Q =>
  if fn = setter then ∃ a w v o, args = [.ptr a, .word .i32 w, v] ∧ h.lookup? a = some o ∧ o.rc = 1 ∧
    w.toNat < o.objs.length ∧ Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v })
  else if fn = deleter then (∃ a o, args = [.ptr a] ∧ h.lookup? a = some o ∧ o.rc = 1 ∧ Q .unit (h.eraseCell a)) ∨
    ∃ t, args = [.imm t] ∧ Q .unit h
  else model' fn args h Q

theorem model2_off {fn : String} (h : fn ≠ setter ∧ fn ≠ deleter) : model2 fn = model' fn := by
  funext args hp Q; simp only [model2, h.1, h.2, ↓reduceIte]

theorem model2_del : ObjDeleterSpec model2 := by
  constructor
  · intro a h o Q hl hr
    simp only [model2, show deleter ≠ setter by decide, ↓reduceIte]
    constructor
    · rintro (⟨a', o', he, -, -, hq⟩ | ⟨t, he, -⟩)
      · cases he; exact hq
      · cases he
    · exact fun hq => .inl ⟨a, o, rfl, hl, hr, hq⟩
  · intro t h Q
    simp only [model2, show deleter ≠ setter by decide, ↓reduceIte]
    constructor
    · rintro (⟨a', o', he, -⟩ | ⟨t', he, hq⟩)
      · cases he
      · exact hq
    · exact fun hq => .inr ⟨t, rfl, hq⟩

theorem model2_store : ObjSetterSpec model2 := by
  intro a w v h o Q hl hr hi
  simp only [model2, ↓reduceIte]
  constructor
  · rintro ⟨a', w', v', o', he, hl', -, -, hq⟩
    simp only [List.cons.injEq, Val.ptr.injEq, Val.word.injEq, true_and, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hl] at hl'; cases hl'; exact hq
  · exact fun hq => ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩

theorem model2_spec : NatShimSpec model2 := by
  constructor <;> intros <;> rw [model2_off (by decide)] <;> rfl

theorem model2_range : RangeShimSpec model2 where
  test v := by rw [model2_off (by decide)]; exact model'_range.test v
  unbox v := by rw [model2_off (by decide)]; exact model'_range.unbox v
  box := by rw [model2_off (by decide)]; exact model'_range.box
  arith op := by rw [model2_off (by cases op <;> decide)]; exact model'_range.arith op
  cmp op := by rw [model2_off (by cases op <;> decide)]; exact model'_range.cmp op
  ofNat f s hf := by
    have : f ≠ setter ∧ f ≠ deleter := by constructor <;> (rintro rfl; revert hf; cases s <;> decide)
    rw [model2_off this]; exact model'_range.ofNat f s hf
  toNat f s hf := by
    have : f ≠ setter ∧ f ≠ deleter := by constructor <;> (rintro rfl; revert hf; cases s <;> decide)
    rw [model2_off this]; exact model'_range.toNat f s hf
  size f hi hf := by
    have : f ≠ setter ∧ f ≠ deleter := by
      constructor <;> rintro rfl <;>
      simp only [RangeSpec.sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf <;>
      rcases hf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    rw [model2_off this]; exact model'_range.size f hi hf

theorem model2_setter : ScalarSetter.SetterSpec model2 := by
  intro s fn h tag os pre post old off v Q hf
  rw [model2_off (by constructor <;> (rintro rfl; revert hf; cases s <;> decide))]
  exact model'_setter s fn h tag os pre post old off v Q hf

/-- What the arguments of the setter are after a renaming. -/
theorem setter_args {ρ : AMap} {a : Addr} {w : BitVec 64} {v : Val} {args' : List Val}
    (h : ValsRel ρ [.ptr a, .word .i32 w, v] args') :
    ∃ b v', ρ a = some b ∧ ValRel ρ v v' ∧ args' = [.ptr b, .word .i32 w, v'] := by
  match args', h with
  | [_, _, v'], ⟨⟨b, hab, e⟩, e2, hv, _⟩ =>
    subst e; cases e2; exact ⟨b, v', hab, hv, rfl⟩

theorem valsRel_set {ρ : AMap} {v v' : Val} (hv : ValRel ρ v v') : ∀ {vs ws : List Val} (i : Nat),
    ValsRel ρ vs ws → ValsRel ρ (vs.set i v) (ws.set i v')
  | [], [], _, h => h
  | _ :: _, _ :: _, 0, h => ⟨hv, h.2⟩
  | _ :: _, _ :: _, i + 1, h => ⟨h.1, valsRel_set hv i h.2⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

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
  by_cases hd : fn = deleter
  · subst hd
    simp only [progOf, model2, hf, ↓reduceIte] at hc ⊢
    rcases hc with ⟨a, o, rfl, hl, hr, hq⟩ | ⟨t, rfl, hq⟩
    · match args', hV with
      | [_], ⟨⟨b, hab, e⟩, _⟩ =>
        subst e
        obtain ⟨o', hl', h1, -⟩ := lookup_rel H hab hl
        exact .inl ⟨b, o', rfl, hl', h1 ▸ hr, ρ, aext_refl ρ, .unit, _, hq, rfl, heapRel_erase H hab⟩
    · match args', hV with
      | [_], ⟨e, _⟩ => cases e; exact .inr ⟨t, rfl, ρ, aext_refl ρ, .unit, _, hq, rfl, H⟩
  · simp only [progOf, model2_off ⟨hf, hd⟩] at hc ⊢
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

theorem model2_local (n₀ : Nat) : ExtLocal n₀ model2 := by
  intro fn args args' hR hO ρ G Q hc H hV
  by_cases hf : fn = setter
  · subst hf
    simp only [model2, ↓reduceIte] at hc ⊢
    obtain ⟨a, w, v, o, rfl, hl, hr, hi, hq⟩ := hc
    obtain ⟨b, v', hab, hv, rfl⟩ := setter_args hV
    obtain ⟨o', hl', h1, h2, h3, h4⟩ := H.lookup hab hl
    have hw := H.write hab (o := { o with objs := o.objs.set w.toNat v })
      (o' := { o' with objs := o'.objs.set w.toNat v' }) (by simp [hr]) ⟨h1, h2, h3, valsRel_set hv _ h4⟩
    exact ⟨b, w, v', o', rfl, hl', h1 ▸ hr, (valsRel_length h4) ▸ hi, ρ, .unit, _, aext_refl ρ, hq, rfl,
      hw.1, hw.2⟩
  by_cases hd : fn = deleter
  · subst hd
    simp only [model2, hf, ↓reduceIte] at hc ⊢
    rcases hc with ⟨a, o, rfl, hl, hr, hq⟩ | ⟨t, rfl, hq⟩
    · match args', hV with
      | [_], ⟨⟨b, hab, e⟩, _⟩ =>
        subst e
        obtain ⟨o', hl', h1, -⟩ := H.lookup hab hl
        have hw := H.erase hab
        exact .inl ⟨b, o', rfl, hl', h1 ▸ hr, ρ, .unit, _, aext_refl ρ, hq, rfl, hw.1, hw.2⟩
    · match args', hV with
      | [_], ⟨e, _⟩ => cases e; exact .inr ⟨t, rfl, ρ, .unit, _, aext_refl ρ, hq, rfl, H, Same.refl _ _⟩
  · rw [model2_off ⟨hf, hd⟩] at hc ⊢
    obtain ⟨v, hp, hq, k⟩ := model'_pure hc
    exact k hV ⟨ρ, v, hR, aext_refl ρ, hq, hp ρ, H, Same.refl _ _⟩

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
  by_cases hd : fn = deleter
  · subst hd
    simp only [progOf, model2, hf, ↓reduceIte] at hc ⊢
    rcases hc with ⟨a, o, rfl, hl, hr, hq⟩ | ⟨t, rfl, hq⟩
    · exact .inl ⟨a, o, rfl, hl, hr, hq, trivial, eraseCell_norm hh⟩
    · exact .inr ⟨t, rfl, hq, trivial, hh⟩
  · simp only [progOf, model2_off ⟨hf, hd⟩] at hc ⊢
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
  by_cases hd : f = deleter
  · subst hd
    simp only [model2, hf, ↓reduceIte] at hc ⊢
    cases hs
    rcases hc with ⟨a, o, rfl, hl, hr, hq⟩ | ⟨t, rfl, hq⟩
    · exact .inl ⟨a, o, rfl, hl, hr, hq, fun hb => absurd hb (by decide), hh.eraseCell a⟩
    · exact .inr ⟨t, rfl, hq, fun hb => absurd hb (by decide), hh⟩
  · rw [model2_off ⟨hf, hd⟩] at hc ⊢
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
    ModRefines model2 unpackAdm loopModule (UnpackLoops.runModule (fun _ => loopPlan) loopModule) ∧
    loopModule.decls.map (fun d => (d.name, allocs d.body)) = [("go", 1), ("run", 1)] ∧
    (UnpackLoops.runModule (fun _ => loopPlan) loopModule).decls.map (fun d => (d.name, allocs d.body)) =
      [("go", 0), ("run", 0), ("go.w", 0)] :=
  ⟨runModule_refines model2_store model2_del model2_local _ _, by decide +kernel, by decide +kernel⟩

/-- Refused: a worker with the name of a function of the module, two workers with one name, and a module that
    defines the runtime's setter itself. -/
theorem bad_plans_refused :
    (build { loopPlan with workers := [{ name := "run", fn := "go", pats := [.cell 0 [] [.i64]] }] } loopModule).isNone ∧
    (build { loopPlan with workers := loopPlan.workers ++ loopPlan.workers } loopModule).isNone ∧
    (build loopPlan { loopModule with decls := loopModule.decls ++
      [{ name := setter, params := [], retTy := .unit, body := .unreachable }] }).isNone := by
  decide +kernel

end LeanNative.Proofs.Passes.UnpackLoopsPass
