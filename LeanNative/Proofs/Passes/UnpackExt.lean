import LeanNative.Proofs.Passes.UnpackWorker
import LeanNative.Proofs.Passes.ExtOn
import LeanNative.Proofs.Passes.RangeSpecRules
import LeanNative.Proofs.Passes.ObjTypesProofs

/-!
# What unpacking loops asks of the C functions (`LeanNative.Proofs.Passes.UnpackExt`)

The new code of `UnpackLoops` has fewer objects on the heap than the old code, but not at a call that stays: there it
has built every object again. So the simulation needs of a function outside the module only that it does not depend on
addresses (`extLocal_extOn` from `ExtRenameOn`, which the other stages assume too).

`ObjSetterSpec` is the contract of `lean_native_rt_ctor_set`, with which the new code fills the objects that it builds.
It speaks only of what a constructor object can hold: an object, in an object with a constructor's tag and at most
255 fields. That neither the old nor the new code stores anything else follows from `ObjTypes.typed`, which the pass
checks for both. The proof goes through `wide`, an oracle whose setter stores every value.

`ObjDeleteSpec` says what `lean_native_rt_del_object` did in the old code when the object that it frees was never built
in the new code. The guards around an operation on `Nat` use the laws of `RangeShimSpec`, as the range copies do.
-/

namespace LeanNative.Proofs.Passes.UnpackExt

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Ingest (isObjVal HeapConf)
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObjTypes (Rules ObjExt ObjExtTo)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec)

/-- **What the simulation needs is the renaming law**, for the functions that the module calls. -/
theorem extLocal_extOn {n₀ : Nat} {A : String → Bool} {ext : ExtOracle} (hX : ExtRenameOn A ext n₀) :
    ExtLocal n₀ (extOn A ext) := by
  rintro fn args args' hR hO ρ Q ⟨hA, hc⟩ H hV
  have hb := H.base
  rw [hide_none] at hb
  refine ⟨hA, ?_⟩
  refine cast (congrArg (ext fn args' hO) (funext fun w => funext fun hO' => propext ⟨?_, ?_⟩))
    (hX fn args args' hR hO ρ Q hA hc hb hV)
  · rintro ⟨ρ', he, v, hR', hq, hv, H'⟩
    exact ⟨ρ', v, hR', he, hq, hv, (hide_none hR').symm ▸ H', (fun _ _ _ => rfl), (fun _ h => nomatch h),
      H'.2.2.2.2.2.2.2.2.1, H'.2.2.2.2.2.2.2.2.2.2.1⟩
  · rintro ⟨ρ', v, hR', he, hq, hv, H'⟩
    have hb := H'.base
    rw [hide_none] at hb
    exact ⟨ρ', he, v, hR', hq, hv, hb⟩

/-! ## The setter of object fields -/

/-- **The contract of `lean_native_rt_ctor_set`**: it stores an object in a field and returns `unit`. Nothing is said
    unless the object is live and has one reference, the index is in range, the tag is a constructor's (below 244) and
    there are at most 255 fields. The stored pointer need not be live: C does not look at it. -/
def ObjSetterSpec (ext : ExtOracle) : Prop :=
  ∀ (a : Addr) (w : BitVec 64) (v : Val) (h : Heap) (o : HeapObj) (Q : Val → Heap → Prop),
    h.lookup? a = some o → o.rc = 1 → w.toNat < o.objs.length → o.tag < 244 → o.objs.length < 256 →
    isObjVal v = true →
    (ext setter [.ptr a, .word .i32 w, v] h Q ↔ Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v }))

/-- **The contract of `lean_native_rt_del_object`**, in the direction that the pass needs: after the call the object is
    gone, nothing else has changed, and the result is `unit`. It follows from the registered law `ShimAgreeOn.del` for an
    oracle that is deterministic and serial (`SetterContract.delete_of_shims`). -/
def ObjDeleteSpec (ext : ExtOracle) : Prop :=
  ∀ (a : Addr) (h : Heap) (o : HeapObj) (Q : Val → Heap → Prop), h.lookup? a = some o → o.pers = false →
    ext deleter [.ptr a] h Q → Q .unit (h.eraseCell a)

/-- The functions of the runtime that the new code calls, or whose work it does without a call. -/
structure UnpackShims (ext : ExtOracle) : Prop where
  store : ObjSetterSpec ext
  delete : ObjDeleteSpec ext
  range : RangeShimSpec ext

/-- `ext`, with a setter that stores a value that is no object, too. What `ext` does with such a value is dropped. And the
    test for a small `Nat` has an answer for a word. -/
def wide (ext : ExtOracle) : ExtOracle := fun fn args h Q =>
  (ext fn args h Q ∧ (fn = setter → ∀ a w v, args = [.ptr a, .word .i32 w, v] → isObjVal v = true)) ∨
  (fn = setter ∧ ∃ a w v o, args = [.ptr a, .word .i32 w, v] ∧ isObjVal v = false ∧ h.lookup? a = some o ∧ o.rc = 1 ∧
    w.toNat < o.objs.length ∧ Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v })) ∨
  (fn = scalarSym ∧ ∃ v, args = [v] ∧ isObjVal v = false ∧ Q (.word .i8 0) h)

/-- A function that `wide` does not change. -/
theorem wide_of {ext : ExtOracle} {fn : String} {args : List Val} {h : Heap} {Q : Val → Heap → Prop} (h1 : fn ≠ setter)
    (hc : ext fn args h Q) : wide ext fn args h Q := .inl ⟨hc, fun e => absurd e h1⟩

theorem of_wide {ext : ExtOracle} {fn : String} {args : List Val} {h : Heap} {Q : Val → Heap → Prop} (h1 : fn ≠ setter)
    (h2 : fn ≠ scalarSym) : wide ext fn args h Q → ext fn args h Q
  | .inl h => h.1
  | .inr (.inl h) => absurd h.1 h1
  | .inr (.inr h) => absurd h.1 h2

theorem wide_store {ext : ExtOracle} (hs : ObjSetterSpec ext) : SetterStep (wide ext) := by
  intro a w v h o Q hl hr hi ht hn
  refine ⟨?_, fun hq => ?_⟩
  · rintro (⟨hc, hv⟩ | ⟨-, a', w', v', o', he, -, hl', -, -, hq⟩ | ⟨h, -⟩)
    · exact (hs a w v h o Q hl hr hi ht hn (hv rfl _ _ _ rfl)).1 hc
    · simp only [List.cons.injEq, Val.ptr.injEq, Val.word.injEq, true_and, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [hl] at hl'; cases hl'; exact hq
    · exact absurd h (by decide)
  · cases hv : isObjVal v with
    | true =>
      refine .inl ⟨(hs a w v h o Q hl hr hi ht hn hv).2 hq, fun _ a' w' v' he => ?_⟩
      simp only [List.cons.injEq, and_true] at he
      exact he.2.2 ▸ hv
    | false => exact .inr (.inl ⟨rfl, a, w, v, o, rfl, hv, hl, hr, hi, hq⟩)

/-- **The laws that the simulation uses** hold for `wide ext`. -/
theorem wide_step {ext : ExtOracle} (S : UnpackShims ext) : RuntimeStep (wide ext) where
  store := wide_store S.store
  del a h o Q hl hp hc := S.delete a h o Q hl hp (of_wide (by decide) (by decide) hc)
  test v h Q hq := by
    cases hv : isObjVal v with
    | true => exact wide_of (by decide) (S.range.test v hv h Q hq)
    | false => cases v with
      | word _ _ | unit => exact .inr (.inr ⟨rfl, _, rfl, hv, hq⟩)
      | _ => cases hv
  word _ hn _ _ hq := wide_of (by decide) (S.range.unbox_imm hn hq)
  box n hn h Q hq := wide_of (by decide) (S.range.box n hn h Q hq)
  arith op n m h1 h2 h3 h Q hc :=
    S.range.arith op n m h1 h2 h3 h Q (of_wide (by cases op <;> decide) (by cases op <;> decide) hc)
  cmp op n m h1 h2 h Q hc :=
    S.range.cmp op n m h1 h2 h Q (of_wide (by cases op <;> decide) (by cases op <;> decide) hc)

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

theorem isObjVal_rel {ρ : AMap} {v w : Val} (h : ValRel ρ v w) : isObjVal w = isObjVal v := by
  cases v with
  | ptr a => obtain ⟨b, -, rfl⟩ := h; rfl
  | word _ _ => rw [show w = _ from h]
  | imm _ => rw [show w = _ from h]
  | unit => rw [show w = _ from h]

theorem wide_local {ext : ExtOracle} {n₀ : Nat} (hloc : ExtLocal n₀ ext) : ExtLocal n₀ (wide ext) := by
  intro fn args args' hR hO ρ Q hc H hV
  rcases hc with ⟨hc, hv⟩ | ⟨rfl, a, w, v, o, rfl, hn, hl, hr, hi, hq⟩ | ⟨rfl, v, rfl, hn, hq⟩
  · refine .inl ⟨hloc fn args args' hR hO ρ Q hc H hV, fun hf b w v' he => ?_⟩
    subst he
    match args, hV with
    | [.ptr a, .word _ _, v], ⟨_, e, h, _⟩ => cases e; rw [isObjVal_rel h]; exact hv hf a w v rfl
    | [.word _ _, _, _], ⟨h, _⟩ | [.imm _, _, _], ⟨h, _⟩ | [.unit, _, _], ⟨h, _⟩ => cases h
    | [.ptr _, .ptr _, _], ⟨_, h, _⟩ => obtain ⟨_, _, h⟩ := h; cases h
    | [.ptr _, .imm _, _], ⟨_, h, _⟩ | [.ptr _, .unit, _], ⟨_, h, _⟩ => cases h
  · obtain ⟨b, v', hab, hv, rfl⟩ := setter_args hV
    obtain ⟨o', hl', h1, h2, h3, h4, h5⟩ := H.lookup hab hl
    have hw := H.write hab (o := { o with objs := o.objs.set w.toNat v })
      (o' := { o' with objs := o'.objs.set w.toNat v' }) (by simp [HeapObj.minRc, hr, Heap.lookup?_one hl hr]) ⟨h1, h2, h3, valsRel_set hv _ h4, h5⟩
    exact .inr (.inl ⟨rfl, b, w, v', o', rfl, (isObjVal_rel hv).trans hn, hl', h1 ▸ hr, (valsRel_length h4) ▸ hi, ρ,
      .unit, _, aext_refl ρ, hq, rfl, hw.1⟩)
  · match args', hV with
    | [v'], ⟨hv, _⟩ =>
      exact .inr (.inr ⟨rfl, v', rfl, (isObjVal_rel hv).trans hn, ρ, .word .i8 0, _, aext_refl ρ, hq, rfl, H⟩)

/-- On arguments that fit the signature of the setter, `ext` and `wide ext` can do the same. -/
theorem wide_objExt {sigs} {ext : ExtOracle} (X : ObjExt sigs ext) :
    ObjExtTo sigs ext (wide ext) ∧ ObjExtTo sigs (wide ext) ext := by
  refine ⟨fun f s hs vs h Q hv hh hc => .inl ⟨X f s hs vs h Q hv hh hc, fun hf a w v he => ?_⟩,
    fun f s hs vs h Q hv hh hc => ?_⟩
  · subst hf; subst he; cases hs; exact hv.2.2.1 rfl
  · rcases hc with ⟨hc, -⟩ | ⟨rfl, a, w, v, o, rfl, hn, -⟩ | ⟨rfl, v, rfl, hn, -⟩
    · exact X f s hs vs h Q hv hh hc
    · cases hs
      rw [hv.2.2.1 rfl] at hn; cases hn
    · cases hs
      rw [hv.1 rfl] at hn; cases hn

theorem runs_rules (prog : ProgEnv) : Rules prog (OmniEval prog) where
  ret a b c := .ret a b c
  letLit a := .letLit a
  letOp a b _ c := .letOp a b c
  alloc a b c d := .alloc a b c d
  reuse a b c d e := .reuse a b c d e
  rcInc a b c := .rcInc a b c
  rcDec a b c := .rcDec a b c
  callInternal a b c _ d _ e := .callInternal a b c d e
  callExtern a b c _ d := .callExtern a b c d
  cases a b c := .cases a b c
  jp a := .jp a
  jmp a b c _ d := .jmp a b c d
  guardTrue a b := .guardTrue a b
  guardFalse a b := .guardFalse a b

/-- The laws for an oracle that offers only the functions in `A`. -/
theorem shims_extOn {A : String → Bool} {ext : ExtOracle} (hA : ∀ fn ∈ reserved, A fn = true) (S : UnpackShims ext) :
    UnpackShims (extOn A ext) where
  store a w v h o Q hl hr hi ht hn hv :=
    ⟨fun hc => (S.store a w v h o Q hl hr hi ht hn hv).1 hc.2,
      fun hq => ⟨hA _ (by decide), (S.store a w v h o Q hl hr hi ht hn hv).2 hq⟩⟩
  delete a h o Q hl hp hc := S.delete a h o Q hl hp hc.2
  range :=
    { test := fun v hv h Q hq => ⟨hA _ (by decide), S.range.test v hv h Q hq⟩
      unbox := fun v h Q hq => ⟨hA _ (by decide), S.range.unbox v h Q hq⟩
      box := fun n hn h Q hq => ⟨hA _ (by decide), S.range.box n hn h Q hq⟩
      arith := fun op n m h1 h2 h3 h Q hc => S.range.arith op n m h1 h2 h3 h Q hc.2
      cmp := fun op n m h1 h2 h Q hc => S.range.cmp op n m h1 h2 h Q hc.2
      ofNat := fun f s hf n hn h Q hc => S.range.ofNat f s hf n hn h Q hc.2
      toNat := fun f s hf v h Q hc => S.range.toNat f s hf v h Q hc.2
      size := fun f hi hf v h Q hc => ⟨hc.1, S.range.size f hi hf v h Q hc.2⟩ }

theorem objExt_extOn {sigs} {ext : ExtOracle} (A : String → Bool) (X : ObjExt sigs ext) : ObjExt sigs (extOn A ext) :=
  fun f s hs vs h Q hv hh hc => ⟨hc.1, X f s hs vs h Q hv hh hc.2⟩

end LeanNative.Proofs.Passes.UnpackExt
