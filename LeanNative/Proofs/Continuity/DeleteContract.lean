import LeanNative.Proofs.Continuity.UnpackEmit

/-!
# `ObjDeleteSpec` is a premise of its own in the theorems about a build

`SetterContract.delete_of_shims` derives `ObjDeleteSpec` from `ShimAgreeOn.del`, `ExternDet` and `ExternSerial`. The
theorems about a build (`build_emit_llvm_sim_fn_from`, `build_emit_llvm_rt_from`, `lcnf_build_emit_llvm_sim_fn_from`) take
neither `ExternDet` nor `ExternSerial`, and what they take besides does not give it: `lax ext` allows each result for a
call of `lean_native_rt_del_object`. It keeps the laws of `RuntimeLawsFrom`, `ShimAgreeOn` and the three other laws of
`UnpackShims`, and also `ExternDet`, and it breaks `ObjDeleteSpec` (`delete_adds`).
-/

namespace LeanNative.Proofs.Continuity.DeleteContract

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Ingest LeanNative.Proofs.Passes LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.UnpackExt LeanNative.Proofs.Passes.OptStep LeanNative.Proofs.Passes.ArrayShim
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec)

/-- `ext`, with a `lean_native_rt_del_object` of which nothing is known. -/
def lax (ext : ExtOracle) : ExtOracle := fun fn args h Q => fn = deleter ∨ ext fn args h Q

theorem lax_off {ext : ExtOracle} {fn : String} (h : fn ≠ deleter) : lax ext fn = ext fn := by
  funext args hp Q; simp [lax, h]

theorem lax_shims {ok : HeapObj → Prop} {ext : ExtOracle} {m : Module} (S : ShimAgreeOn ok (progOf ext m)) :
    ShimAgreeOn ok (progOf (lax ext) m) where
  ext := S.ext
  oset h h' a i v Q h1 h2 h3 h4 h5 := .inr (S.oset h h' a i v Q h1 h2 h3 h4 h5)
  uset h h' a o i j b Q h1 h2 h3 h4 h5 h6 := .inr (S.uset h h' a o i j b Q h1 h2 h3 h4 h5 h6)
  sset ty shim sw s h h' a o i off b Q h1 h2 h3 h4 h5 h6 h7 h8 :=
    .inr (S.sset ty shim sw s h h' a o i off b Q h1 h2 h3 h4 h5 h6 h7 h8)
  setTag h h' a c Q h1 h2 h3 h4 := .inr (S.setTag h h' a c Q h1 h2 h3 h4)
  del h h' v Q h1 h2 := .inr (S.del h h' v Q h1 h2)

theorem lax_det {ext : ExtOracle} {m : Module} (D : ExternDet (progOf ext m)) : ExternDet (progOf (lax ext) m)
  | _, _, _, _, _, .inl e, _ => .inl e
  | _, _, _, _, _, _, .inl e => .inl e
  | _, _, _, _, _, .inr h1, .inr h2 => .inr (D _ _ _ _ _ h1 h2)

theorem lax_range {ext : ExtOracle} (S : RangeShimSpec ext) : RangeShimSpec (lax ext) where
  test v := by rw [lax_off (by decide)]; exact S.test v
  unbox v := by rw [lax_off (by decide)]; exact S.unbox v
  box := by rw [lax_off (by decide)]; exact S.box
  arith op := by rw [lax_off (by cases op <;> decide)]; exact S.arith op
  cmp op := by rw [lax_off (by cases op <;> decide)]; exact S.cmp op
  ofNat f s hf := by
    have : f ≠ deleter := by rintro rfl; revert hf; cases s <;> decide
    rw [lax_off this]; exact S.ofNat f s hf
  toNat f s hf := by
    have : f ≠ deleter := by rintro rfl; revert hf; cases s <;> decide
    rw [lax_off this]; exact S.toNat f s hf
  size f hi hf := by
    have : f ≠ deleter := by
      rintro rfl
      simp only [RangeSpec.sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
      rcases hf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    rw [lax_off this]; exact S.size f hi hf

theorem lax_array {ext : ExtOracle} (S : ArrayShimSpec ext) : ArrayShimSpec (lax ext) where
  mkEmpty := by rw [lax_off (by decide)]; exact S.mkEmpty
  mkArray := by rw [lax_off (by decide)]; exact S.mkArray
  pushImm := by rw [lax_off (by decide)]; exact S.pushImm
  fgetImm fn a rc elems {_} idx v h Q hfn hl he hc := by
    rw [lax_off (by rcases hfn with rfl | rfl <;> decide)] at hc; exact S.fgetImm fn a rc elems idx v h Q hfn hl he hc
  ugetImm fn a rc elems {_} idx h Q hfn hl ha hc := by
    rw [lax_off (by rcases hfn with rfl | rfl <;> decide)] at hc; exact S.ugetImm fn a rc elems idx h Q hfn hl ha hc
  fsetPost := by rw [lax_off (by decide)]; exact S.fsetPost
  fsetReplaceImm := by rw [lax_off (by decide)]; exact S.fsetReplaceImm
  usetExclImm := by rw [lax_off (by decide)]; exact S.usetExclImm
  arraySize := by rw [lax_off (by decide)]; exact S.arraySize
  arrayGetSize := by rw [lax_off (by decide)]; exact S.arrayGetSize
  pureQuery fn args h Q hfn hc := by
    have hne : fn ≠ deleter := by rcases hfn with rfl | rfl | rfl <;> decide
    rw [lax_off hne] at hc ⊢; exact S.pureQuery fn args h Q hfn hc

theorem lax_laws {A : String → Bool} {ext : ExtOracle} {N : Nat} {m : Module} (L : RuntimeLawsFrom A ext N m) :
    RuntimeLawsFrom A (lax ext) N m where
  rename n₀ hn fn args args' hR hO ρ Q hA hc H hv := hc.imp id fun hc => L.rename n₀ hn fn args args' hR hO ρ Q hA hc H hv
  dead fn args args' hR hO ρ Q hA hc H hK hv := hc.imp id fun hc => L.dead fn args args' hR hO ρ Q hA hc H hK hv
  calls := L.calls
  norm m fn args h Q hc ha hh := hc.imp id fun hc => L.norm m fn args h Q hc ha hh
  setter s fn h tag os pre post old off v Q hf := by
    rw [lax_off (by rintro rfl; revert hf; cases s <;> decide)]
    exact L.setter s fn h tag os pre post old off v Q hf
  array := lax_array L.array
  range := lax_range L.range
  objects f s hf vs h Q hv hh hc := hc.imp id fun hc => L.objects f s hf vs h Q hv hh hc

/-- **The other premises do not give `ObjDeleteSpec`**: `lax ext` keeps each and breaks it. With `ExternSerial` they would
    (`SetterContract.delete_of_shims`). -/
theorem delete_adds {ok : HeapObj → Prop} {A : String → Bool} {ext : ExtOracle} {N : Nat} {m raw : Module}
    (L : RuntimeLawsFrom A ext N m) (S : ShimAgreeOn ok (progOf ext raw)) (D : ExternDet (progOf ext raw))
    (U : UnpackShims ext) :
    RuntimeLawsFrom A (lax ext) N m ∧ ShimAgreeOn ok (progOf (lax ext) raw) ∧ ExternDet (progOf (lax ext) raw) ∧
      ObjSetterSpec (lax ext) ∧ NatWordSpec (lax ext) ∧ RangeShimSpec (lax ext) ∧ ¬ ObjDeleteSpec (lax ext) := by
  refine ⟨lax_laws L, lax_shims S, lax_det D, ?_, fun n hn h Q hq => .inr (U.word n hn h Q hq), lax_range U.range,
    fun hd => ?_⟩
  · intro a w v h o Q
    rw [lax_off (by decide)]; exact U.store a w v h o Q
  · exact hd 0 { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 1 }
      { rc := 1, tag := 0, objs := [], scalars := [] } (fun _ _ => False) rfl rfl (.inl rfl)

/-- The laws about the calls of the program go on holding, too. -/
theorem lax_agree {callees : List (Lean.Name × LCNFIngest.CalleeInfo)}
    {extL : Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop}
    {applyL : Val → List Val → Heap → (Val → Heap → Prop) → Prop} {ext : ExtOracle} (hO : OracleAgree callees extL ext)
    (hA : ApplyAgree applyL ext) : OracleAgree callees extL (lax ext) ∧ ApplyAgree applyL (lax ext) := by
  refine ⟨fun f info hf args h Q hc => ?_, fun f vs h Q h1 h2 hc => .inr (hA f vs h Q h1 h2 hc)⟩
  have := hO f info hf args h Q hc
  revert this; split <;> exact .inr

end LeanNative.Proofs.Continuity.DeleteContract
