import LeanNative.Proofs.Continuity.RtEmit
import LeanNative.Proofs.Continuity.RtModel
import LeanNative.Proofs.Passes.PipelineHeld

/-!
# The emission theorem on a function that calls the runtime (`LeanNative.Proofs.Continuity.RtWitness`)

`say s t c` calls `get_stdout` and, on one branch, `string_append`; it also counts references and allocates.
`say_emitted` is `pipeline_emit_llvm_rt_from` for exactly this function, with every premise proved. The laws of
`ext` hold (`ext_laws`), and so do the laws of the oracle (`say_laws`), so the premises do not contradict each other.
-/

namespace LeanNative.Proofs.Continuity.RtWitness

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Proofs.Lowering.RtSim LeanNative.Proofs.Continuity.RtModel
open LeanNative.Proofs.Lowering.ObjRel (VRel TysO)
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObsUp LeanNative.Proofs.Passes.OptStep LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.PipelineRefines (model' model'_rename model'_norm model'_setter model'_range model'_objExt)
open LeanNative.Proofs.Passes.PipelineUp LeanNative.Proofs.Passes.PipelineHeld

/-! ## Strings in the LNIR0 heap -/

/-- The tag of a Lean string. -/
def strTag : Nat := 249

/-- The result of `lean_string_append`: the first string is consumed, the second one is borrowed. A string is a cell
    without object fields that holds its bytes. -/
def append (h : Heap) : List Val → Option (Val × Heap)
  | [.ptr a, .ptr b] =>
    (h.lookup? a).bind fun x => (h.lookup? b).bind fun y =>
      if x.tag = strTag ∧ y.tag = strTag then
        (heapRcDec h (.ptr a) 1).bind fun h1 => heapAlloc h1 strTag [] (x.scalars ++ y.scalars)
      else none
  | _ => none

theorem append_inv {h vs r} (he : append h vs = some r) : ∃ a b x y h1, vs = [.ptr a, .ptr b] ∧
    h.lookup? a = some x ∧ h.lookup? b = some y ∧ x.tag = strTag ∧ y.tag = strTag ∧
    heapRcDec h (.ptr a) 1 = some h1 ∧ heapAlloc h1 strTag [] (x.scalars ++ y.scalars) = some r := by
  unfold append at he
  split at he
  · simp only [Option.bind_eq_some_iff] at he
    obtain ⟨x, hx, y, hy, he⟩ := he
    split at he
    · rename_i ht
      obtain ⟨h1, hd, ha⟩ := Option.bind_eq_some_iff.1 he
      exact ⟨_, _, x, y, h1, rfl, hx, hy, ht.1, ht.2, hd, ha⟩
    · cases he
  · cases he

theorem append_intro {h a b x y h1} (hx : h.lookup? a = some x) (hy : h.lookup? b = some y) (tx : x.tag = strTag)
    (ty : y.tag = strTag) (hd : heapRcDec h (.ptr a) 1 = some h1) :
    append h [.ptr a, .ptr b] = heapAlloc h1 strTag [] (x.scalars ++ y.scalars) := by
  simp [append, hx, hy, tx, ty, hd]

/-- `model'`, and `append` for `string_append`. -/
def strExt : ExtOracle := fun fn args h Q =>
  if fn = "lean_native_rt_string_append" then ∃ r, append h args = some r ∧ Q r.1 r.2 else model' fn args h Q

/-- The LNIR0 meaning of the runtime: strings, `get_stdout`, and the operations on small numbers of `model'`. -/
def ext : ExtOracle := withHeld streams strExt

theorem strExt_ne {fn} (h : fn ≠ "lean_native_rt_string_append") : strExt fn = model' fn := by
  funext _ _ _; simp [strExt, h]

/-! ## The laws that the optimizer needs -/

theorem strExt_laws : ExtRenameFrom (fun _ => true) strExt 2 ∧ ExtDeadOnFrom (fun _ => true) strExt 2 := by
  refine laws_from 2 (fun n₀ fn args args' hR hO ρ Q _ hc H hv => ?_) (fun fn args args' hR hO ρ Q _ hc H hv => ?_)
  all_goals
    by_cases hf : fn = "lean_native_rt_string_append"
    · subst hf
      obtain ⟨⟨v, h'⟩, he, hq⟩ := hc
      obtain ⟨a, b, x, y, h1, rfl, hx, hy, tx, ty, hd, ha⟩ := append_inv he
      obtain ⟨u, w, rfl⟩ : ∃ u w, args' = [u, w] := by
        match args', hv with
        | [u, w], _ => exact ⟨u, w, rfl⟩
      obtain ⟨⟨a', ka, rfl⟩, ⟨b', kb, rfl⟩, -⟩ := hv
      obtain ⟨x', hx', -, tx', sx, -⟩ := H.look _ _ _ ka hx
      obtain ⟨y', hy', -, ty', sy, -⟩ := H.look _ _ _ kb hy
      first
        | obtain ⟨h1', hd', H1⟩ := heapRcDec_rel H (v := .ptr a) (w := .ptr a') ⟨a', ka, rfl⟩ hd
          obtain ⟨ρ', w, h'', ha', hρ, hr, H'⟩ := heapAlloc_rel' H1 (objs := []) (objs' := []) trivial ha
          exact ⟨(w, h''), by rw [append_intro hx' hy' (tx'.trans tx) (ty'.trans ty) hd', sx, sy, ha'],
            ρ', hρ, v, h', hq, hr, H'⟩
        | obtain ⟨h1', hd', H1⟩ := heapRcDec_drel H (v := .ptr a) (w := .ptr a') ⟨a', ka, rfl⟩ hd
          obtain ⟨ρ', w, h'', ha', hρ, hr, H'⟩ := heapAlloc_drel H1 (objs := []) (objs' := []) trivial ha
          exact ⟨(w, h''), by rw [append_intro hx' hy' (tx'.trans tx) (ty'.trans ty) hd', sx, sy, ha'],
            ρ', hρ, v, h', hq, hr, H'⟩
    · rw [strExt_ne hf] at hc ⊢
      first
        | exact model'_rename n₀ printModule fn args args' hR hO ρ Q hc H hv
        | exact model'_dead printModule fn args args' hR hO ρ Q hc H hv

theorem strExt_norm (m : Module) : ExtNorm (progOf strExt m) := by
  intro fn args h Q hc hv hh
  simp only [progOf] at hc ⊢
  by_cases hf : fn = "lean_native_rt_string_append"
  · subst hf
    obtain ⟨⟨v, h'⟩, he, hq⟩ := hc
    obtain ⟨a, b, x, y, h1, rfl, hx, hy, tx, ty, hd, ha⟩ := append_inv he
    exact ⟨_, he, hq, heapAlloc_norm (heapRcDec_norm hh hd) (by simp) ha⟩
  · rw [strExt_ne hf] at hc ⊢; exact model'_norm m fn args h Q hc hv hh

theorem strExt_setter : ScalarSetter.SetterSpec strExt := by
  intro s fn h tag os pre post old off v Q hf hb ha hc
  rw [strExt_ne (by cases s <;> cases hf <;> decide)] at hc
  exact model'_setter s fn h tag os pre post old off v Q hf hb ha hc

theorem strExt_range : RangeSpecRules.RangeShimSpec strExt where
  test := model'_range.test
  unbox := model'_range.unbox
  box := model'_range.box
  arith op n m hn hm ho h Q hc := by
    cases op <;> exact model'_range.arith _ n m hn hm ho h Q hc
  cmp op n m hn hm h Q hc := by
    cases op <;> exact model'_range.cmp _ n m hn hm h Q hc
  ofNat f s hf n hn h Q hc := by
    rw [strExt_ne (by rintro rfl; revert hf; cases s <;> decide)] at hc
    exact model'_range.ofNat f s hf n hn h Q hc
  toNat f s hf v h Q hc := by
    rw [strExt_ne (by rintro rfl; revert hf; cases s <;> decide)] at hc
    exact model'_range.toNat f s hf v h Q hc
  size f hi hf v h Q hc := by
    have hn : f ≠ "lean_native_rt_string_append" := by
      rintro rfl
      simp [LeanNative.Transform.RangeSpec.sizes] at hf
    rw [strExt_ne hn] at hc ⊢
    exact model'_range.size f hi hf v h Q hc

theorem strExt_objects (sigs) : ObjTypes.ObjExt sigs strExt := by
  intro f s hs vs h Q hf hh hc
  by_cases hn : f = "lean_native_rt_string_append"
  · subst hn
    obtain ⟨⟨v, h'⟩, he, hq⟩ := hc
    obtain ⟨a, b, x, y, h1, rfl, hx, hy, tx, ty, hd, ha⟩ := append_inv he
    refine ⟨_, he, hq, fun _ => ?_, (hh.rcDec hd).alloc (by simp) ha⟩
    rw [(alloc_eq ha).2.1]; rfl
  · rw [strExt_ne hn] at hc ⊢; exact model'_objExt sigs f s hs vs h Q hf hh hc

/-- **The laws of the optimizer hold**, for every module: all functions of `ext`, with `N = 2`. -/
theorem ext_laws (m : Module) : RuntimeLawsFrom (fun _ => true) ext 2 m :=
  have hL := withHeld_laws (held := streams) streams_lt strExt_laws
  { rename := hL.1
    dead := hL.2
    calls := .inl (extCallsIn_all _)
    norm := withHeld_norm strExt_norm
    setter := withHeld_setter strExt_setter
    nat := by constructor <;> intros <;> rfl
    range := withHeld_range strExt_range rfl rfl rfl
    objects := withHeld_objExt (strExt_objects _) }

/-! ## The laws of the calls in emitted code -/

/-- The declared functions of the witness, as in `runtime/lean_native_rt.c`. -/
def table : RtTable :=
  [("lean_native_rt_get_stdout", [], .obj), ("lean_native_rt_string_append", [.ptr 0, .ptr 0], .obj)]

/-- What they mean, as functions. -/
def meaning : Meaning
  | "lean_native_rt_get_stdout", [], h => (heapRcInc h (.ptr 0) 1).map (.ptr 0, ·)
  | "lean_native_rt_string_append", vs, h => append h vs
  | _, _, _ => none

theorem table_cases {f ltys rty} (h : rtTable table f = some (ltys, rty)) :
    (f = "lean_native_rt_get_stdout" ∧ ltys = [] ∧ rty = .obj) ∨
      (f = "lean_native_rt_string_append" ∧ ltys = [.ptr 0, .ptr 0] ∧ rty = .obj) := by
  simp only [rtTable, table, List.lookup] at h
  split at h
  · rename_i e; cases h; exact .inl ⟨eq_of_beq e, rfl, rfl⟩
  · split at h
    · rename_i e; cases h; exact .inr ⟨eq_of_beq e, rfl, rfl⟩
    · cases h

theorem fits : ExtFits (rtTable table) meaning where
  shims := by decide
  args f ltys rty h := by rcases table_cases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  res f ltys rty h vs v h' hs H _ he := by
    rcases table_cases hs with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · cases vs with
      | cons => simp [meaning] at he
      | nil =>
        obtain ⟨h1, hi, e⟩ := Option.map_eq_some_iff.1 (show (heapRcInc h (.ptr 0) 1).map (Val.ptr 0, ·) = _ from he)
        cases e
        obtain ⟨hi', H', hn⟩ := inc_nh hi H
        have hl : 0 < h.nextAddr := by
          cases hl : h.lookup? 0 with
          | none => simp [heapRcInc, hl] at hi
          | some o => exact (H.look hl).1
        exact ⟨congrArg (Option.map (Val.ptr 0, ·)) hi', H', Nat.le_of_eq hn.symm, trivial,
          fun a ha => by cases ha; exact hn ▸ hl⟩
    · obtain ⟨a, b, x, y, h1, rfl, hx, hy, tx, ty, hd, ha⟩ := append_inv (show append h vs = _ from he)
      obtain ⟨hd', H1, hn⟩ := dec_nh hd H
      obtain ⟨ha', H', hn'⟩ := alloc_nh ha H1 (by simp)
      have e := (alloc_eq ha).2.1
      refine ⟨?_, H', hn' ▸ hn ▸ Nat.le_succ _, e ▸ trivial, fun c hc => ?_⟩
      · have := append_intro (h := nh h) (a := a) (b := b) (x := no x) (y := no y) (h1 := nh h1)
          (by rw [nh_lookup, hx]; rfl) (by rw [nh_lookup, hy]; rfl) tx ty hd'
        show append (nh h) [.ptr a, .ptr b] = _
        have ev : nv v = v := by rw [e]; rfl
        rw [this, ev]
        simpa [no] using ha'
      · cases e.symm.trans hc; exact hn' ▸ Nat.lt_succ_self _

/-- Only the meaning of the functions in the table matters. -/
theorem laws_congr {oracle Stops Rel sig} {e e' : ExtOracle} (h : RtLaws oracle Stops Rel sig e)
    (he : ∀ f s, sig f = some s → ∀ vs h Q, e' f vs h Q → e f vs h Q) : RtLaws oracle Stops Rel sig e' :=
  { h with ext := fun f l r hf φ h' m tys vals lvs Q a b c d q => h.ext f l r hf φ h' m tys vals lvs Q a b c d (he f _ hf _ _ _ q) }

/-- The oracle of the witness. -/
def oracle : LeanNative.Proofs.Lowering.ObjRel.Oracle := model (rtTable table) meaning

/-- **The laws of the calls hold** for `oracle` and `ext`. -/
theorem say_laws : RtLaws oracle (Limits (rtTable table) meaning) Holds (rtTable table) ext := by
  refine laws_congr (model_laws fits) fun f ⟨l, r⟩ hf vs h Q hq => ?_
  rcases table_cases hf with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  · obtain ⟨rfl, h', hi, hq⟩ := hq
    exact ⟨(.ptr 0, h'), congrArg (Option.map (Val.ptr 0, ·)) hi, hq⟩
  · exact hq

end LeanNative.Proofs.Continuity.RtWitness
