import LeanNative.Proofs.Continuity.RtEmit
import LeanNative.Proofs.Continuity.RtModel
import LeanNative.Proofs.Lowering.RtReads
import LeanNative.Proofs.Par.ParCheck
import LeanNative.Proofs.Passes.PipelineHeld

/-!
# The emission theorem on a function that calls the runtime (`LeanNative.Proofs.Continuity.RtWitness`)

`say s t c` calls `get_stdout` and, on one branch, `string_append`; it also counts references and allocates.
`say_emitted` is `pipeline_emit_llvm_rt_from` for exactly this function, with every premise proved. The laws of
`ext` hold (`ext_laws`), and so do the laws of the oracle (`say_laws`), so the premises do not contradict each other.
The counts of the run agree with those of C (`Counts`, `say_keeps`), and it reads no field (`say_reads`).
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
    without object fields that holds its bytes. There is no rule for one exclusive string as both arguments: C would read
    the second one after it changed or freed the first, and asserts `s1 != s2` there. -/
def append (h : Heap) : List Val → Option (Val × Heap)
  | [.ptr a, .ptr b] =>
    (h.lookup? a).bind fun x => (h.lookup? b).bind fun y =>
      if x.tag = strTag ∧ y.tag = strTag ∧ (a = b → x.rc ≠ 1) then
        (dec1 h (.ptr a)).bind fun h1 => heapAlloc h1 strTag [] (x.scalars ++ y.scalars)
      else none
  | _ => none

theorem append_inv {h vs r} (he : append h vs = some r) : ∃ a b x y h1, vs = [.ptr a, .ptr b] ∧
    h.lookup? a = some x ∧ h.lookup? b = some y ∧ x.tag = strTag ∧ y.tag = strTag ∧ (a = b → x.rc ≠ 1) ∧
    heapRcDec h (.ptr a) 1 = some h1 ∧ heapAlloc h1 strTag [] (x.scalars ++ y.scalars) = some r := by
  unfold append at he
  split at he
  · simp only [dec1_eq, Option.bind_eq_some_iff] at he
    obtain ⟨x, hx, y, hy, he⟩ := he
    split at he
    · rename_i ht
      obtain ⟨h1, hd, ha⟩ := Option.bind_eq_some_iff.1 he
      exact ⟨_, _, x, y, h1, rfl, hx, hy, ht.1, ht.2.1, ht.2.2, hd, ha⟩
    · cases he
  · cases he

theorem append_intro {h a b x y h1} (hx : h.lookup? a = some x) (hy : h.lookup? b = some y) (tx : x.tag = strTag)
    (ty : y.tag = strTag) (hs : a = b → x.rc ≠ 1) (hd : heapRcDec h (.ptr a) 1 = some h1) :
    append h [.ptr a, .ptr b] = heapAlloc h1 strTag [] (x.scalars ++ y.scalars) := by
  unfold append; simp only [dec1_eq, hx, hy, tx, ty, hd, Option.bind_some, true_and]; rw [ite_eq_left hs]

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
      obtain ⟨a, b, x, y, h1, rfl, hx, hy, tx, ty, hs, hd, ha⟩ := append_inv he
      obtain ⟨u, w, rfl⟩ : ∃ u w, args' = [u, w] := by
        match args', hv with
        | [u, w], _ => exact ⟨u, w, rfl⟩
      obtain ⟨⟨a', ka, rfl⟩, ⟨b', kb, rfl⟩, -⟩ := hv
      obtain ⟨x', hx', rx, tx', sx, -⟩ := H.look _ _ _ ka hx
      obtain ⟨y', hy', -, ty', sy, -⟩ := H.look _ _ _ kb hy
      have hs' : a' = b' → x'.rc ≠ 1 := fun e => rx ▸ hs (by
        first
          | exact H.inj _ _ _ ka (e ▸ kb)
          | exact H.inj _ _ _ (by simp [Heap.isLive, hx]) (by simp [Heap.isLive, hy]) ka (e ▸ kb))
      first
        | obtain ⟨h1', hd', H1⟩ := heapRcDec_rel H (v := .ptr a) (w := .ptr a') ⟨a', ka, rfl⟩ hd
          obtain ⟨ρ', w, h'', ha', hρ, hr, H'⟩ := heapAlloc_rel' H1 (objs := []) (objs' := []) trivial ha
          exact ⟨(w, h''), by rw [append_intro hx' hy' (tx'.trans tx) (ty'.trans ty) hs' hd', sx, sy, ha'],
            ρ', hρ, v, h', hq, hr, H'⟩
        | obtain ⟨h1', hd', H1⟩ := heapRcDec_drel H (v := .ptr a) (w := .ptr a') ⟨a', ka, rfl⟩ hd
          obtain ⟨ρ', w, h'', ha', hρ, hr, H'⟩ := heapAlloc_drel H1 (objs := []) (objs' := []) trivial ha
          exact ⟨(w, h''), by rw [append_intro hx' hy' (tx'.trans tx) (ty'.trans ty) hs' hd', sx, sy, ha'],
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
    obtain ⟨a, b, x, y, h1, rfl, hx, hy, tx, ty, hs, hd, ha⟩ := append_inv he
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
    obtain ⟨a, b, x, y, h1, rfl, hx, hy, tx, ty, hs, hd, ha⟩ := append_inv he
    refine ⟨_, he, hq, fun _ => ?_, (hh.rcDec hd).alloc (by simp) ha⟩
    rw [(alloc_eq ha).2.1]; rfl
  · rw [strExt_ne hn] at hc ⊢; exact model'_objExt sigs f s hs vs h Q hf hh hc

theorem strExt_array : LeanNative.Proofs.Passes.ArrayShim.ArrayShimSpec strExt :=
  LeanNative.Proofs.Passes.ArrayShim.spec_of_disjoint fun fn args h Q hMem hc => by
    have hn : fn ≠ "lean_native_rt_string_append" := by
      rintro rfl
      exact absurd hMem (by decide)
    rw [strExt_ne hn] at hc
    unfold model' at hc
    split at hc <;> first | exact hc.elim | exact absurd hMem (by decide)

/-- **The laws of the optimizer hold**, for every module: all functions of `ext`, with `N = 2`. -/
theorem ext_laws (m : Module) : RuntimeLawsFrom (fun _ => true) ext 2 m :=
  have hL := withHeld_laws (held := streams) streams_lt strExt_laws
  { rename := hL.1
    dead := hL.2
    calls := .inl (extCallsIn_all _)
    norm := withHeld_norm strExt_norm
    setter := withHeld_setter strExt_setter
    array := withHeld_array strExt_array rfl rfl rfl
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

theorem fits : ExtFits 2 (rtTable table) meaning where
  shims := by decide
  args f ltys rty h := by rcases table_cases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  res f ltys rty r n h vs v h' hs H hx _ he := by
    rcases table_cases hs with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · cases vs with
      | cons => simp [meaning] at he
      | nil =>
        obtain ⟨h1, hi, e⟩ := Option.map_eq_some_iff.1 (show (heapRcInc h (.ptr 0) 1).map (Val.ptr 0, ·) = _ from he)
        cases e
        obtain ⟨hi', S⟩ := inc_nh hi H
        have hl : 0 < h'.nextAddr := by rw [S.next]; exact Nat.lt_of_lt_of_le (by decide) hx.1
        have e0 : nv r (.ptr 0) = .ptr 0 := congrArg Val.ptr (hx.2 0 (by decide))
        refine ⟨r, n, ?_, S.to, trivial, fun a ha => by cases ha; exact hl⟩
        rw [e0] at hi' ⊢
        exact congrArg (Option.map (Val.ptr 0, ·)) hi'
    · obtain ⟨a, b, x, y, h1, rfl, ha, hb, ta, tb, hs, hd, hc⟩ := append_inv (show append h vs = _ from he)
      obtain ⟨hd', S⟩ := dec_nh hd H
      obtain ⟨rfl, hn, H', e⟩ := alloc_nh hc S.inv (by simp) (Nat.lt_succ_self n) (Nat.le_succ n)
        fun c hc => Nat.ne_of_lt (S.inv.blocks _ (S.inv.cells c hc).1)
      have e0 : nv (put r h1.nextAddr n) (.ptr h1.nextAddr) = .ptr n := congrArg Val.ptr (put_self r _ n)
      refine ⟨_, _, ?_, ⟨H', Nat.le_refl _, by rw [hn, S.next]; exact Nat.le_succ _, fun a ha => put_lt r (S.next ▸ ha),
          by rw [hn, S.next]; exact Nat.le_of_eq (Nat.succ_add_eq_add_succ _ _)⟩,
        trivial, by rintro _ ⟨⟩; rw [hn]; exact Nat.lt_succ_self _⟩
      rw [e, e0]
      refine (append_intro (H.read ha) (H.read hb) ta tb (fun e => hs (H.at ha _ (mem_of_lookup hb) e.symm).symm) hd').trans ?_
      simp [heapAlloc, no, nh, Heap.writeCell, ScalarLayout.layout_append]

/-- Only the meaning of the functions in the table matters. -/
theorem laws_congr {o Stops Safe Pre Rel sig} {e e' : ExtOracle} (h : RtLawsOn o Stops Safe Pre Rel sig e)
    (he : ∀ f s, sig f = some s → ∀ vs h Q, e' f vs h Q → e f vs h Q) : RtLawsOn o Stops Safe Pre Rel sig e' :=
  { h with ext := fun f l r hf => ObeysOn.weaken (h.ext f l r hf) fun vs h Q q => ⟨he f _ hf vs h Q q.1, q.2⟩ }

theorem ext_meaning : ∀ f s, rtTable table f = some s → ∀ vs h Q, ext f vs h Q → semOf meaning f vs h Q := by
  intro f ⟨l, r⟩ hf vs h Q hq
  rcases table_cases hf with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  · obtain ⟨rfl, h', hi, hq⟩ := hq
    exact ⟨(.ptr 0, h'), congrArg (Option.map (Val.ptr 0, ·)) hi, hq⟩
  · exact hq

/-- The oracle of the witness. -/
def oracle : LeanNative.Proofs.Lowering.ObjRel.Oracle := model (rtTable table) meaning

/-- The heaps whose counts say the same as those of `lean.h`. The streams at 0 and 1 are persistent objects and have the
mark. The count of any other cell is below `2 ^ 31`: a greater one does not fit into the `int` of C. The next free address
is at most `2 ^ 60`. -/
def Counts : SafeHeap := fun h =>
  h.nextAddr ≤ 2 ^ 60 ∧ ∀ c ∈ h.cells, (c.2.pers = false → c.2.rc < 2 ^ 31) ∧ (c.1 < 2 → c.2.pers = true)

/-- **The laws of the calls hold** for `oracle` and `ext`, for all heaps, and no call may stop. -/
theorem say_laws : RtLaws oracle (fun _ _ _ => False) Counts (Holds 2) (rtTable table) ext :=
  laws_congr (model_laws_small fits fun _ h => h.1) ext_meaning

/-! ## The function and its runs in LNIR0 -/

/-- `say s t c`: for `c = 0` the triple of `stdout`, `s` and `s` again; otherwise `stdout` and `s ++ t`. -/
def sayDecl : Decl :=
  { name := "say", params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }, { id := 2, ty := .scalar .i8 }],
    retTy := .obj, body :=
      .call 3 .obj "lean_native_rt_get_stdout" [] <|
      .cases 2 [.litAlt (.word .i8 0) <|
        .rcInc 0 1 <| .rcDec 1 1 <| .alloc 4 1 [3, 0, 0] [] (.ret 4)] <| some <|
        .call 5 .obj "lean_native_rt_string_append" [0, 1] <| .rcDec 1 1 <| .alloc 6 0 [3, 5] [] (.ret 6) }

def sayModule : Module := { moduleName := "say", decls := [sayDecl] }

/-- The bytes of a string, as scalar fields. -/
def bytes (xs : List (BitVec 8)) : List (ScalarTy × BitVec 64) := xs.map fun b => (.i8, b.setWidth 64)

/-- The two streams at 0 and 1, which are persistent objects, and the strings `xs` and `ys` at 2 and 3. -/
def heap (xs ys : List (BitVec 8)) : Heap :=
  { cells := [(0, { rc := 2, tag := 0, objs := [], scalars := [(.i64, 1)], pers := true }),
      (1, { rc := 2, tag := 0, objs := [], scalars := [(.i64, 2)], pers := true }),
      (2, { rc := 1, tag := strTag, objs := [], scalars := bytes xs }),
      (3, { rc := 1, tag := strTag, objs := [], scalars := bytes ys })], nextAddr := 4 }

def out : ValTree := .node 0 [] [(.i64, 1)]
def str (xs : List (BitVec 8)) : ValTree := .node strTag [] (bytes xs)

/-- What `say` returns. -/
def result (xs ys : List (BitVec 8)) (c : BitVec 8) : ValTree :=
  if c = 0 then .node 1 [out, str xs, str xs] [] else .node 0 [out, str (xs ++ ys)] []

/-- The arguments of a call of `say`. -/
def args (c : BitVec 8) : List Val := [.ptr 2, .ptr 3, .word .i8 (c.setWidth 64)]
def env (c : BitVec 8) : VarEnv := [(2, .word .i8 (c.setWidth 64)), (1, .ptr 3), (0, .ptr 2)]

theorem word_ne {c : BitVec 8} : c ≠ 0 → (Val.word .i8 0#64 == Val.word .i8 (c.setWidth 64)) = false := by
  revert c; decide +kernel

theorem say_ref (xs ys : List (BitVec 8)) (c : BitVec 8) :
    OmniEval (progOf ext sayModule) (env c) [] (heap xs ys) sayDecl.body
      fun v h => denote h v = some (result xs ys c) := by
  refine .callExtern (argVals := []) rfl rfl ⟨rfl, _, rfl, rfl, rfl⟩
    (Qmid := fun v h => v = .ptr 0 ∧ heapRcInc (heap xs ys) (.ptr 0) 1 = some h) ?_
  rintro _ h ⟨rfl, hi⟩
  cases hi
  by_cases hc : c = 0
  · subst hc
    refine .cases rfl rfl (.rcInc rfl rfl (.rcDec rfl (by
      simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell, heap]
      rfl) ?_))
    refine .alloc rfl rfl rfl (.ret rfl rfl ?_)
    simp [result, out, str, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.writeCell]
  · refine .cases rfl (env' := (3, .ptr 0) :: env c) (branch := .call 5 .obj "lean_native_rt_string_append" [0, 1] <|
      .rcDec 1 1 <| .alloc 6 0 [3, 5] [] (.ret 6)) ?_ ?_
    · exact ite_eq_right (by rw [show evalLit (Lit.word .i8 0).normalized = .word .i8 0#64 from rfl, word_ne hc]; decide)
    · refine .callExtern (argVals := [.ptr 2, .ptr 3]) rfl rfl (Qmid := fun v h => v = .ptr 4 ∧ h = _) ⟨(.ptr 4, _), by
        simp [append, dec1_eq, heapAlloc, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell, heap]
        rfl, rfl, rfl⟩ ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine .rcDec rfl (by
        simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell]
        rfl) ?_
      refine .alloc rfl rfl rfl (.ret rfl rfl ?_)
      simp [result, out, str, bytes, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.writeCell]
      exact hc

/-- **The run of `say` stays in `Counts`**, in every module `o` whose only function is `say`. -/
theorem say_keeps {o : Module} (ho : o.decls.map (·.name) = ["say"]) (xs ys : List (BitVec 8)) (c : BitVec 8) :
    Keeps Counts (progOf ext o) (env c) (heap xs ys) sayDecl.body := by
  have no {f : String} (hf : "say" ≠ f) : (progOf ext o).decls.find? (·.name == f) = none := by
    refine List.find?_eq_none.2 fun d hd => ?_
    have h1 : d.name ∈ o.decls.map (·.name) := List.mem_map.2 ⟨d, hd, rfl⟩
    rw [ho, List.mem_singleton] at h1
    simp [h1, hf]
  refine keepsN_keeps (n := 8) (.callExtern (by simp [Counts, heap]) (no (by decide)) fun vals Q hv hq => ?_)
  refine ⟨fun v h => v = .ptr 0 ∧ heapRcInc (heap xs ys) (.ptr 0) 1 = some h, ⟨hq.1, _, rfl, rfl, rfl⟩, ?_⟩
  rintro _ h ⟨rfl, hi⟩
  obtain ⟨-, h2, hi', hq⟩ := hq
  cases hi.symm.trans hi'
  refine ⟨hq, ?_⟩
  clear hq hi'
  cases hi
  refine .cases (by simp [Counts, Heap.writeCell, heap]) fun v env' b hv hm => ?_
  cases hv
  by_cases hc : c = 0
  · subst hc
    cases hm
    refine .rcInc (by simp [Counts, Heap.writeCell, heap]) fun v h' hv hi => ?_
    cases hv; cases hi
    refine ⟨by simp [Counts, Heap.writeCell, heap], .rcDec (by simp [Counts, Heap.writeCell, heap]) fun v h' hv hi => ?_⟩
    cases hv
    simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell, heap] at hi
    subst hi
    refine ⟨by simp [Counts], .alloc (by simp [Counts]) fun vals ps v h' hv hp ha => ?_⟩
    cases hv; cases hp
    simp [heapAlloc, Heap.writeCell, valWellFormed] at ha
    obtain ⟨-, rfl, rfl⟩ := ha
    exact .ret (by simp [Counts]) fun _ _ => trivial
  · have hm' := (ite_eq_right (c := (Val.word .i8 0#64 == Val.word .i8 (c.setWidth 64)) = true)
      (by rw [word_ne hc]; decide)).symm.trans hm
    cases hm'
    refine .callExtern (by simp [Counts, Heap.writeCell, heap]) (no (by decide)) fun vals Q hv hq => ?_
    cases hv
    obtain ⟨⟨v, h1⟩, ha, hq⟩ := hq
    refine ⟨fun w h => w = v ∧ h = h1, ⟨_, ha, rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨hq, ?_⟩
    clear hq
    simp [append, dec1_eq, heapAlloc, heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell, heap] at ha
    obtain ⟨rfl, rfl⟩ := ha
    refine .rcDec (by simp [Counts]) fun v h' hv hi => ?_
    cases hv
    simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell] at hi
    subst hi
    refine ⟨by simp [Counts], .alloc (by simp [Counts]) fun vals ps v h' hv hp ha => ?_⟩
    cases hv; cases hp
    simp [heapAlloc, Heap.writeCell, valWellFormed] at ha
    obtain ⟨-, rfl, rfl⟩ := ha
    exact .ret (by simp [Counts]) fun _ _ => trivial

/-- The declared functions that the witnesses call. -/
def called (f : String) : Bool := f == "lean_native_rt_get_stdout" || f == "lean_native_rt_string_append"

/-- The assumption on the declared functions holds for `ext`: a constructor object stays one. -/
theorem ext_tags : ExtTags called ext := by
  intro f vals h Q hf hL hx
  simp only [called, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with rfl | rfl
  · obtain ⟨rfl, h', hi, hq⟩ : vals = [] ∧ ∃ h', heapRcInc h (.ptr 0) 1 = some h' ∧ Q (.ptr 0) h' := hx
    refine ⟨fun v1 h1 => v1 = .ptr 0 ∧ h1 = h', ⟨rfl, _, hi, rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨hq, (TagsKept.refl hL).inc hi⟩
  · obtain ⟨⟨v, h'⟩, he, hq⟩ : ∃ r, append h vals = some r ∧ Q r.1 r.2 := hx
    refine ⟨fun v1 h1 => v1 = v ∧ h1 = h', ⟨_, he, rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨a, b, x, y, h1, rfl, -, -, -, -, -, hd, ha⟩ := append_inv he
    exact ⟨hq, (((TagsKept.refl hL).dec hd).alloc ha).1⟩

theorem heap_cells {xs ys p} (h : p ∈ (heap xs ys).cells) : p.1 < 4 ∧ p.2.objs = [] := by
  simp only [heap, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

/-- Every live address of the start heap is below the next free one. -/
theorem heap_below (xs ys : List (BitVec 8)) : LiveBelow (heap xs ys) :=
  fun _ _ e => (heap_cells (lookup_mem e)).1

/-- **The run of `say` reads no field**, in every module `o` whose only function is `say`. -/
theorem say_reads {o : Module} (ho : o.decls.map (·.name) = ["say"]) (xs ys : List (BitVec 8)) (c : BitVec 8) :
    ReadsCtors (progOf ext o) (env c) (heap xs ys) sayDecl.body := by
  refine reads_of_known (ok := called) (fun f d hd hf => ?_) (ext_tags.mono fun f hf => (Bool.and_eq_true_iff.1 hf).1)
    (by decide +kernel) (heap_below xs ys)
  have h1 : d.name ∈ o.decls.map (·.name) := List.mem_map.2 ⟨d, List.mem_of_find?_eq_some hd, rfl⟩
  have h2 := List.find?_some hd
  replace h2 := beq_iff_eq.1 h2
  rw [ho, List.mem_singleton] at h1
  rw [← h2, h1] at hf
  exact absurd hf (by decide)

/-- The conversion of an `i64` is in the fragment, to the same width and to a narrower one. From another type it is not. -/
example : rtCode ⟨fun _ => none, fun _ => none⟩ (.scalar .usize) [(0, .scalar .i64)] []
      (.letOp 1 (.scalar .usize) (.trunc .i64 .usize) [0] (.ret 1)) = true ∧
    rtCode ⟨fun _ => none, fun _ => none⟩ (.scalar .i8) [(0, .scalar .i64)] []
      (.letOp 1 (.scalar .i8) (.trunc .i64 .i8) [0] (.ret 1)) = true ∧
    rtCode ⟨fun _ => none, fun _ => none⟩ (.scalar .i8) [(0, .scalar .i32)] []
      (.letOp 1 (.scalar .i8) (.trunc .i32 .i8) [0] (.ret 1)) = false := by decide +kernel

/-- The decided conditions of the theorem. -/
theorem say_ok : rtEmitOK "say" sayModule [] ["say"] table .x86_64 = true := by decide +kernel

theorem env_cases {c x v} (h : (env c).lookup? x = some v) :
    (x = 2 ∧ v = .word .i8 (c.setWidth 64)) ∨ (x = 1 ∧ v = .ptr 3) ∨ (x = 0 ∧ v = .ptr 2) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := List.find?_some hp
  replace he := beq_iff_eq.mp he
  have := List.mem_of_find?_eq_some hp
  simp only [env, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl
  · exact .inl ⟨he.symm, rfl⟩
  · exact .inr (.inl ⟨he.symm, rfl⟩)
  · exact .inr (.inr ⟨he.symm, rfl⟩)

theorem word_norm (c : BitVec 8) : ScalarTy.i8.clamp (c.setWidth 64) = c.setWidth 64 := by
  revert c; decide +kernel

/-- The start state is one that the optimizer theorem allows. -/
theorem say_adm (xs ys : List (BitVec 8)) (c : BitVec 8) :
    startsFrom 2 startAdm "say" sayDecl.params [] (env c) (heap xs ys) := by
  have hc : ∀ c ∈ (heap xs ys).cells, c.2.objs = [] := fun c h => (heap_cells h).2
  have hm : ∀ x ∈ sayDecl.params.map (·.id), x = 0 ∨ x = 1 ∨ x = 2 := by simp [sayDecl]
  refine ⟨⟨fun x v hx => ?_, ⟨⟨by unfold CellsPos; intro c h; simp only [heap, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> exact Nat.le_refl _,
    by unfold KeysNodup; show [0, 1, 2, 3].Nodup; decide, fun a ha => ?_,
    fun a o ho b hb => ?_⟩, fun x a hx => ?_, by simp, ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, fun c h v hv => ?_⟩,
    show 2 ≤ 4 by decide⟩
  · rcases env_cases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [sayDecl]
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    exact (heap_cells (lookup_mem ho)).1
  · rw [hc _ (lookup_mem ho)] at hb; cases hb
  · rcases env_cases hx with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    · show 3 < 4; decide
    · show 2 < 4; decide
  · intro p hp
    simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact word_norm c
    · trivial
    · trivial
  · intro c h v hv; rw [hc c h] at hv; cases hv
  · rcases hm x hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · replace hx : x ∈ [1, 0] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  · rw [hc c h] at hv; cases hv

theorem obsUp_tree (t : ValTree) : ObsUp [] fun v h => denote h v = some t := fun _ _ _ _ h hq => h.1 t hq

/-! ## The emitted function -/

/-- The memory of the model at the call. -/
def mem (xs ys : List (BitVec 8)) : ByteMem := enc (nh id 4 (heap xs ys))

/-- The LLVM arguments of a call of `say`. -/
def llArgs (c : BitVec 8) : List LLVMVal := [.ptr 24, .ptr 32, .bits .i8 c]

theorem say_at (xs ys : List (BitVec 8)) : At 2 id 4 at8 (heap xs ys) (mem xs ys) where
  map := rfl
  mem := rfl
  inv := ⟨by unfold KeysNodup; show [0, 1, 2, 3].Nodup; decide,
    fun c hc => ⟨(heap_cells hc).1, fun v hv => by rw [(heap_cells hc).2] at hv; cases hv⟩, fun _ _ _ _ e => e, fun _ h => h⟩
  room := by decide
  size := Nat.le_refl 4
  fixed := ⟨show 2 ≤ 4 by decide, fun _ _ => rfl⟩

theorem say_mem (xs ys : List (BitVec 8)) : Holds 2 at8 (heap xs ys) (mem xs ys) := ⟨_, _, say_at xs ys⟩

/-- **All laws hold together, and no call may stop.** One relation `Pre` and one oracle meet every law with
`Stops := False`, whatever `Safe` is, and `Pre` holds for the heap with the streams `stdout` and `stderr` and two strings of any length. A
law speaks here about each call that starts in `Pre`: a heap that leaves one block free (`Free`). `say_laws` has no such
restriction, but its `Safe` bounds the number of objects. -/
theorem laws_together : (∀ Safe, RtLawsOn oracle (fun _ _ _ => False) Safe (Free 2) (Holds 2) (rtTable table) ext) ∧
    ∀ xs ys, Free 2 at8 (heap xs ys) (mem xs ys) :=
  ⟨fun Safe => laws_congr (model_laws_free fits Safe) ext_meaning, fun xs ys => ⟨_, _, say_at xs ys, by decide⟩⟩

/-- **The theorem, applied to `say`.** The compiler emits text for the module, the text parses, and its function `say`
    returns what the LNIR0 function returns before optimization: for all strings `xs` and `ys` and every `c`. No
    call may stop. -/
theorem say_emitted : ∃ llText llEmit fnEmit,
    emitModuleLLVMExtAttr? (selected "say" sayModule [] .x86_64) .x86_64 = some llText ∧
    parseModule llText = some llEmit ∧ llEmit.fns.find? (·.name == "say") = some fnEmit ∧
    ∀ xs ys c, RunsTo llEmit oracle (fun _ _ _ => False) fnEmit (llArgs c) (mem xs ys) []
      (Good (Holds 2) .obj at8 (heap xs ys)
        fun v h => denote h v = some (result xs ys c)) := by
  obtain ⟨-, llText, llEmit, hEmit, hParse, -, H⟩ :=
    pipeline_emit_llvm_rt_from (ext_laws sayModule) "say" [] ["say"] table .x86_64 say_ok say_laws
  obtain ⟨d', fnEmit, -, h2, -, hf, run⟩ := H "say" sayDecl rfl (by simp)
  have hr : d'.retTy = .obj := by
    rw [← optimizeModuleCore_eq] at h2
    have : ((optimizeModuleCore sayModule).findDecl? "say").map (·.retTy) = some .obj := by decide +kernel
    rw [h2] at this
    exact Option.some.inj this
  have hb : d'.body = sayDecl.body := by
    rw [← optimizeModuleCore_eq] at h2
    have : ((optimizeModuleCore sayModule).findDecl? "say").any (Code.exactEq ·.body sayDecl.body) = true := by
      decide +kernel
    rw [h2] at this
    exact Code.exactEq_sound _ _ this
  have ho : (optimizeModule sayModule).1.decls.map (·.name) = ["say"] := by
    rw [← optimizeModuleCore_eq]; decide +kernel
  refine ⟨llText, llEmit, fnEmit, hEmit, hParse, hf, fun xs ys c => hr ▸ ?_⟩
  refine run [] (env c) (heap xs ys) _ (args c) (llArgs c) at8 (mem xs ys) [] (say_adm xs ys c) (obsUp_tree _) rfl
    ⟨?_, ?_, ⟨?_, ?_⟩, trivial⟩ ?_ (say_mem xs ys) (say_ref xs ys c)
    (hb ▸ say_keeps ho xs ys c) (hb ▸ say_reads ho xs ys c)
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    show LLVMVal.bits .i8 c = .bits .i8 (BitVec.ofNat 8 (c.setWidth 64).toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  · exact word_norm c
  · intro v hv a ha
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst ha
    rcases hv with h | h | h <;> cases h
    · show 2 < 4; decide
    · show 3 < 4; decide

/-- The run of the emitted text with call depth and block count `k`. -/
def emittedRun (k : Nat) (xs ys : List (BitVec 8)) (c : BitVec 8) : Option CalleeRes := do
  let ll ← parseModule (← emitModuleLLVMExtAttr? (selected "say" sayModule [] .x86_64) .x86_64)
  let fn ← ll.fns.find? (·.name == "say")
  let entry ← fn.blocks.head?
  let σ ← bindArgs { mem := mem xs ys, globals := [] } fn.params (llArgs c)
  return execBlockBy (Calls ll oracle k) fn k σ entry

/-- **The emitted function returns**, for all strings and every `c`, from some call depth on, and the result stands for the
    tree that the LNIR0 function returns. -/
theorem say_returns (xs ys : List (BitVec 8)) (c : BitVec 8) :
    ∃ k lv m v h φ, (∀ n, k ≤ n → emittedRun n xs ys c = some (.returned (some lv) m)) ∧
      denote h v = some (result xs ys c) ∧ Holds 2 φ h m ∧ VRel φ .obj v lv := by
  obtain ⟨llText, ll, fn, h1, h2, h3, H⟩ := say_emitted
  obtain ⟨entry, rest, σ, h4, h5, hr⟩ := H xs ys c
  obtain ⟨T, out, hG, k, hk⟩ := hr.result
  rcases hG with ⟨-, lv, m, v, h', φ', rfl, hq, ha, hv, -⟩ | ⟨-, _, _, _, _, _, hs⟩
  · exact ⟨k, lv, m, v, h', φ', fun n hn => by simp [emittedRun, h1, h2, h3, h4, h5, show execBlockBy (Calls ll oracle n) fn n σ entry = _ from congrArg Prod.snd (hk n n hn hn)], hq, ha.rel, hv⟩
  · exact hs.elim

/-- The run returned a value. -/
def returns : Option CalleeRes → Bool
  | some (.returned (some _) _) => true
  | _ => false

/-- The kernel runs both branches of the emitted text, for the strings `h` and `i`: a depth of 9 is enough. -/
theorem say_runs : returns (emittedRun 9 [104] [105] 0) = true ∧ returns (emittedRun 9 [104] [105] 1) = true := by
  decide +kernel

/-- The names of the functions for which the emitted code of `say` asks the oracle, in order. -/
def emittedCalls (k : Nat) (xs ys : List (BitVec 8)) (c : BitVec 8) : Option (List String) := do
  let ll ← parseModule (← emitModuleLLVMExtAttr? (selected "say" sayModule [] .x86_64) .x86_64)
  let fn ← ll.fns.find? (·.name == "say")
  let entry ← fn.blocks.head?
  let σ ← bindArgs { mem := mem xs ys, globals := [] } fn.params (llArgs c)
  return (runBlock ll fn σ entry oracle k k).1.map (·.1)

/-- The kernel computes the trace of both branches, for the strings `h` and `i`. `ctor_set` is there once for each field. -/
theorem say_calls :
    emittedCalls 9 [104] [105] 0 = some (["get_stdout", "inc", "dec", "alloc_ctor", "ctor_set", "ctor_set",
      "ctor_set"].map ("lean_native_rt_" ++ ·)) ∧
    emittedCalls 9 [104] [105] 1 = some (["get_stdout", "string_append", "dec", "alloc_ctor", "ctor_set",
      "ctor_set"].map ("lean_native_rt_" ++ ·)) := by decide +kernel

/-! ## Rejections: each premise, broken -/

/-- One exclusive string as both arguments of `string_append` has no rule; a string with two references has one. -/
theorem rejects_alias : append (heap [] []) [.ptr 2, .ptr 2] = none ∧
    (append ((heap [] []).writeCell 2 { rc := 2, tag := strTag, objs := [], scalars := [] }) [.ptr 2, .ptr 2]).isSome = true := by
  decide +kernel

/-- A module with one function `f` of an object and a `u64`. -/
def oneFn (body : Code) (name : String := "f") : Module :=
  { moduleName := "m", decls := [
    { name := name, params := [{ id := 0, ty := .obj }, { id := 1, ty := .scalar .i64 }], retTy := .obj, body := body }] }

/-- The check, for `f` alone. -/
def emitsOK (m : Module) (T : List String := ["f"]) (sig : RtTable := table) (fb : List (String × String) := []) : Bool :=
  rtEmitOK "m" m fb T sig .x86_64

/-- The modules below differ from this one in one place. -/
theorem accepts_append : emitsOK (oneFn (.call 2 .obj "lean_native_rt_string_append" [0, 0] (.ret 2))) = true := by
  decide +kernel

/-- An argument has the wrong type. -/
theorem rejects_argument : emitsOK (oneFn (.call 2 .obj "lean_native_rt_string_append" [0, 1] (.ret 2))) = false := by
  decide +kernel

/-- A read of a `u32` field at offset 12, a multiple of its width. -/
theorem accepts_aligned : emitsOK (oneFn (.letOp 2 (.scalar .i32) (.projScalar 12 .i32) [0] (.ret 0))) = true := by
  decide +kernel

/-- The same read at offset 14. LNIR0 defines it if the bytes are there, but C does not. -/
theorem rejects_unaligned : emitsOK (oneFn (.letOp 2 (.scalar .i32) (.projScalar 14 .i32) [0] (.ret 0))) = false := by
  decide +kernel

/-- The result has the wrong type. -/
theorem rejects_result :
    emitsOK (oneFn (.call 2 (.scalar .i64) "lean_native_rt_string_append" [0, 0] (.ret 0))) = false := by decide +kernel

/-- The table has no entry for the callee. -/
theorem rejects_unknown : emitsOK (oneFn (.call 2 .obj "lean_native_rt_string_append" [0, 0] (.ret 2))) ["f"] [] = false := by
  decide +kernel

/-- The evaluator takes a name that starts with `llvm.` for an intrinsic, not for a call of the oracle. -/
theorem rejects_intrinsic :
    emitsOK (oneFn (.call 2 .obj "llvm.f" [0, 0] (.ret 2))) ["f"] [("llvm.f", [.ptr 0, .ptr 0], .obj)] = false := by
  decide +kernel

/-- An object `cases` with a default: `obj_tag` returns 32 bits, so `2 ^ 32 + 1` would take the branch of tag 1. -/
theorem rejects_default : emitsOK (oneFn (.cases 0 [.ctorAlt 1 [] [] (.ret 0)] (some (.ret 0)))) = false := by
  decide +kernel

/-- A function of the module has the name of a declared function: the call would run it instead of the C code. -/
theorem rejects_name : emitsOK (oneFn (.ret 0) "lean_native_rt_string_append") ["lean_native_rt_string_append"] = false ∧
    emitsOK (oneFn (.ret 0)) ["f"] [("f", [], .obj)] = false := by decide +kernel

/-- `T` names a function that the module does not have. -/
theorem rejects_absent : emitsOK (oneFn (.ret 0)) ["g"] = false := by decide +kernel

/-- Two functions have the same name: the emitted text cannot keep both. -/
theorem rejects_twice : emitsOK { moduleName := "m", decls := (oneFn (.ret 0)).decls ++ (oneFn (.ret 0)).decls } = false := by
  decide +kernel

/-- The first call of `say` ends in the heap in which it began, and the laws speak about that. -/
theorem counts_one : Counts (heap [] []) := by simp [Counts, heap]

/-- An oracle without answers obeys no law that allows no stop. -/
theorem rejects_silent : ¬ RtLaws (fun _ _ _ => none) (fun _ _ _ => False) Counts (Holds 2) (rtTable table) ext := fun C => by
  rcases C.ext "lean_native_rt_get_stdout" [] .obj rfl at8 (heap [] []) (mem [] []) [] [] [] (fun _ h => heapRcInc (heap [] []) (.ptr 0) 1 = some h) rfl
    (say_mem [] []) trivial (fun _ h => by cases h) ⟨⟨rfl, _, rfl, rfl⟩, fun _ _ e => by cases e; exact counts_one⟩ with ⟨_, h, -⟩ | ⟨-, h⟩
  · cases h
  · exact h

/-- The oracle of the witness, but `get_stdout` returns the other stream. -/
def swapped : LeanNative.Proofs.Lowering.ObjRel.Oracle := fun f lvs m =>
  if f = "lean_native_rt_get_stdout" then some ⟨some (.ptr 16), m⟩ else oracle f lvs m

/-- C code that returns the wrong stream breaks the law of declared functions, whatever `Stops` allows. -/
theorem rejects_swapped (Stops : StopsAt) : ¬ RtLaws swapped Stops Counts (Holds 2) (rtTable table) ext := fun C => by
  rcases C.ext "lean_native_rt_get_stdout" [] .obj rfl at8 (heap [] []) (mem [] []) [] [] [] (fun v h => v = .ptr 0 ∧ heapRcInc (heap [] []) (.ptr 0) 1 = some h) rfl
    (say_mem [] []) trivial (fun _ h => by cases h) ⟨⟨rfl, _, rfl, rfl, rfl⟩, fun _ _ e => by cases e.2; exact counts_one⟩ with ⟨_, h, _, h', φ', ⟨rfl, -⟩, a, -, r⟩ | ⟨h, -⟩
  · cases h
    rcases r with ⟨-, h⟩ | ⟨lv, h, p, hp, rfl⟩
    · cases h
    · cases h
      have e : φ' 0 = at8 0 := a.keep 0 (by decide)
      exact absurd (hp.trans (congrArg (BitVec.ofNat 64) e)) (by decide)
  · cases h

/-- A stream may be dropped any number of times: the run stays in `Counts`. -/
theorem drops_stream (prog : ProgEnv) :
    Keeps Counts prog [(0, .ptr 0)] (heap [] []) (.rcDec 0 1 (.rcDec 0 1 (.rcDec 0 1 (.ret 0)))) := by
  have h1 : heapRcDec (heap [] []) (.ptr 0) 1 = some (heap [] []) := by
    simp [heapRcDec, heapRcDecAux, Heap.lookup?, heap]
  refine keepsN_keeps (n := 4) (.rcDec counts_one fun v h hv hd => ?_)
  cases hv; cases h1.symm.trans hd
  refine ⟨counts_one, .rcDec counts_one fun v h hv hd => ?_⟩
  cases hv; cases h1.symm.trans hd
  refine ⟨counts_one, .rcDec counts_one fun v h hv hd => ?_⟩
  cases hv; cases h1.symm.trans hd
  exact ⟨counts_one, .ret counts_one fun _ _ => trivial⟩

/-- A stream without the mark is not in `Counts`, before the step or after it. The step shows why it must not be: the count
gets from 2 down to 1, and LNIR0 calls such a cell exclusive, which C never does. -/
theorem rejects_count (prog : ProgEnv) :
    ¬ Keeps Counts prog [(0, .ptr 0)] ((heap [] []).writeCell 0 { rc := 2, tag := 0, objs := [], scalars := [(.i64, 1)] })
      (.rcDec 0 1 (.ret 0)) := by
  rintro ⟨I, hI, h⟩
  have h1 : heapRcDec ((heap [] []).writeCell 0 { rc := 2, tag := 0, objs := [], scalars := [(.i64, 1)] }) (.ptr 0) 1 =
      some (((heap [] []).writeCell 0 { rc := 2, tag := 0, objs := [], scalars := [(.i64, 1)] }).writeCell 0
        { rc := 1, tag := 0, objs := [], scalars := [(.i64, 1)] }) := by
    simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.writeCell]
  exact absurd (((hI.safe (hI.rcDec h rfl h1).2).2 _ (List.mem_cons_self ..)).2 (by decide)) (by decide)

/-- A start heap without the two streams is not allowed. -/
theorem rejects_start (roots vars) : ¬ startsFrom 2 startAdm "say" sayDecl.params roots vars {} := fun h =>
  absurd h.2 (by decide)

end LeanNative.Proofs.Continuity.RtWitness
