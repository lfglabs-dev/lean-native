import LeanNative.Proofs.Passes.PipelineUp

/-!
# Functions that return a held object (`LeanNative.Proofs.Passes.PipelineHeld`)

`lean_native_rt_get_stdout` and `lean_native_rt_get_stderr` return an object that the Lean runtime holds from
before the program starts. Such a function meets neither `ExtRenameOn` for a small `n₀` nor `ExtDeadOn`, since a
renaming may move the object. `withHeld held ext` adds such functions to `ext`:

* `withHeld_laws`: it keeps the laws `ExtRenameFrom` and `ExtDeadOnFrom` for each `N` above the held addresses;
* `withHeld_not_laws`: no `A` with one of these functions meets the old laws;
* `printModule_run`: the pipeline theorem on a run of a module that calls `get_stdout`, where Perceus reuses a cell.
-/

namespace LeanNative.Proofs.Passes.PipelineHeld

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.DeadRel
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.PerceusSim (heapRcInc_ptr)
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.PipelineRefines
open LeanNative.Proofs.Passes.PipelineUp
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec)
open LeanNative.Proofs.Passes.ObjTypes (ObjExt)
open LeanNative.Proofs.Passes.RangeSpecRules (RangeShimSpec)

/-- `ext`, and for each `held fn = some a` the function `fn ()`, which returns a new reference to the object at `a`. -/
def withHeld (held : String → Option Addr) (ext : ExtOracle) : ExtOracle := fun fn args h Q =>
  match held fn with
  | some a => args = [] ∧ ∃ h', heapRcInc h (.ptr a) 1 = some h' ∧ Q (.ptr a) h'
  | none => ext fn args h Q

section Laws
variable {held : String → Option Addr} {ext : ExtOracle} {A : String → Bool} {N : Nat}

/-- **A function that returns a held object satisfies the new laws**, if its address is below `N`. -/
theorem withHeld_laws (hB : ∀ fn a, held fn = some a → a < N)
    (hL : ExtRenameFrom A ext N ∧ ExtDeadOnFrom A ext N) :
    ExtRenameFrom A (withHeld held ext) N ∧ ExtDeadOnFrom A (withHeld held ext) N := by
  constructor
  · intro n₀ hn fn args args' hR hO ρ Q hA hx H hv
    unfold withHeld at hx ⊢
    split at hx
    · rename_i a ha
      obtain ⟨rfl, h', hi, hq⟩ := hx
      have hk : ρ a = some a := by
        obtain ⟨o, ho, -⟩ := heapRcInc_ptr Nat.one_ne_zero hi
        obtain ⟨b, hb⟩ := H.liveR a (by simp [Heap.isLive, ho])
        have e := H.fixes a b hb (.inl (Nat.lt_of_lt_of_le (hB fn a ha) hn))
        exact e ▸ hb
      obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H (v := .ptr a) (w := .ptr a) ⟨a, hk, rfl⟩ hi
      cases args' with
      | nil => exact ⟨rfl, hO', hi', ρ, aext_refl ρ, _, h', hq, ⟨a, hk, rfl⟩, H'⟩
      | cons => cases hv
    · exact hL.1 n₀ hn fn args args' hR hO ρ Q hA hx H hv
  · intro fn args args' hR hO ρ Q hA hx H hK hv
    unfold withHeld at hx ⊢
    split at hx
    · rename_i a ha
      obtain ⟨rfl, h', hi, hq⟩ := hx
      have hk : ρ a = some a := hK a (hB fn a ha)
      obtain ⟨hO', hi', H'⟩ := heapRcInc_of drel_rcStable H (v := .ptr a) (w := .ptr a) ⟨a, hk, rfl⟩ hi
      cases args' with
      | nil => exact ⟨rfl, hO', hi', ρ, aext_refl ρ, _, h', hq, ⟨a, hk, rfl⟩, H'⟩
      | cons => cases hv
    · exact hL.2 fn args args' hR hO ρ Q hA hx H hK hv

/-- One live cell, at `a`. -/
private def one (a : Addr) : Heap :=
  { cells := [(a, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := a + 1 }

private theorem one_live (c x : Addr) (h : (one c).isLive x = true) : x = c := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
  have := lookup_mem ho
  simp only [one, List.mem_singleton, Prod.mk.injEq] at this
  exact this.1

private def shift (a : Addr) : AMap := fun x => if x = a then some (a + 1) else none

private theorem shift_rel (a : Addr) : HeapRel a (shift a) (one a) (one (a + 1)) := by
  have hρ : ∀ x y, shift a x = some y → x = a ∧ y = a + 1 := by
    intro x y h
    simp only [shift] at h
    split at h
    · exact ⟨by assumption, (Option.some.inj h).symm⟩
    · cases h
  have hk : shift a a = some (a + 1) := by simp [shift]
  have hl := one_live
  refine ⟨?_, ?_, Nat.le_succ a, Nat.le_succ_of_le (Nat.le_succ a), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x x' y h h'
    rw [(hρ _ _ h).1, (hρ _ _ h').1]
  · intro x y h hlt
    obtain ⟨rfl, rfl⟩ := hρ x y h
    exact absurd hlt (not_or.mpr ⟨Nat.lt_irrefl _, Nat.not_lt_of_le (Nat.le_succ _)⟩)
  · intro x y h
    obtain ⟨rfl, rfl⟩ := hρ x y h
    exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  · intro x h; rw [hl _ _ h]; exact ⟨_, hk⟩
  · intro x h; rw [hl _ _ h]; exact ⟨_, hk⟩
  · intro x y h
    obtain ⟨rfl, rfl⟩ := hρ x y h
    simp [one, Heap.lookup?, OptObjRel, ObjRel, ValsRel]
  all_goals simp [one, CellsPos, KeysNodup]

/-- **The old laws are false** as soon as `A` contains a function that returns a held object. `n₀ = a` is the
    largest number for which the first law fails because of `fn`: from `a + 1` on, `withHeld_laws` applies. -/
theorem withHeld_not_laws {fn : String} {a : Addr} (hF : held fn = some a) (hA : A fn = true) :
    ¬ ExtRenameOn A (withHeld held ext) a ∧ ¬ ExtDeadOn A (withHeld held ext) := by
  have hR : withHeld held ext fn [] (one a) (fun _ _ => True) := by
    simp [withHeld, hF, heapRcInc, one, Heap.lookup?]
  have hO {Q} : ¬ withHeld held ext fn [] (one (a + 1)) Q := by
    simp [withHeld, hF, heapRcInc, one, Heap.lookup?]
  exact ⟨fun h => hO (h fn [] [] _ _ _ _ hA hR (shift_rel a) trivial),
    fun h => hO (h fn [] [] _ _ _ _ hA hR (drel_of_heapRel (shift_rel a)) trivial)⟩

/-! ## Functions that look at addresses still break the laws, for every `N` -/

/-- What `lean_native_rt_unbox` does with a pointer: the result is a number made from the address. -/
def addrWord : ExtOracle := fun _ args h Q => ∃ a, args = [.ptr a] ∧ Q (.word .i64 (BitVec.ofNat 64 a)) h

theorem addrWord_not_laws {fn : String} (hA : A fn = true) : ¬ ExtRenameFrom A addrWord N := by
  intro h
  obtain ⟨b, hb, ρ', -, v, _, hv, hr, -⟩ := h N (Nat.le_refl N) fn [.ptr N] [.ptr (N + 1)] _ _ _
    (fun v _ => v = .word .i64 (BitVec.ofNat 64 N)) hA ⟨N, rfl, rfl⟩ (shift_rel N)
    ⟨⟨N + 1, by simp [shift], rfl⟩, trivial⟩
  subst hv
  cases hb
  have e : BitVec.ofNat 64 (N + 1) = BitVec.ofNat 64 N := by simpa [ValRel] using hr
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- What `lean_native_rt_ptr_eq` does with two pointers: it compares the addresses. -/
def addrEq : ExtOracle := fun _ args h Q => ∃ a b, args = [.ptr a, .ptr b] ∧ Q (.word .i8 (if a = b then 1 else 0)) h

/-- The first pointer is live and the second dangles. In the optimized run the live cell has the address of the
    dangling pointer, as after a reuse. -/
theorem addrEq_not_laws {fn : String} (hA : A fn = true) : ¬ ExtDeadOnFrom A addrEq N := by
  intro h
  let ρ : AMap := fun x => if x < N then some x else if x < N + 2 then some (N + 1) else none
  have hN : ρ N = some (N + 1) := by simp [ρ]
  have hN' : ρ (N + 1) = some (N + 1) := by simp [ρ]
  have hk : Keeps N ρ := fun a ha => by simp [ρ, ha]
  have H : DRel ρ { one N with nextAddr := N + 2 } (one (N + 1)) := by
    refine ⟨fun a b hab => ?_, fun a o ho => ?_, fun a₁ a₂ _ h₁ h₂ _ _ => ?_, fun b hb => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ρ] at hab
      show a < N + 2 ∧ b < N + 1 + 1
      (repeat' split at hab) <;> cases hab
      · exact ⟨Nat.lt_add_right 2 ‹_›, Nat.lt_add_right 2 ‹_›⟩
      · exact ⟨‹_›, Nat.lt_succ_self _⟩
    · obtain rfl := one_live N a (Option.isSome_iff_exists.mpr ⟨o, ho⟩)
      have : o = { rc := 1, tag := 0, objs := [], scalars := [] } := by
        simpa [one, Heap.lookup?, eq_comm] using ho
      subst this
      exact ⟨_, _, hN, by simp [one, Heap.lookup?], rfl, rfl, rfl, trivial, rfl⟩
    · exact (one_live N a₁ h₁).trans (one_live N a₂ h₂).symm
    · rw [one_live _ b hb]
      exact ⟨N, by simp [one, Heap.isLive, Heap.lookup?], hN⟩
    all_goals simp [one, CellsPos, KeysNodup]
  obtain ⟨a, b, hb, ρ', -, v, _, hv, hr, -⟩ := h fn [.ptr N, .ptr (N + 1)] [.ptr (N + 1), .ptr (N + 1)] _ _ ρ
    (fun v _ => v = .word .i8 0) hA ⟨N, N + 1, rfl, by simp⟩ H hk ⟨⟨_, hN, rfl⟩, ⟨_, hN', rfl⟩, trivial⟩
  subst hv
  cases hb
  simp [ValRel] at hr

/-! ## The other premises of the pipeline theorem -/

theorem withHeld_norm (hN : ∀ m, ExtNorm (progOf ext m)) (m : Module) : ExtNorm (progOf (withHeld held ext) m) := by
  intro fn args h Q hx ha hh
  simp only [progOf, withHeld] at hx ⊢
  split at hx
  · obtain ⟨rfl, h', hi, hq⟩ := hx
    exact ⟨rfl, h', hi, hq, trivial, heapRcInc_norm hh hi⟩
  · exact hN m fn args h Q hx ha hh

/-- A call with arguments is a call of `ext`. -/
theorem withHeld_args {fn : String} {v : Val} {vs : List Val} {h : Heap} {Q : Val → Heap → Prop}
    (hx : withHeld held ext fn (v :: vs) h Q) : withHeld held ext fn = ext fn ∧ ext fn (v :: vs) h Q := by
  cases hF : held fn with
  | some a => simp [withHeld, hF] at hx
  | none =>
    have e : withHeld held ext fn = ext fn := by funext args h Q; simp [withHeld, hF]
    exact ⟨e, e ▸ hx⟩

theorem withHeld_none {fn : String} (hF : held fn = none) : withHeld held ext fn = ext fn := by
  funext args h Q; simp [withHeld, hF]

theorem withHeld_setter (hS : ScalarSetter.SetterSpec ext) : ScalarSetter.SetterSpec (withHeld held ext) :=
  fun s fn h tag os pre post old off v Q hf hb ha hx =>
    hS s fn h tag os pre post old off v Q hf hb ha (withHeld_args hx).2

theorem withHeld_array (hS : ArrayShim.ArrayShimSpec ext)
    (h1 : held "lean_native_rt_array_fget_borrowed" = none)
    (h2 : held "lean_native_rt_array_size" = none)
    (h3 : held "lean_native_rt_array_get_size" = none) :
    ArrayShim.ArrayShimSpec (withHeld held ext) where
  mkEmpty cap h Q hx := (withHeld_args hx).1 ▸ hS.mkEmpty cap h Q (withHeld_args hx).2
  mkArray len n h Q hx := (withHeld_args hx).1 ▸ hS.mkArray len n h Q (withHeld_args hx).2
  pushImm a elems n h Q hl hAll hx :=
    (withHeld_args hx).1 ▸ hS.pushImm a elems n h Q hl hAll (withHeld_args hx).2
  fgetImm fn a rc elems {_} idx v h Q hfn hl he hx :=
    hS.fgetImm fn a rc elems idx v h Q hfn hl he (withHeld_args hx).2
  ugetImm fn a rc elems {_} idx h Q hfn hl ha hx :=
    hS.ugetImm fn a rc elems idx h Q hfn hl ha (withHeld_args hx).2
  fsetPost arrVal idx n h Q hx := (withHeld_args hx).1 ▸ hS.fsetPost arrVal idx n h Q (withHeld_args hx).2
  fsetReplaceImm a e1 e2 j old1 old2 n2 h1' h2' Q hl1 hl2 hlen he1 he2 hx :=
    (withHeld_args hx).1 ▸ hS.fsetReplaceImm a e1 e2 j old1 old2 n2 h1' h2' Q hl1 hl2 hlen he1 he2 (withHeld_args hx).2
  usetExclImm a elems idx n h Q hl ha hx :=
    hS.usetExclImm a elems idx n h Q hl ha (withHeld_args hx).2
  arraySize a rc elems {_} h Q hl hb hx := hS.arraySize a rc elems h Q hl hb (withHeld_args hx).2
  arrayGetSize a rc elems {_} h Q hl hb hx := hS.arrayGetSize a rc elems h Q hl hb (withHeld_args hx).2
  pureQuery fn args h Q hfn hx := by
    rcases hfn with rfl | rfl | rfl
    · rw [withHeld_none h1] at hx ⊢; exact hS.pureQuery _ args h Q (.inl rfl) hx
    · rw [withHeld_none h2] at hx ⊢; exact hS.pureQuery _ args h Q (.inr (.inl rfl)) hx
    · rw [withHeld_none h3] at hx ⊢; exact hS.pureQuery _ args h Q (.inr (.inr rfl)) hx

theorem withHeld_range (hS : RangeShimSpec ext) (h1 : held "lean_native_rt_is_scalar" = none)
    (h2 : held "lean_native_rt_unbox" = none) (h3 : held "lean_native_rt_box" = none) :
    RangeShimSpec (withHeld held ext) where
  test := withHeld_none (ext := ext) h1 ▸ hS.test
  unbox := withHeld_none (ext := ext) h2 ▸ hS.unbox
  box := withHeld_none (ext := ext) h3 ▸ hS.box
  arith op n m hn hm ho h Q hx := hS.arith op n m hn hm ho h Q (withHeld_args hx).2
  cmp op n m hn hm h Q hx := hS.cmp op n m hn hm h Q (withHeld_args hx).2
  ofNat f s hf n hn h Q hx := hS.ofNat f s hf n hn h Q (withHeld_args hx).2
  toNat f s hf v h Q hx := hS.toNat f s hf v h Q (withHeld_args hx).2
  size f hi hf v h Q hx := (withHeld_args hx).1 ▸ hS.size f hi hf v h Q (withHeld_args hx).2

theorem withHeld_objExt {sigs} (hS : ObjExt sigs ext) : ObjExt sigs (withHeld held ext) := by
  intro f s hs vs h Q hf hc hx
  cases hF : held f with
  | none => rw [withHeld_none hF] at hx ⊢; exact hS f s hs vs h Q hf hc hx
  | some a =>
    simp only [withHeld, hF] at hx ⊢
    obtain ⟨e, h', hi, hq⟩ := hx
    refine ⟨e, h', hi, hq, fun _ => rfl, ?_⟩
    exact hc.rcInc hi

end Laws

/-! ## A module that calls `get_stdout` -/

/-- The two functions of the runtime. The stream objects are at the addresses 0 and 1. -/
def streams (fn : String) : Option Addr :=
  if fn = "lean_native_rt_get_stdout" then some 0 else if fn = "lean_native_rt_get_stderr" then some 1 else none

def printExt : ExtOracle := withHeld streams model'

theorem streams_lt (fn : String) (a : Addr) (h : streams fn = some a) : a < 2 := by
  unfold streams at h
  split at h
  · cases h; decide
  · split at h <;> cases h; decide

/-- `f x := let s := get_stdout (); let v := x.scalar[0]; dec x; let y := ctor0 [] [v]; ctor1 [s, y]`. -/
def printCode : Code :=
  .call 1 .obj "lean_native_rt_get_stdout" [] <| .letOp 2 (.scalar .i64) (.projScalar 0 .i64) [0] <|
    .rcDec 0 1 <| .alloc 3 0 [] [(2, .i64)] <| .alloc 4 1 [1, 3] [] (.ret 4)

def printModule : Module :=
  { moduleName := "print", decls := [{
    name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj, body := printCode }] }

/-- Perceus reuses the cell of the parameter, after the call. -/
theorem printModule_reuses : (optimizeModule printModule).1.decls.map (·.body) =
    [.call 1 .obj "lean_native_rt_get_stdout" [] <| .letOp 2 (.scalar .i64) (.projScalar 0 .i64) [0] <|
      .reuse 3 0 0 [] [(2, .i64)] <| .alloc 4 1 [1, 3] [] (.ret 4)] := by
  rw [← optimizeModuleCore_eq]; exact oneBody (by decide +kernel)

theorem printModule_forward : CopyForward.runModule (InlineGuard.runModule printModule) = printModule := by
  rfl

/-- **The module calls `get_stdout` on entry and after the first two stages**: whichever of the two `callsLawful`
    looks at, `A` must contain the function. -/
theorem printModule_calls {A : String → Bool} (h : callsLawful A printModule) :
    A "lean_native_rt_get_stdout" = true := by
  rw [callsLawful, printModule_forward, or_self] at h
  simpa [extCallsIn, printModule, printCode, Own.callsIn, declOr] using h

/-- So no `A` meets the premises of `optimizeModule_refinesUp` for this module. -/
theorem printModule_old_premises (A : String → Bool) : ¬ (callsLawful A printModule ∧
    ((∀ n₀, ExtRenameOn A printExt n₀) ∨ ExtDeadOn A printExt)) := fun ⟨hC, h⟩ =>
  have hn := withHeld_not_laws (held := streams) (ext := model') (a := 0) rfl (printModule_calls hC)
  h.elim (fun h => hn.1 (h 0)) hn.2

/-- The new laws, for every function of the model. -/
theorem printExt_laws (A : String → Bool) : ExtRenameFrom A printExt 2 ∧ ExtDeadOnFrom A printExt 2 := by
  refine withHeld_laws streams_lt (laws_from 2 (fun n₀ fn args args' hR hO ρ Q _ => ?_)
    (fun fn args args' hR hO ρ Q _ => ?_))
  · exact model'_rename n₀ printModule fn args args' hR hO ρ Q
  · exact model'_dead printModule fn args args' hR hO ρ Q

/-- **All premises of the new theorem hold together** for the module. -/
theorem printModule_refinesUp :
    ModRefinesUp printExt (startsFrom 2 startAdm) printModule (optimizeModule printModule).1 :=
  have hL := printExt_laws (fun _ => true)
  optimizeModule_refinesUpFrom hL.1 hL.2 (.inl (extCallsIn_all _)) (withHeld_norm model'_norm)
    (withHeld_setter model'_setter) (withHeld_array model'_array rfl rfl rfl)
    (withHeld_range model'_range rfl rfl rfl) (withHeld_objExt (model'_objExt _))

/-- The two stream objects, and `x0`, the box of 5. -/
def printHeap : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 1)] }),
      (1, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 2)] }),
      (2, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 5)] })], nextAddr := 3 }

/-- The result is a pair of the object of `stdout` and the box of 5. -/
def printPost : Val → Heap → Prop := fun v h =>
  denote h v = some (.node 1 [.node 0 [] [(.i64, 1)], .node 0 [] (layoutScalars [(.i64, 5)])] [])

theorem printModule_ref :
    OmniEval (progOf printExt printModule) [(0, .ptr 2)] [] printHeap printCode printPost := by
  refine .callExtern rfl rfl ⟨rfl, _, rfl, rfl, rfl⟩ (Q := printPost)
    (Qmid := fun v h => v = .ptr 0 ∧ heapRcInc printHeap (.ptr 0) 1 = some h) ?_
  rintro _ h ⟨rfl, hi⟩
  cases hi
  refine .letOp rfl rfl (.rcDec rfl (by
    simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell, printHeap]
    rfl) ?_)
  refine .alloc rfl rfl rfl (.alloc rfl rfl rfl (.ret rfl rfl ?_))
  simp [printPost, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.writeCell, ScalarTy.clamp]
  try decide

theorem printHeap_adm : startsFrom 2 startAdm "f" [{ id := 0, ty := .obj }] [] [(0, .ptr 2)] printHeap := by
  have hv {x v} (hx : VarEnv.lookup? [(0, Val.ptr 2)] x = some v) : x = 0 ∧ v = .ptr 2 := by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
    have he := List.find?_some hp
    have := List.mem_of_find?_eq_some hp
    simp only [List.mem_singleton] at this
    subst this
    exact ⟨(beq_iff_eq.mp he).symm, rfl⟩
  have hc : ∀ c ∈ printHeap.cells, c.2.objs = [] := by decide
  refine ⟨⟨fun x v hx => ?_, ⟨⟨by unfold CellsPos; decide, by unfold KeysNodup; decide, fun a ha => ?_,
    fun a o ho b hb => ?_⟩, fun x a hx => ?_, by simp, ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, fun c h v hv => ?_⟩,
    by decide⟩
  · obtain ⟨rfl, -⟩ := hv hx; simp
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    have := lookup_mem ho
    simp only [printHeap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  · rw [hc _ (lookup_mem ho)] at hb; cases hb
  · cases (hv hx).2; decide
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro c h v hv; rw [hc c h] at hv; cases hv
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx; subst hx; exact ⟨_, rfl⟩
  · replace hx : x ∈ [0] := hx
    simp only [List.mem_singleton] at hx; subst hx; exact ⟨_, rfl, rfl⟩
  · rw [hc c h] at hv; cases hv

/-- **The theorem used on a run**: the optimized code calls `get_stdout`, reuses the cell of its parameter and
    returns what the reference returns. -/
theorem printModule_run : ∃ d', (optimizeModule printModule).1.decls.find? (·.name == "f") = some d' ∧
    OmniEval (progOf printExt (optimizeModule printModule).1) [(0, .ptr 2)] [] printHeap d'.body printPost := by
  obtain ⟨d', hd', -, hr⟩ := printModule_refinesUp "f" _ rfl
  exact ⟨d', hd', hr [] _ _ _ printHeap_adm (fun _ _ _ _ he hq => he.1 _ hq) printModule_ref⟩

end LeanNative.Proofs.Passes.PipelineHeld
