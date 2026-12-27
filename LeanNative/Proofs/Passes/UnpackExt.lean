import LeanNative.Proofs.Passes.UnpackWorker
import LeanNative.Proofs.Passes.DeadPass
import LeanNative.Proofs.Passes.ObjTypesProofs

/-!
# What unpacking loops asks of the C functions (`LeanNative.Proofs.Passes.UnpackExt`)

The new code of `UnpackLoops` has fewer objects on the heap than the old code. The simulation needs `ExtLocal`: a
function outside the module runs the same on both heaps. `extLocal_extOn` derives it from two laws about the functions
`A` that a module calls:

* `ExtRenameOn A`, which the other stages assume too: the function does not depend on addresses;
* `ExtFrameOn A`, new here: cells that the function cannot reach from its arguments can be taken away.

The second law does not follow from the laws of the other stages. `ExtRenameOn` and `ExtDeadOn` compare heaps with
equally many cells, so they say nothing about a heap from which a cell is missing. `countExt` returns the number of
cells: it has both of these laws and not the new one (`count_laws`).

Reading an address does not break `ExtFrameOn`, since the addresses stay. It breaks the laws that stand beside it in the
theorem about the build: `unbox` of a pointer breaks `ExtRenameOn` (`ExtOn.addrTag_not_extRename`), and comparing two
pointers breaks `ExtDeadOn` (`ptrEq_laws`). All laws are assumed for one `A`, so `A` can contain none of these functions.

`ObjSetterSpec` is the contract of `lean_native_rt_ctor_set`. It promises a store only for what a constructor object can
hold: an object, in an object with a constructor's tag and at most 255 fields. That the new code stores nothing else
follows from `ObjTypes.typed`, which the pass checks. The proof goes through `wide`, an oracle that also stores other
values.
-/

namespace LeanNative.Proofs.Passes.UnpackExt

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Ingest (isObjVal HeapConf)
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.DeadRel (ExtDeadOn DRel)
open LeanNative.Proofs.Passes.ObjTypes (Rules ObjExt ObjExtTo)

/-! ## Cells that a function cannot reach -/

/-- The cells in `G` are allocated, and neither `vs` nor a cell outside `G` points to one. -/
structure Apart (G : Addr → Bool) (vs : List Val) (h : Heap) : Prop where
  vals : ∀ a, .ptr a ∈ vs → G a = false
  cells : ∀ a o, h.lookup? a = some o → G a = false → ∀ b, .ptr b ∈ o.objs → G b = false
  old : ∀ a, G a = true → a < h.nextAddr
  pos : CellsPos h
  nodup : KeysNodup h

/-- **A function in `A` does not need cells that it cannot reach.** Without the cells in `G` it gives a result that it
    can also give with them, it leaves them as they are, and it returns and stores no pointer to them. -/
def ExtFrameOn (A : String → Bool) (ext : ExtOracle) : Prop :=
  ∀ (fn : String) (args : List Val) (h : Heap) (G : Addr → Bool) (Q : Val → Heap → Prop), A fn = true →
    ext fn args h Q → Apart G args h →
    ext fn args (hide G h) fun v h' => ∃ h₁, Q v h₁ ∧ h' = hide G h₁ ∧ Same G h h₁ ∧ Apart G [v] h₁

section
variable {n₀ : Nat} {ρ : AMap} {G : Addr → Bool} {hR hO : Heap}

theorem Rel.apart (H : Rel n₀ ρ G hR hO) {vs ws : List Val} (hv : ValsRel ρ vs ws) : Apart G vs hR where
  vals := valsRel_vis H hv
  cells a o hl hg := by
    have hl' : (hide G hR).lookup? a = some o := by rw [lookup_hide, hg]; exact hl
    obtain ⟨b, hab⟩ := H.base.2.2.2.2.2.1 a (by simp [Heap.isLive, hl'])
    obtain ⟨o', -, hr⟩ := H.lookup hab hl
    exact valsRel_vis H hr.2.2.2
  old a ha := (H.low a ha).2
  pos := H.pos
  nodup := H.nodup

/-- `ρ` without the hidden addresses. -/
def visible (G : Addr → Bool) (ρ : AMap) : AMap := fun a => if G a then none else ρ a

theorem visible_some {a b : Addr} (h : visible G ρ a = some b) : G a = false ∧ ρ a = some b := by
  unfold visible at h
  split at h
  · cases h
  · rename_i hg; exact ⟨by simpa using hg, h⟩

theorem visible_of {a b : Addr} (hg : G a = false) (h : ρ a = some b) : visible G ρ a = some b := by
  simp [visible, hg, h]

theorem valsRel_visible : ∀ {vs ws : List Val}, (∀ a, .ptr a ∈ vs → G a = false) → ValsRel ρ vs ws →
    ValsRel (visible G ρ) vs ws
  | [], [], _, _ => trivial
  | v :: _, _ :: _, hg, h => by
    refine ⟨?_, valsRel_visible (fun a ha => hg a (List.mem_cons_of_mem _ ha)) h.2⟩
    cases v with
    | ptr a => obtain ⟨b, hb, e⟩ := h.1; exact ⟨b, visible_of (hg a List.mem_cons_self) hb, e⟩
    | word _ _ => exact h.1
    | imm _ => exact h.1
    | unit => exact h.1
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem Apart.rel {v : Val} (X : Apart G [v] hR) (hn : ∀ a, G a = true → n₀ ≤ a)
    (H : HeapRel n₀ ρ (hide G hR) hO) : Rel n₀ (visible G ρ) G hR hO := by
  obtain ⟨inj, fixes, n1, n2, bound, liveR, liveO, corr, p1, p2, k1, k2⟩ := H
  have vis {a : Addr} {o : HeapObj} (h : (hide G hR).lookup? a = some o) : G a = false ∧ hR.lookup? a = some o := by
    rw [lookup_hide] at h
    split at h
    · cases h
    · rename_i hg; exact ⟨by simpa using hg, h⟩
  refine ⟨⟨?_, ?_, n1, n2, ?_, ?_, ?_, ?_, p1, p2, k1, k2⟩, fun a b h => (visible_some h).1,
    fun a ha => ⟨hn a ha, X.old a ha⟩, X.pos, X.nodup⟩
  · exact fun a a' b h h' => inj a a' b (visible_some h).2 (visible_some h').2
  · exact fun a b h => fixes a b (visible_some h).2
  · exact fun a b h => bound a b (visible_some h).2
  · intro a ha
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨b, hb⟩ := liveR a ha
    exact ⟨b, visible_of (vis ho).1 hb⟩
  · intro b hb
    obtain ⟨a, ha⟩ := liveO b hb
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hb
    have hc := corr a b ha
    rw [ho'] at hc
    cases hl : (hide G hR).lookup? a with
    | none => rw [hl] at hc; exact hc.elim
    | some o => exact ⟨a, visible_of (vis hl).1 ha⟩
  · intro a b hab
    have hc := corr a b (visible_some hab).2
    cases hl : (hide G hR).lookup? a with
    | none => rw [hl] at hc; cases ho : hO.lookup? b with
      | none => trivial
      | some _ => rw [ho] at hc; exact hc.elim
    | some o =>
      rw [hl] at hc
      cases ho : hO.lookup? b with
      | none => rw [ho] at hc; exact hc.elim
      | some o' =>
        rw [ho] at hc
        exact ⟨hc.1, hc.2.1, hc.2.2.1, valsRel_visible (X.cells a o (vis hl).2 (vis hl).1) hc.2.2.2⟩

/-- **What the simulation needs follows from the two laws**, for the functions that the module calls. -/
theorem extLocal_extOn {A : String → Bool} {ext : ExtOracle} (hX : ExtRenameOn A ext n₀) (hF : ExtFrameOn A ext) :
    ExtLocal n₀ (extOn A ext) := by
  rintro fn args args' hR hO ρ G Q ⟨hA, hc⟩ H hV
  have h := hX fn args args' _ hO ρ _ hA (hF fn args hR G Q hA hc (Rel.apart H hV)) H.base hV
  refine ⟨hA, ?_⟩
  refine cast (congrArg (ext fn args' hO) (funext fun w => funext fun hO' => propext ⟨?_, ?_⟩)) h
  · rintro ⟨ρ', he, v, _, ⟨h₁, hq, rfl, hs, X⟩, hv, H'⟩
    refine ⟨visible G ρ', v, h₁, fun a b hab => visible_of (H.vis a b hab) (he a b hab), hq, ?_,
      X.rel (fun a ha => (H.low a ha).1) H', hs⟩
    exact (valsRel_visible (ws := [w]) X.vals ⟨hv, trivial⟩).1
  · rintro ⟨ρ', v, h₁, he, hq, hv, H', hs⟩
    exact ⟨ρ', he, v, _, ⟨h₁, hq, rfl, hs, Rel.apart H' (ws := [w]) ⟨hv, trivial⟩⟩, hv, H'.base⟩

end

/-! ## The setter of object fields -/

/-- **The contract of `lean_native_rt_ctor_set`**, on a live object with one reference and an index in range. If the
    call has a result, the last argument is in that field and the result is `unit`. The call is only promised to work
    for an object, in an object that a constructor can have made: a tag below 244 and at most 255 fields. -/
def ObjSetterSpec (ext : ExtOracle) : Prop :=
  ∀ (a : Addr) (w : BitVec 64) (v : Val) (h : Heap) (o : HeapObj) (Q : Val → Heap → Prop),
    h.lookup? a = some o → o.rc = 1 → w.toNat < o.objs.length →
    (ext setter [.ptr a, .word .i32 w, v] h Q → Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v })) ∧
    (o.tag < 244 → o.objs.length < 256 → isObjVal v = true →
      Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v }) → ext setter [.ptr a, .word .i32 w, v] h Q)

/-- `ext`, with a setter that stores any value. -/
def wide (ext : ExtOracle) : ExtOracle := fun fn args h Q => ext fn args h Q ∨
  (fn = setter ∧ ∃ a w v o, args = [.ptr a, .word .i32 w, v] ∧ isObjVal v = false ∧ h.lookup? a = some o ∧ o.rc = 1 ∧
    w.toNat < o.objs.length ∧ Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v }))

theorem wide_step {ext : ExtOracle} (hs : ObjSetterSpec ext) : SetterStep (wide ext) := by
  intro a w v h o Q hl hr hi
  refine ⟨?_, fun ht hn hq => ?_⟩
  · rintro (hc | ⟨-, a', w', v', o', he, -, hl', -, -, hq⟩)
    · exact (hs a w v h o Q hl hr hi).1 hc
    · simp only [List.cons.injEq, Val.ptr.injEq, Val.word.injEq, true_and, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [hl] at hl'; cases hl'; exact hq
  · cases hv : isObjVal v with
    | true => exact .inl ((hs a w v h o Q hl hr hi).2 ht hn hv hq)
    | false => exact .inr ⟨rfl, a, w, v, o, rfl, hv, hl, hr, hi, hq⟩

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
  intro fn args args' hR hO ρ G Q hc H hV
  rcases hc with hc | ⟨rfl, a, w, v, o, rfl, hn, hl, hr, hi, hq⟩
  · exact .inl (hloc fn args args' hR hO ρ G Q hc H hV)
  · obtain ⟨b, v', hab, hv, rfl⟩ := setter_args hV
    obtain ⟨o', hl', h1, h2, h3, h4⟩ := H.lookup hab hl
    have hw := H.write hab (o := { o with objs := o.objs.set w.toNat v })
      (o' := { o' with objs := o'.objs.set w.toNat v' }) (by simp [hr]) ⟨h1, h2, h3, valsRel_set hv _ h4⟩
    exact .inr ⟨rfl, b, w, v', o', rfl, (isObjVal_rel hv).trans hn, hl', h1 ▸ hr, (valsRel_length h4) ▸ hi, ρ, .unit, _,
      aext_refl ρ, hq, rfl, hw.1, hw.2⟩

/-- On arguments that fit the signature of the setter, `wide ext` can do no more than `ext`. -/
theorem wide_objExt {sigs} {ext : ExtOracle} (X : ObjExt sigs ext) : ObjExtTo sigs (wide ext) ext := by
  intro f s hs vs h Q hv hh hc
  rcases hc with hc | ⟨rfl, a, w, v, o, rfl, hn, -⟩
  · exact X f s hs vs h Q hv hh hc
  · cases hs
    rw [hv.2.2.1 rfl] at hn; cases hn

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

theorem setter_extOn {A : String → Bool} {ext : ExtOracle} (hA : A setter = true) (hs : ObjSetterSpec ext) :
    ObjSetterSpec (extOn A ext) := fun a w v h o Q hl hr hi =>
  ⟨fun hc => (hs a w v h o Q hl hr hi).1 hc.2, fun ht hn hv hq => ⟨hA, (hs a w v h o Q hl hr hi).2 ht hn hv hq⟩⟩

theorem objExt_extOn {sigs} {ext : ExtOracle} (A : String → Bool) (X : ObjExt sigs ext) : ObjExt sigs (extOn A ext) :=
  fun f s hs vs h Q hv hh hc => ⟨hc.1, X f s hs vs h Q hv hh hc.2⟩

/-! ## The new law is new -/

/-- Returns the number of cells of the heap. -/
def countExt : ExtOracle := fun _ _ h Q => Q (.imm h.cells.length) h

theorem count_laws : (∀ n₀, ExtRenameOn (fun _ => true) countExt n₀) ∧ ExtDeadOn (fun _ => true) countExt ∧
    ¬ ExtFrameOn (fun _ => true) countExt := by
  refine ⟨fun n₀ fn args args' hR hO ρ Q _ hq H _ => ?_, fun fn args args' hR hO ρ Q _ hq H _ => ?_, fun hF => ?_⟩
  · exact ⟨ρ, aext_refl ρ, _, hR, hq, by rw [H.length_eq]; exact rfl, H⟩
  · exact ⟨ρ, aext_refl ρ, _, hR, hq, by rw [H.length_eq]; exact rfl, H⟩
  · let h : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 1 }
    have X : Apart (· == 0) [] h := by
      refine ⟨by simp, fun a o hl hg => ?_, by simp [h], by simp [h, CellsPos], by simp [h, KeysNodup]⟩
      have : ¬ 0 = a := by rintro rfl; simp at hg
      simp [h, Heap.lookup?, this] at hl
    obtain ⟨h₁, hq, -⟩ := hF "f" [] h (· == 0) (fun v _ => v = .imm 1) rfl rfl X
    simp [hide, h] at hq

/-- `lean_ptr_addr(x) == lean_ptr_addr(y)`, as in `ptr_eq`. -/
def ptrEqExt : ExtOracle := fun _ args h Q => ∃ a b, args = [.ptr a, .ptr b] ∧ Q (.word .i8 (if a = b then 1 else 0)) h

/-- Comparing addresses breaks the law about dead cells: two dead addresses may become one. The renaming that is one to
    one and the missing cells do not change the answer. -/
theorem ptrEq_laws : (∀ n₀, ExtRenameOn (fun _ => true) ptrEqExt n₀) ∧ ExtFrameOn (fun _ => true) ptrEqExt ∧
    ∀ (A : String → Bool) (fn : String), A fn = true → ¬ ExtDeadOn A ptrEqExt := by
  refine ⟨fun n₀ fn args args' hR hO ρ Q _ hc H hV => ?_, fun fn args h G Q _ hc X => ?_, fun A fn hA hD => ?_⟩
  · obtain ⟨a, b, rfl, hq⟩ := hc
    match args', hV with
    | [_, _], ⟨⟨a', ha, e1⟩, ⟨b', hb, e2⟩, _⟩ =>
      subst e1; subst e2
      refine ⟨a', b', rfl, ρ, aext_refl ρ, _, hR, hq, ?_, H⟩
      have : a' = b' ↔ a = b :=
        ⟨fun e => H.1 a b b' (e ▸ ha) hb, fun e => Option.some.inj (ha.symm.trans (e ▸ hb))⟩
      simp only [this]; exact rfl
  · obtain ⟨a, b, rfl, hq⟩ := hc
    exact ⟨a, b, rfl, h, hq, rfl, Same.refl _ _, by simp, X.cells, X.old, X.pos, X.nodup⟩
  · let ρ : AMap := fun a => if a < 2 then some 0 else none
    have hρ : ∀ a b, ρ a = some b → a < 2 ∧ b = 0 := by
      intro a b h
      simp only [ρ] at h
      split at h
      · exact ⟨by assumption, (Option.some.inj h).symm⟩
      · cases h
    have H : DRel ρ { nextAddr := 2 } { nextAddr := 1 } := by
      refine ⟨fun a b h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨h1, rfl⟩ := hρ a b h; exact ⟨h1, Nat.one_pos⟩
      all_goals simp [Heap.isLive, Heap.lookup?, CellsPos, KeysNodup]
    obtain ⟨a, b, he, ρ', -, v, _, rfl, hv, -⟩ := hD fn [.ptr 0, .ptr 1] [.ptr 0, .ptr 0] _ _ ρ
      (fun v _ => v = .word .i8 0) hA ⟨0, 1, rfl, rfl⟩ H ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩, trivial⟩
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    simp [ValRel] at hv

end LeanNative.Proofs.Passes.UnpackExt
