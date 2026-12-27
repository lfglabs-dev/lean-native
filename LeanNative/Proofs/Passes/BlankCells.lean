import LeanNative.Proofs.Passes.OmniEvalRename
import LeanNative.Proofs.Passes.HeapRcFuel
import LeanNative.Proofs.Passes.PerceusUniqHeap
import LeanNative.Proofs.Par.Refine

/-!
# Cells that nothing points to (`LeanNative.Proofs.Passes.BlankCells`)

`DropToken` keeps a freed cell for a later allocation. While it waits, the optimized heap has a cell that the
reference heap does not have. `strip G h` is `h` without the cells `G`. An operation that succeeds on `strip G h`
succeeds on `h`, gives the same value, and leaves the cells of `G` alone (`Keep`).

* `heapRcDec_blank`: what `del` means here. The drop of an exclusive cell whose fields are all `box(0)` erases that
  cell and does nothing else.
* `heapReuse_blank`: the reuse of such a cell overwrites it.
-/

namespace LeanNative.Proofs.Passes.BlankCells

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

/-- `h` without the cells `G`. -/
def strip (G : List Addr) (h : Heap) : Heap := { h with cells := h.cells.filter (fun c => !G.contains c.1) }

/-- The cells of `G` are the same in `h` and `h'`. -/
def Keep (G : List Addr) (h h' : Heap) : Prop := ∀ g ∈ G, h'.lookup? g = h.lookup? g

theorem keep_refl (G : List Addr) (h : Heap) : Keep G h h := fun _ _ => rfl

theorem keep_trans {G : List Addr} {h1 h2 h3 : Heap} (h12 : Keep G h1 h2) (h23 : Keep G h2 h3) : Keep G h1 h3 :=
  fun g hg => (h23 g hg).trans (h12 g hg)

theorem find_strip (G : List Addr) {a : Addr} (ha : a ∉ G) : ∀ l : List (Addr × HeapObj),
    (l.filter (fun c => !G.contains c.1)).find? (·.1 == a) = l.find? (·.1 == a)
  | [] => rfl
  | (k, o) :: r => by
    by_cases hk : k = a
    · subst hk; simp [ha]
    · by_cases hG : k ∈ G
      · rw [List.filter_cons_of_neg (by simpa using hG), List.find?_cons_of_neg (by simpa using hk), find_strip G ha r]
      · rw [List.filter_cons_of_pos (by simpa using hG), List.find?_cons_of_neg (by simpa using hk),
          List.find?_cons_of_neg (by simpa using hk), find_strip G ha r]

theorem lookup_strip {G : List Addr} (h : Heap) {a : Addr} (ha : a ∉ G) : (strip G h).lookup? a = h.lookup? a := by
  simp only [strip, Heap.lookup?, find_strip G ha]

theorem lookup_strip_mem {G : List Addr} (h : Heap) {a : Addr} (ha : a ∈ G) : (strip G h).lookup? a = none := by
  have : (h.cells.filter (fun c => !G.contains c.1)).find? (·.1 == a) = none := by
    rw [List.find?_eq_none]; intro x hx; simp only [List.mem_filter] at hx
    intro e; simp only [beq_iff_eq] at e; simp [e, ha] at hx
  simp only [strip, Heap.lookup?, this]

theorem lookup_of_strip {G : List Addr} {h : Heap} {a : Addr} {o : HeapObj} (hl : (strip G h).lookup? a = some o) :
    a ∉ G ∧ h.lookup? a = some o := by
  by_cases ha : a ∈ G
  · rw [lookup_strip_mem h ha] at hl; cases hl
  · exact ⟨ha, lookup_strip h ha ▸ hl⟩

theorem wf_of_strip {G : List Addr} {h : Heap} {v : Val} (hw : valWellFormed (strip G h) v = true) :
    valWellFormed h v = true := by
  cases v with
  | ptr a =>
    simp only [valWellFormed, Heap.isLive, Option.isSome_iff_exists] at hw ⊢
    obtain ⟨o, ho⟩ := hw; exact ⟨o, (lookup_of_strip ho).2⟩
  | _ => rfl

theorem all_wf_of_strip {G : List Addr} {h : Heap} {vs : List Val}
    (hw : vs.all (valWellFormed (strip G h)) = true) : vs.all (valWellFormed h) = true :=
  List.all_eq_true.mpr fun v hv => wf_of_strip (List.all_eq_true.mp hw v hv)

theorem strip_writeCell {G : List Addr} (h : Heap) {a : Addr} (o : HeapObj) (ha : a ∉ G) :
    strip G (h.writeCell a o) = (strip G h).writeCell a o := by
  simp only [strip, Heap.writeCell, List.filter_cons, ha, List.contains_eq_mem, decide_false, Bool.not_false,
    ↓reduceIte, List.filter_filter, Bool.and_comm]

theorem strip_eraseCell (G : List Addr) (h : Heap) (a : Addr) :
    strip G (h.eraseCell a) = (strip G h).eraseCell a := by
  simp only [strip, Heap.eraseCell, List.filter_filter, Bool.and_comm]

theorem strip_length_le (G : List Addr) (h : Heap) : (strip G h).cells.length ≤ h.cells.length :=
  List.length_filter_le _ _

theorem keep_writeCell {G : List Addr} (h : Heap) {a : Addr} (o : HeapObj) (ha : a ∉ G) : Keep G h (h.writeCell a o) :=
  fun _ hg => lookup_writeCell_ne h o (fun e => ha (e ▸ hg))

theorem keep_eraseCell {G : List Addr} (h : Heap) {a : Addr} (ha : a ∉ G) : Keep G h (h.eraseCell a) :=
  fun _ hg => lookup_eraseCell_ne h (fun e => ha (e ▸ hg))

/-! ## Operations -/

theorem heapAlloc_strip {G : List Addr} {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hn : h.nextAddr ∉ G) (hA : heapAlloc (strip G h) tag objs scs = some (v, h')) :
    ∃ h2, heapAlloc h tag objs scs = some (v, h2) ∧ strip G h2 = h' ∧ Keep G h h2 := by
  unfold heapAlloc at hA ⊢
  by_cases hw : objs.all (valWellFormed (strip G h)) = true
  · simp only [hw, all_wf_of_strip hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hA ⊢
    obtain ⟨rfl, rfl⟩ := hA
    refine ⟨_, ⟨rfl, rfl⟩, ?_, keep_writeCell h _ hn⟩
    have := strip_writeCell h { rc := 1, tag := tag, objs := objs, scalars := scs } hn
    simp only [strip, Heap.mk.injEq, and_true] at this ⊢
    exact congrArg Heap.cells this
  · simp [hw] at hA

theorem heapRcInc_strip {G : List Addr} {h h' : Heap} {v : Val} {n : Nat} (hI : heapRcInc (strip G h) v n = some h') :
    ∃ h2, heapRcInc h v n = some h2 ∧ strip G h2 = h' ∧ Keep G h h2 := by
  unfold heapRcInc at hI ⊢
  split at hI
  · rename_i hn
    simp only [hn, ↓reduceIte]
    split at hI
    · rename_i hw; cases hI
      simp only [wf_of_strip hw, ↓reduceIte]; exact ⟨h, rfl, rfl, keep_refl G h⟩
    · cases hI
  · rename_i hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | ptr a =>
      simp only at hI ⊢
      cases hl : (strip G h).lookup? a with
      | none => simp [hl] at hI
      | some o =>
        obtain ⟨ha, hl'⟩ := lookup_of_strip hl
        simp only [hl, Option.some.injEq] at hI
        simp only [hl']
        exact ⟨_, rfl, (strip_writeCell h _ ha).trans hI, keep_writeCell h _ ha⟩
    | _ => cases hI; exact ⟨h, rfl, rfl, keep_refl G h⟩

mutual
theorem heapRcDecAux_strip {G : List Addr} : ∀ (f : Nat) {h h' : Heap} {v : Val} {n : Nat},
    heapRcDecAux f (strip G h) v n = some h' →
      ∃ h2, heapRcDecAux f h v n = some h2 ∧ strip G h2 = h' ∧ Keep G h h2
  | f, h, h', v, 0, hD => by
    simp only [heapRcDecAux] at hD ⊢
    split at hD
    · rename_i hw; cases hD
      simp only [wf_of_strip hw, ↓reduceIte]; exact ⟨h, rfl, rfl, keep_refl G h⟩
    · cases hD
  | f, h, h', .word _ _, n + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD ⊢; exact ⟨h, rfl, hD, keep_refl G h⟩
  | f, h, h', .imm _, n + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD ⊢; exact ⟨h, rfl, hD, keep_refl G h⟩
  | f, h, h', .unit, n + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD ⊢; exact ⟨h, rfl, hD, keep_refl G h⟩
  | f, h, h', .ptr a, n + 1, hD => by
    simp only [heapRcDecAux, Option.bind_eq_bind] at hD ⊢
    cases hl : (strip G h).lookup? a with
    | none => simp [hl] at hD
    | some o =>
      obtain ⟨ha, hl'⟩ := lookup_of_strip hl
      simp only [hl, Option.bind_some] at hD
      simp only [hl', Option.bind_some]
      by_cases h1 : o.rc < n + 1
      · simp [h1] at hD
      · by_cases h2 : n + 1 < o.rc
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD ⊢
          exact ⟨_, rfl, (strip_writeCell h _ ha).trans hD, keep_writeCell h _ ha⟩
        · simp only [h1, h2, ↓reduceIte] at hD ⊢
          cases f with
          | zero => simp at hD
          | succ f' =>
            simp only [← strip_eraseCell] at hD ⊢
            obtain ⟨h2, e, hs, hk⟩ := heapRcDecList_strip f' o.objs hD
            exact ⟨h2, e, hs, keep_trans (keep_eraseCell h ha) hk⟩
termination_by f => (f, 0)

theorem heapRcDecList_strip {G : List Addr} : ∀ (f : Nat) (vs : List Val) {h h' : Heap},
    heapRcDecList f (strip G h) vs = some h' →
      ∃ h2, heapRcDecList f h vs = some h2 ∧ strip G h2 = h' ∧ Keep G h h2
  | f, [], h, h', hD => by
    simp only [heapRcDecList, Option.some.injEq] at hD ⊢; exact ⟨h, rfl, hD, keep_refl G h⟩
  | f, v :: vs, h, h', hD => by
    simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hD ⊢
    obtain ⟨h1, e1, hD⟩ := hD
    obtain ⟨k1, e1', rfl, hk1⟩ := heapRcDecAux_strip f e1
    obtain ⟨k2, e2', hs, hk2⟩ := heapRcDecList_strip f vs hD
    exact ⟨k2, ⟨k1, e1', e2'⟩, hs, keep_trans hk1 hk2⟩
termination_by f vs => (f, vs.length + 1)
end

theorem heapRcDec_strip {G : List Addr} {h h' : Heap} {v : Val} {n : Nat} (hD : heapRcDec (strip G h) v n = some h') :
    ∃ h2, heapRcDec h v n = some h2 ∧ strip G h2 = h' ∧ Keep G h h2 := by
  obtain ⟨h2, e, hs, hk⟩ := heapRcDecAux_strip _ hD
  exact ⟨h2, heapRcDec_of_aux e, hs, hk⟩

theorem heapReuse_strip {G : List Addr} {h h' : Heap} {slot : Val} {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} (hn : h.nextAddr ∉ G)
    (hR : heapReuse (strip G h) slot tag objs scs = some (v, h')) :
    ∃ h2, heapReuse h slot tag objs scs = some (v, h2) ∧ strip G h2 = h' ∧ Keep G h h2 := by
  unfold heapReuse at hR ⊢
  cases slot with
  | imm _ => exact heapAlloc_strip hn hR
  | word _ _ => cases hR
  | unit => cases hR
  | ptr a =>
    simp only [Option.bind_eq_bind] at hR ⊢
    cases hl : (strip G h).lookup? a with
    | none => simp [hl] at hR
    | some o =>
      obtain ⟨ha, hl'⟩ := lookup_of_strip hl
      simp only [hl, Option.bind_some] at hR
      simp only [hl', Option.bind_some]
      by_cases h1 : (o.rc == 1) = true
      · simp only [h1, ↓reduceIte, Option.bind_eq_some_iff] at hR ⊢
        obtain ⟨hD, eD, hR⟩ := hR
        rw [← strip_eraseCell] at eD
        obtain ⟨k, ek, rfl, hk⟩ := heapRcDecList_strip _ _ eD
        have ek' := heapRcDecList_fuel _ ek h.cells.length (List.length_filter_le _ _)
        have hk' := keep_trans (keep_eraseCell h ha) hk
        have hnk : k.nextAddr = h.nextAddr := ((_root_.ThreadRules.dec_next _).2 _ _ _ ek').trans rfl
        by_cases hw : objs.all (valWellFormed (strip G k)) = true
        · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hR
          split at hR
          · rename_i hsh
            simp only [Option.some.injEq, Prod.mk.injEq] at hR
            obtain ⟨rfl, rfl⟩ := hR
            refine ⟨k.writeCell a { rc := 1, tag := tag, objs := objs, scalars := scs }, ⟨k, ek', ?_⟩,
              strip_writeCell k _ ha, keep_trans hk' (keep_writeCell k _ ha)⟩
            simp only [all_wf_of_strip hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsh]
          · rename_i hsh
            obtain ⟨h2, e, hs, hk2⟩ := heapAlloc_strip (hnk ▸ hn) hR
            refine ⟨h2, ⟨k, ek', ?_⟩, hs, keep_trans hk' hk2⟩
            simp only [all_wf_of_strip hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsh]
            exact e
        · simp [hw] at hR
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hR ⊢
        obtain ⟨hD, eD, hR⟩ := hR
        obtain ⟨k, ek, rfl, hk⟩ := heapRcDec_strip eD
        have hnk : k.nextAddr = h.nextAddr := (_root_.ThreadRules.dec_next _).1 _ _ _ _ ek
        obtain ⟨h2, e, hs, hk2⟩ := heapAlloc_strip (hnk ▸ hn) hR
        exact ⟨h2, ⟨k, ek, e⟩, hs, keep_trans hk hk2⟩

theorem lookup_map_strip {G : List Addr} {h : Heap} {a : Addr} {β : Type} {f : HeapObj → β} {b : β}
    (hl : ((strip G h).lookup? a).map f = some b) : (h.lookup? a).map f = some b := by
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hl
  rw [(lookup_of_strip ho).2]; rfl

theorem evalPrimOp_strip {G : List Addr} {h : Heap} {op : PrimOp} {args : List Val} {v : Val}
    (he : evalPrimOp op args (strip G h) = some v) : evalPrimOp op args h = some v := by
  by_cases hp : NoPtr args
  · rwa [evalPrimOp_noPtr_indep op args h (strip G h) hp]
  · match args with
    | [] => exact absurd (fun _ h => absurd h List.not_mem_nil) hp
    | _ :: _ :: _ => exact absurd (evalPrimOp_long_noPtr he (by simp)) hp
    | [.word _ _] => exact absurd (fun _ h => by simp at h) hp
    | [.imm _] => exact absurd (fun _ h => by simp at h) hp
    | [.unit] => exact absurd (fun _ h => by simp at h) hp
    | [.ptr a] =>
      cases op <;> simp only [evalPrimOp] at he ⊢ <;> try cases he
      case copy =>
        split at he
        · rename_i hw; cases he; simp only [wf_of_strip hw, ↓reduceIte]
        · cases he
      case projObj idx =>
        obtain ⟨o, ho, he⟩ := Option.bind_eq_some_iff.mp he
        rw [(lookup_of_strip ho).2]; exact he
      case projScalar off s =>
        obtain ⟨o, ho, he⟩ := Option.bind_eq_some_iff.mp he
        rw [(lookup_of_strip ho).2]; exact he
      case ctorTag => exact lookup_map_strip he
      case isShared => exact lookup_map_strip he

theorem isLive_of_strip {G : List Addr} {h : Heap} {a : Addr} (hl : (strip G h).isLive a = true) :
    h.isLive a = true := wf_of_strip (v := .ptr a) hl

theorem evalGuard_strip {G : List Addr} {h : Heap} {env : VarEnv} : ∀ {g : GuardCond} {b : Bool},
    evalGuard g env (strip G h) = some b → evalGuard g env h = some b
  | .constBool _, _, he => he
  | .varTrue _, _, he => he
  | .wordEq _ _ _, _, he => he
  | .wordUlt _ _ _, _, he => he
  | .nonZero _ _, _, he => he
  | .hasTag v tag, b, he => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨x, hx, he⟩ := he
    refine ⟨x, hx, ?_⟩
    cases x with
    | ptr a => exact lookup_map_strip he
    | _ => exact he
  | .isUniqueObj v, b, he => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨x, hx, he⟩ := he
    refine ⟨x, hx, ?_⟩
    cases x with
    | ptr a => exact lookup_map_strip he
    | _ => exact he
  | .ptrDisjoint x y, b, he => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨v, hv, w, hw, he⟩ := he
    refine ⟨v, hv, w, hw, ?_⟩
    cases v <;> cases w <;> try exact he
    simp only at he ⊢
    split at he
    · rename_i hl
      simp only [Bool.and_eq_true] at hl
      simp only [isLive_of_strip hl.1, isLive_of_strip hl.2, Bool.and_self, ↓reduceIte]; exact he
    · cases he
  | .conj g1 g2, b, he => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at he ⊢
    obtain ⟨b1, h1, b2, h2, he⟩ := he
    exact ⟨b1, evalGuard_strip h1, b2, evalGuard_strip h2, he⟩

theorem matchCases_strip {G : List Addr} {h : Heap} {env : VarEnv} {s : Val} {d : Option Code} {r : VarEnv × Code} :
    ∀ {as : List (Alt Code)}, matchCases s (strip G h) env as d = some r → matchCases s h env as d = some r
  | [], hm => hm
  | .litAlt l b :: as, hm => by
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i e; simp only [e, ↓reduceIte]; exact hm
    · rename_i e; simp only [e]; exact matchCases_strip hm
  | .ctorAlt t os ss b :: as, hm => by
    cases s with
    | word _ _ => simp [matchCases] at hm
    | unit => simp [matchCases] at hm
    | imm n =>
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i e; simp only [e, ↓reduceIte]; exact hm
      · rename_i e; simp only [e]; exact matchCases_strip hm
    | ptr a =>
      simp only [matchCases] at hm ⊢
      cases hl : (strip G h).lookup? a with
      | none => simp [hl] at hm
      | some o =>
        simp only [hl] at hm
        simp only [(lookup_of_strip hl).2]
        by_cases e : (o.tag == t) = true
        · simp only [e, ↓reduceIte] at hm ⊢; exact hm
        · simp only [e] at hm ⊢; exact matchCases_strip hm

/-! ## Blank cells -/

/-- Exclusive, and without a reference to the heap. -/
def Blank (o : HeapObj) : Prop := o.rc = 1 ∧ o.scalars = [] ∧ ∀ v ∈ o.objs, v = .imm 0

theorem decList_imm (f : Nat) (h : Heap) : ∀ vs : List Val, (∀ v ∈ vs, v = .imm 0) → heapRcDecList f h vs = some h
  | [], _ => by simp [heapRcDecList]
  | v :: vs, hv => by
    rw [hv v List.mem_cons_self]
    simp only [heapRcDecList, heapRcDecAux, Option.bind_eq_bind, Option.bind_some]
    exact decList_imm f h vs fun w hw => hv w (List.mem_cons_of_mem _ hw)

/-- **What `del` means.** `ExpandDel` stores `box(0)` in the fields of an exclusive cell and drops it. The drop erases
that cell, and nothing else in the heap changes. -/
theorem heapRcDec_blank {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) (hb : Blank o) :
    heapRcDec h (.ptr a) 1 = some (h.eraseCell a) := by
  refine heapRcDec_of_aux (f := 1) ?_
  simp only [heapRcDecAux, hl, Option.bind_eq_bind, Option.bind_some, hb.1, Nat.lt_irrefl, ↓reduceIte]
  exact decList_imm 0 _ _ hb.2.2

theorem heapReuse_blank {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) (hb : Blank o) {tag : Nat}
    {objs : List Val} (hw : objs.all (valWellFormed (h.eraseCell a)) = true) :
    heapReuse h (.ptr a) tag objs [] =
      if o.objs.length = objs.length then
        some (.ptr a, (h.eraseCell a).writeCell a { rc := 1, tag := tag, objs := objs, scalars := [] })
      else heapAlloc (h.eraseCell a) tag objs [] := by
  simp only [heapReuse, hl, Option.bind_eq_bind, Option.bind_some, hb.1, beq_self_eq_true, ↓reduceIte,
    decList_imm _ _ _ hb.2.2, hw, Bool.not_true, Bool.false_eq_true, hb.2.1, List.map_nil, Bool.and_true, beq_iff_eq]

end LeanNative.Proofs.Passes.BlankCells
