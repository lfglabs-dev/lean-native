import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Proofs.Passes.HeapRcFuel

/-!
# Heaps with hidden cells (`LeanNative.Proofs.Passes.HiddenCells`)

A pass that keeps an object in registers runs beside a reference run that has the object on the heap.
`Rel n₀ ρ G hR hO` says that the two heaps are equal up to `ρ` once the cells in `G` are taken out of the
reference heap, and that no address that `ρ` maps is in `G`. Every heap operation on visible values keeps it
and leaves the hidden cells alone; `Rel.write_hidden`, `Rel.erase_hidden`, `Rel.alloc_hidden` change only
hidden cells, and `Rel.reveal` builds a hidden cell on the new heap.
-/

namespace LeanNative.Proofs.Passes.HiddenCells

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

/-- `h` without the cells in `G`. -/
def hide (G : Addr → Bool) (h : Heap) : Heap := { h with cells := h.cells.filter fun c => !G c.1 }

theorem lookup_hide (G : Addr → Bool) (h : Heap) (a : Addr) :
    (hide G h).lookup? a = if G a then none else h.lookup? a := by
  have key : ∀ l : List (Addr × HeapObj), (l.filter fun c => !G c.1).find? (·.1 == a) =
      if G a then none else l.find? (·.1 == a) := by
    intro l
    induction l with
    | nil => simp
    | cons c r ih =>
      by_cases hc : c.1 = a
      · subst hc
        cases hg : G c.1
        · simp [hg]
        · simp only [List.filter_cons, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          exact ih
      · have h1 : (c.1 == a) = false := by simp [hc]
        cases hg : G c.1 <;> simp [hg, h1, ih]
  simp only [hide, Heap.lookup?, key]
  cases G a <;> simp

theorem hide_none (h : Heap) : hide (fun _ => false) h = h := by
  have : h.cells.filter (fun _ => !false) = h.cells := List.filter_eq_self.mpr fun _ _ => rfl
  simp only [hide, this]

theorem hide_write {G : Addr → Bool} {a : Addr} (ha : G a = false) (h : Heap) (o : HeapObj) :
    hide G (h.writeCell a o) = (hide G h).writeCell a o := by
  simp only [hide, Heap.writeCell, List.filter_cons, ha, Bool.not_false, ↓reduceIte, List.filter_filter,
    Bool.and_comm]

theorem hide_erase (G : Addr → Bool) (a : Addr) (h : Heap) :
    hide G (h.eraseCell a) = (hide G h).eraseCell a := by
  simp only [hide, Heap.eraseCell, List.filter_filter, Bool.and_comm]

theorem filter_hidden {G : Addr → Bool} {a : Addr} (ha : G a = true) (l : List (Addr × HeapObj)) :
    (l.filter (·.1 != a)).filter (fun c => !G c.1) = l.filter fun c => !G c.1 := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases h : c.1 = a
  · simp [h, ha]
  · simp [h]

theorem hide_write_hidden {G : Addr → Bool} {a : Addr} (ha : G a = true) (h : Heap) (o : HeapObj) :
    hide G (h.writeCell a o) = hide G h := by
  simp only [hide, Heap.writeCell, List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    filter_hidden ha]

theorem hide_erase_hidden {G : Addr → Bool} {a : Addr} (ha : G a = true) (h : Heap) :
    hide G (h.eraseCell a) = hide G h := by
  simp only [hide, Heap.eraseCell, filter_hidden ha]

/-- The hidden cells of `h` are the same in `h'`. -/
def Same (G : Addr → Bool) (h h' : Heap) : Prop := ∀ a, G a = true → h'.lookup? a = h.lookup? a

theorem Same.trans {G : Addr → Bool} {h h' h'' : Heap} (a : Same G h h') (b : Same G h' h'') : Same G h h'' :=
  fun x hx => (b x hx).trans (a x hx)

structure Rel (n₀ : Nat) (ρ : AMap) (G : Addr → Bool) (hR hO : Heap) : Prop where
  base : HeapRel n₀ ρ (hide G hR) hO
  vis : ∀ a b, ρ a = some b → G a = false
  low : ∀ a, G a = true → n₀ ≤ a ∧ a < hR.nextAddr
  pos : CellsPos hR
  nodup : KeysNodup hR

theorem Rel.init {h : Heap} (hw : HeapWF h) : Rel h.nextAddr (idBelow h.nextAddr) (fun _ => false) h h where
  base := by rw [hide_none]; exact heapRel_init hw
  vis _ _ _ := rfl
  low _ h := by cases h
  pos := hw.1
  nodup := hw.2.1

section
variable {n₀ : Nat} {ρ : AMap} {G : Addr → Bool} {hR hO : Heap}

theorem Rel.lookup_eq (H : Rel n₀ ρ G hR hO) {a b : Addr} (hab : ρ a = some b) :
    (hide G hR).lookup? a = hR.lookup? a := by
  rw [lookup_hide, H.vis a b hab]; rfl

theorem Rel.lookup (H : Rel n₀ ρ G hR hO) {a b : Addr} {o : HeapObj} (hab : ρ a = some b)
    (hl : hR.lookup? a = some o) : ∃ o', hO.lookup? b = some o' ∧ ObjRel ρ o o' :=
  lookup_rel H.base hab ((H.lookup_eq hab).trans hl)

theorem Rel.wf_eq (H : Rel n₀ ρ G hR hO) {v w : Val} (hv : ValRel ρ v w) :
    valWellFormed (hide G hR) v = valWellFormed hR v := by
  cases v with
  | ptr a => obtain ⟨b, hb, -⟩ := hv; simp only [valWellFormed, Heap.isLive, H.lookup_eq hb]
  | word _ _ => rfl
  | imm _ => rfl
  | unit => rfl

theorem Rel.wf (H : Rel n₀ ρ G hR hO) {v w : Val} (hv : ValRel ρ v w) :
    valWellFormed hO w = valWellFormed hR v := (valWellFormed_rel H.base hv).trans (H.wf_eq hv)

theorem Rel.all_wf_eq (H : Rel n₀ ρ G hR hO) :
    ∀ {vs ws : List Val}, ValsRel ρ vs ws → vs.all (valWellFormed (hide G hR)) = vs.all (valWellFormed hR)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.all_cons, H.wf_eq h.1, H.all_wf_eq h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-! ## Operations on visible values -/

theorem Rel.write (H : Rel n₀ ρ G hR hO) {a b : Addr} (hab : ρ a = some b) {o o' : HeapObj}
    (ho : o.minRc ≤ o.rc) (hrel : ObjRel ρ o o') :
    Rel n₀ ρ G (hR.writeCell a o) (hO.writeCell b o') ∧ Same G hR (hR.writeCell a o) := by
  have hg := H.vis a b hab
  refine ⟨⟨?_, H.vis, H.low, cellsPos_writeCell H.pos a ho, keysNodup_writeCell H.nodup a o⟩, ?_⟩
  · rw [hide_write hg]; exact heapRel_write H.base hab ho hrel
  · intro c hc
    exact lookup_writeCell_ne _ _ (fun e => by rw [e, hc] at hg; cases hg)

theorem Rel.erase (H : Rel n₀ ρ G hR hO) {a b : Addr} (hab : ρ a = some b) :
    Rel n₀ ρ G (hR.eraseCell a) (hO.eraseCell b) ∧ Same G hR (hR.eraseCell a) := by
  have hg := H.vis a b hab
  refine ⟨⟨?_, H.vis, H.low, cellsPos_eraseCell H.pos a, keysNodup_eraseCell H.nodup a⟩, ?_⟩
  · rw [hide_erase]; exact heapRel_erase H.base hab
  · intro c hc
    exact lookup_eraseCell_ne _ (fun e => by rw [e, hc] at hg; cases hg)

theorem evalPrimOp_hide {op : PrimOp} {args : List Val} {h : Heap}
    (hv : ∀ a, Val.ptr a ∈ args → G a = false) : evalPrimOp op args (hide G h) = evalPrimOp op args h := by
  unfold evalPrimOp
  split <;> try rfl
  · rename_i v
    cases v with
    | ptr a =>
      have := hv a (List.mem_singleton_self _)
      have e : valWellFormed (hide G h) (.ptr a) = valWellFormed h (.ptr a) := by
        simp only [valWellFormed, Heap.isLive, lookup_hide, this, Bool.false_eq_true, ↓reduceIte]
      rw [e]
    | word _ _ => rfl
    | imm _ => rfl
    | unit => rfl
  all_goals
    rename_i a
    have := hv a (List.mem_singleton_self _)
    simp only [lookup_hide, this, Bool.false_eq_true, ↓reduceIte]

theorem valsRel_vis (H : Rel n₀ ρ G hR hO) :
    ∀ {vs ws : List Val}, ValsRel ρ vs ws → ∀ a, Val.ptr a ∈ vs → G a = false
  | [], _, _, _, h => absurd h List.not_mem_nil
  | v :: vs, w :: ws, hr, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨b, hb, -⟩ := hr.1; exact H.vis a b hb
    · exact valsRel_vis H hr.2 a h
  | _ :: _, [], hr, _, _ => hr.elim

theorem Rel.primOp (H : Rel n₀ ρ G hR hO) {op : PrimOp} {args args' : List Val} {v : Val}
    (hA : ValsRel ρ args args') (he : evalPrimOp op args hR = some v) :
    ∃ w, evalPrimOp op args' hO = some w ∧ ValRel ρ v w :=
  evalPrimOp_rel H.base hA ((evalPrimOp_hide (valsRel_vis H hA)).trans he)

theorem Rel.alloc (H : Rel n₀ ρ G hR hO) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} {hR' : Heap} (hobjs : ValsRel ρ objs objs')
    (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapAlloc hO tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      Rel n₀ ρ' G hR' hO' ∧ Same G hR hR' := by
  have hn : G hR.nextAddr = false := by
    cases h : G hR.nextAddr with
    | false => rfl
    | true => exact absurd (H.low _ h).2 (Nat.lt_irrefl _)
  have hA' : heapAlloc (hide G hR) tag objs scs = some (v, hide G hR') := by
    unfold heapAlloc at hA ⊢
    rw [H.all_wf_eq hobjs]
    split at hA
    · cases hA
    · rename_i hw
      rw [ite_eq_right hw]
      simp only [Option.some.injEq, Prod.mk.injEq] at hA ⊢
      obtain ⟨rfl, rfl⟩ := hA
      refine ⟨rfl, ?_⟩
      have := hide_write hn hR ⟨1, tag, objs, scs, false⟩
      simp only [hide, Heap.writeCell, Heap.mk.injEq] at this ⊢
      exact ⟨this.1.symm, trivial⟩
  obtain ⟨w, hO', h1, h2, h3, h4⟩ := heapAlloc_rel H.base hobjs hA'
  refine ⟨_, w, hO', h1, h2, h3, ?_⟩
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    refine ⟨⟨h4, ?_, ?_, cellsPos_writeCell H.pos _ (Nat.le_refl 1), keysNodup_writeCell H.nodup _ _⟩, ?_⟩
    · intro a b hab
      simp only [allocMap] at hab
      split at hab
      · rename_i e; rw [e]; exact hn
      · exact H.vis a b hab
    · intro a ha; exact ⟨(H.low a ha).1, Nat.lt_succ_of_lt (H.low a ha).2⟩
    · intro c hc
      exact lookup_writeCell_ne hR _ (fun e => by rw [← e, hn] at hc; cases hc)

theorem Rel.rcInc (H : Rel n₀ ρ G hR hO) {v w : Val} (hv : ValRel ρ v w) {n : Nat} {hR' : Heap}
    (hI : heapRcInc hR v n = some hR') :
    ∃ hO', heapRcInc hO w n = some hO' ∧ Rel n₀ ρ G hR' hO' ∧ Same G hR hR' := by
  unfold heapRcInc at hI ⊢
  by_cases hn : (n == 0) = true
  · simp only [hn, ↓reduceIte] at hI ⊢
    rw [H.wf hv]
    by_cases hw : valWellFormed hR v = true
    · simp only [hw, ↓reduceIte, Option.some.injEq] at hI ⊢
      exact ⟨hO, rfl, hI ▸ ⟨H, fun _ _ => rfl⟩⟩
    · simp [hw] at hI
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hI ⊢
    rcases valRel_cases hv with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, hp⟩
    · cases hl : hR.lookup? a with
      | none => simp [hl] at hI
      | some o =>
        obtain ⟨o', ho', hrel⟩ := H.lookup hab hl
        simp only [hl, ho', hrel.2.2.2.2] at hI ⊢
        by_cases hp : o.pers = true
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hI ⊢
          exact ⟨hO, rfl, hI ▸ ⟨H, fun _ _ => rfl⟩⟩
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hI ⊢
          subst hI
          have := Heap.lookup?_pos hl
          exact ⟨_, rfl, H.write hab (by simp only [HeapObj.minRc, Bool.false_eq_true, ↓reduceIte]; omega)
            ⟨by simp only [hrel.1], hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, rfl⟩⟩
    · cases w with
      | ptr a => exact absurd rfl (hp a)
      | word _ _ => simp only [Option.some.injEq] at hI ⊢; exact ⟨hO, rfl, hI ▸ ⟨H, fun _ _ => rfl⟩⟩
      | imm _ => simp only [Option.some.injEq] at hI ⊢; exact ⟨hO, rfl, hI ▸ ⟨H, fun _ _ => rfl⟩⟩
      | unit => simp only [Option.some.injEq] at hI ⊢; exact ⟨hO, rfl, hI ▸ ⟨H, fun _ _ => rfl⟩⟩

end

section
variable {n₀ : Nat} {ρ : AMap} {G : Addr → Bool}

mutual
theorem Rel.rcDecAux : ∀ (f : Nat) {hR hO : Heap} {v w : Val} {n : Nat} {hR' : Heap},
    Rel n₀ ρ G hR hO → ValRel ρ v w → heapRcDecAux f hR v n = some hR' →
    ∃ hO', heapRcDecAux f hO w n = some hO' ∧ Rel n₀ ρ G hR' hO' ∧ Same G hR hR'
  | f, hR, hO, v, w, 0, hR', H, hv, hD => by
    simp only [heapRcDecAux] at hD ⊢
    rw [H.wf hv]
    by_cases hw : valWellFormed hR v = true
    · simp only [hw, ↓reduceIte, Option.some.injEq] at hD ⊢
      exact ⟨hO, rfl, hD ▸ ⟨H, fun _ _ => rfl⟩⟩
    · simp [hw] at hD
  | f, hR, hO, v, w, k + 1, hR', H, hv, hD => by
    rcases valRel_cases hv with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, hp⟩
    · simp only [heapRcDecAux] at hD ⊢
      cases hl : hR.lookup? a with
      | none => simp [hl] at hD
      | some o =>
        obtain ⟨o', ho', hrel⟩ := H.lookup hab hl
        simp only [hl, ho', Option.bind_eq_bind, Option.bind_some, hrel.1, hrel.2.2.2.2] at hD ⊢
        by_cases hp : o.pers = true
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hD ⊢
          exact ⟨hO, rfl, hD ▸ ⟨H, fun _ _ => rfl⟩⟩
        simp only [hp, Bool.false_eq_true, ↓reduceIte] at hD ⊢
        by_cases h1 : o.rc < k + 1
        · simp [h1] at hD
        · by_cases h2 : k + 1 < o.rc
          · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD ⊢
            subst hD
            exact ⟨_, rfl, H.write hab (by simp only [HeapObj.minRc, Bool.false_eq_true, ↓reduceIte]; omega)
              ⟨rfl, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, rfl⟩⟩
          · simp only [h1, h2, ↓reduceIte] at hD ⊢
            match hf : f, hD with
            | 0, hD => simp at hD
            | f' + 1, hD =>
              simp only at hD ⊢
              obtain ⟨H1, S1⟩ := H.erase hab
              obtain ⟨hO', e, H2, S2⟩ := Rel.rcDecList f' H1 hrel.2.2.2.1 hD
              exact ⟨hO', e, H2, S1.trans S2⟩
    · cases w with
      | ptr a => exact absurd rfl (hp a)
      | word _ _ =>
        simp only [heapRcDecAux, Option.some.injEq] at hD ⊢; exact ⟨hO, rfl, hD ▸ ⟨H, fun _ _ => rfl⟩⟩
      | imm _ =>
        simp only [heapRcDecAux, Option.some.injEq] at hD ⊢; exact ⟨hO, rfl, hD ▸ ⟨H, fun _ _ => rfl⟩⟩
      | unit =>
        simp only [heapRcDecAux, Option.some.injEq] at hD ⊢; exact ⟨hO, rfl, hD ▸ ⟨H, fun _ _ => rfl⟩⟩
  termination_by f => (f, 0)

theorem Rel.rcDecList : ∀ (f : Nat) {vs ws : List Val} {hR hO hR' : Heap},
    Rel n₀ ρ G hR hO → ValsRel ρ vs ws → heapRcDecList f hR vs = some hR' →
    ∃ hO', heapRcDecList f hO ws = some hO' ∧ Rel n₀ ρ G hR' hO' ∧ Same G hR hR'
  | f, [], [], hR, hO, hR', H, _, hL => by
    simp only [heapRcDecList, Option.some.injEq] at hL
    exact ⟨hO, by simp [heapRcDecList], hL ▸ ⟨H, fun _ _ => rfl⟩⟩
  | f, v :: vs, w :: ws, hR, hO, hR', H, hvs, hL => by
    simp only [heapRcDecList] at hL ⊢
    cases h1 : heapRcDecAux f hR v 1 with
    | none => simp [h1] at hL
    | some hR1 =>
      obtain ⟨hO1, h1', H1, S1⟩ := Rel.rcDecAux f H hvs.1 h1
      simp only [h1, h1', Option.bind_eq_bind, Option.bind_some] at hL ⊢
      obtain ⟨hO', e, H2, S2⟩ := Rel.rcDecList f H1 hvs.2 hL
      exact ⟨hO', e, H2, S1.trans S2⟩
  | _, [], _ :: _, _, _, _, _, h, _ => h.elim
  | _, _ :: _, [], _, _, _, _, h, _ => h.elim
  termination_by f vs => (f, vs.length + 1)
end

theorem Rel.rcDec {hR hO : Heap} (H : Rel n₀ ρ G hR hO) {v w : Val} (hv : ValRel ρ v w) {n : Nat}
    {hR' : Heap} (hD : heapRcDec hR v n = some hR') :
    ∃ hO', heapRcDec hO w n = some hO' ∧ Rel n₀ ρ G hR' hO' ∧ Same G hR hR' := by
  obtain ⟨hO', h1, h2⟩ := H.rcDecAux _ hv hD
  exact ⟨hO', heapRcDec_of_aux h1, h2⟩

theorem Rel.reuse {hR hO : Heap} (H : Rel n₀ ρ G hR hO) {sR sO : Val} (hs : ValRel ρ sR sO) {tag : Nat}
    {objs objs' : List Val} {scs : List (ScalarTy × BitVec 64)} {v : Val} {hR' : Heap}
    (hobjs : ValsRel ρ objs objs') (hU : heapReuse hR sR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapReuse hO sO tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      Rel n₀ ρ' G hR' hO' ∧ Same G hR hR' := by
  rcases valRel_cases hs with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, hp⟩
  · simp only [heapReuse] at hU ⊢
    cases hl : hR.lookup? a with
    | none => simp [hl] at hU
    | some o =>
      obtain ⟨o', ho', hrel⟩ := H.lookup hab hl
      simp only [hl, ho', Option.bind_eq_bind, Option.bind_some, hrel.1] at hU ⊢
      by_cases h1 : (o.rc == 1) = true
      · simp only [h1, ↓reduceIte] at hU ⊢
        cases hd : heapRcDecList hR.cells.length (hR.eraseCell a) o.objs with
        | none => simp [hd] at hU
        | some hD =>
          obtain ⟨H1, S1⟩ := H.erase hab
          obtain ⟨hD', hd', HD, S2⟩ := H1.rcDecList _ hrel.2.2.2.1 hd
          have hlen : (hO.eraseCell b).cells.length ≤ hO.cells.length := List.length_filter_le _ _
          rw [heapRcDecList_fuel _ hd' _ hlen]
          simp only [hd, Option.bind_some] at hU ⊢
          have hall : objs'.all (valWellFormed hD') = objs.all (valWellFormed hD) :=
            (all_wf_rel HD.base hobjs).trans (HD.all_wf_eq hobjs)
          rw [hall]
          by_cases hw : objs.all (valWellFormed hD) = true
          · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hU ⊢
            rw [hrel.2.2.1, valsRel_length hrel.2.2.2.1, valsRel_length hobjs]
            by_cases hc : (o.objs.length == objs.length &&
                (layoutScalars o.scalars).map Prod.fst == (layoutScalars scs).map Prod.fst) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hU ⊢
              obtain ⟨rfl, rfl⟩ := hU
              obtain ⟨H3, S3⟩ := HD.write hab (o := ⟨1, tag, objs, scs, false⟩) (o' := ⟨1, tag, objs', scs, false⟩)
                (Nat.le_refl 1) ⟨rfl, rfl, rfl, hobjs, rfl⟩
              exact ⟨ρ, _, _, ⟨rfl, rfl⟩, aext_refl ρ, ⟨b, hab, rfl⟩, H3, (S1.trans S2).trans S3⟩
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hU ⊢
              obtain ⟨ρ', w, hO', e, h2, h3, h4, h5⟩ := HD.alloc hobjs hU
              exact ⟨ρ', w, hO', e, h2, h3, h4, (S1.trans S2).trans h5⟩
          · simp [hw] at hU
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hU ⊢
        cases hd : heapRcDec hR (.ptr a) 1 with
        | none => simp [hd] at hU
        | some hD =>
          obtain ⟨hD', hd', HD, S1⟩ := H.rcDec (v := .ptr a) (w := .ptr b) ⟨b, hab, rfl⟩ hd
          rw [hd']
          simp only [hd, Option.bind_some] at hU ⊢
          obtain ⟨ρ', w, hO', e, h2, h3, h4, h5⟩ := HD.alloc hobjs hU
          exact ⟨ρ', w, hO', e, h2, h3, h4, S1.trans h5⟩
  · cases sO with
    | ptr a => exact absurd rfl (hp a)
    | imm _ => exact H.alloc hobjs hU
    | word _ _ => simp [heapReuse] at hU
    | unit => simp [heapReuse] at hU

/-! ## Changes of hidden cells -/

variable {hR hO : Heap}

theorem Rel.write_hidden (H : Rel n₀ ρ G hR hO) {a : Addr} (ha : G a = true) {o : HeapObj} (ho : o.minRc ≤ o.rc) :
    Rel n₀ ρ G (hR.writeCell a o) hO :=
  ⟨by rw [hide_write_hidden ha]; exact H.base, H.vis, H.low, cellsPos_writeCell H.pos a ho,
    keysNodup_writeCell H.nodup a o⟩

theorem Rel.erase_hidden (H : Rel n₀ ρ G hR hO) {a : Addr} (ha : G a = true) :
    Rel n₀ ρ G (hR.eraseCell a) hO :=
  ⟨by rw [hide_erase_hidden ha]; exact H.base, H.vis, H.low, cellsPos_eraseCell H.pos a,
    keysNodup_eraseCell H.nodup a⟩

/-- `G` and one more address. -/
def more (G : Addr → Bool) (a : Addr) : Addr → Bool := fun x => x == a || G x
/-- `G` without one address. -/
def less (G : Addr → Bool) (a : Addr) : Addr → Bool := fun x => x != a && G x

theorem hide_more {a : Addr} {h : Heap} (o : HeapObj) (hn : h.lookup? a = none) (hp : CellsPos h) :
    (hide (more G a) (h.writeCell a o)).cells = (hide G h).cells := by
  have hc : ∀ c ∈ h.cells, c.1 ≠ a := by
    intro c hc e
    have := live_of_mem_keys hp (List.mem_map.mpr ⟨c, hc, e⟩)
    simp [Heap.isLive, hn] at this
  simp only [hide, Heap.writeCell, List.filter_cons, more, beq_self_eq_true, Bool.true_or, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, List.filter_filter]
  apply List.filter_congr
  intro c hm
  have h1 : (c.1 == a) = false := by simp [hc c hm]
  have h2 : (c.1 != a) = true := by simp [hc c hm]
  simp only [h1, h2, Bool.false_or, Bool.and_true]

/-- Hidden cells that are not live need not be hidden. -/
theorem Rel.clear (H : Rel n₀ ρ G hR hO) (hn : ∀ a, G a = true → hR.lookup? a = none) :
    Rel n₀ ρ (fun _ => false) hR hO where
  base := by
    have : hide G hR = hR := by
      have : hR.cells.filter (fun c => !G c.1) = hR.cells := List.filter_eq_self.mpr fun c hc => by
        cases hg : G c.1 with
        | false => rfl
        | true =>
          have := live_of_mem_keys H.pos (List.mem_map.mpr ⟨c, hc, rfl⟩)
          simp [Heap.isLive, hn _ hg] at this
      simp only [hide, this]
    rw [hide_none, ← this]; exact H.base
  vis _ _ _ := rfl
  low _ h := by cases h
  pos := H.pos
  nodup := H.nodup

theorem Rel.next_none (H : Rel n₀ ρ G hR hO) : hR.lookup? hR.nextAddr = none ∧ ρ hR.nextAddr = none ∧
    G hR.nextAddr = false := by
  have hr : ρ hR.nextAddr = none := by
    cases h : ρ hR.nextAddr with
    | none => rfl
    | some b => exact absurd (H.base.bound _ _ h).1 (Nat.lt_irrefl _)
  have hg : G hR.nextAddr = false := by
    cases h : G hR.nextAddr with
    | false => rfl
    | true => exact absurd (H.low _ h).2 (Nat.lt_irrefl _)
  refine ⟨?_, hr, hg⟩
  cases h : hR.lookup? hR.nextAddr with
  | none => rfl
  | some o =>
    have : (hide G hR).isLive hR.nextAddr = true := by simp [Heap.isLive, lookup_hide, hg, h]
    obtain ⟨b, hb⟩ := H.base.liveR _ this
    rw [hr] at hb; cases hb

theorem Rel.alloc_hidden (H : Rel n₀ ρ G hR hO) (o : HeapObj) (ho : o.minRc ≤ o.rc) :
    Rel n₀ ρ (more G hR.nextAddr) { hR.writeCell hR.nextAddr o with nextAddr := hR.nextAddr + 1 } hO := by
  obtain ⟨hl, hr, hg⟩ := H.next_none
  have hh : hide (more G hR.nextAddr) { hR.writeCell hR.nextAddr o with nextAddr := hR.nextAddr + 1 } =
      { hide G hR with nextAddr := hR.nextAddr + 1 } := by
    have := hide_more (G := G) o hl H.pos
    simp only [hide, Heap.mk.injEq] at this ⊢
    exact ⟨this, trivial⟩
  refine ⟨?_, ?_, ?_, cellsPos_writeCell H.pos _ ho, keysNodup_writeCell H.nodup _ _⟩
  · rw [hh]
    exact ⟨H.base.inj, H.base.fixes, Nat.le_succ_of_le H.base.n0R, H.base.n0O,
      fun a b h => ⟨Nat.lt_succ_of_lt (H.base.bound a b h).1, (H.base.bound a b h).2⟩, H.base.liveR,
      H.base.liveO, H.base.corr, H.base.posR, H.base.posO, H.base.nodupR, H.base.nodupO⟩
  · intro a b hab
    have : a ≠ hR.nextAddr := fun e => by rw [e, hr] at hab; cases hab
    simp [more, this, H.vis a b hab]
  · intro a ha
    simp only [more, Bool.or_eq_true, beq_iff_eq] at ha
    rcases ha with rfl | ha
    · exact ⟨H.base.n0R, Nat.lt_succ_self _⟩
    · exact ⟨(H.low a ha).1, Nat.lt_succ_of_lt (H.low a ha).2⟩

/-- A hidden cell is built on the new heap. -/
theorem Rel.reveal (H : Rel n₀ ρ G hR hO) {a : Addr} (ha : G a = true) {o o' : HeapObj}
    (hl : hR.lookup? a = some o) (hrel : ObjRel ρ o o') :
    AExt ρ (allocMap ρ a hO.nextAddr) ∧ Rel n₀ (allocMap ρ a hO.nextAddr) (less G a) hR
      { hO.writeCell hO.nextAddr o' with nextAddr := hO.nextAddr + 1 } := by
  have hr : ρ a = none := by
    cases h : ρ a with
    | none => rfl
    | some b => rw [H.vis a b h] at ha; cases ha
  have hext : AExt ρ (allocMap ρ a hO.nextAddr) := by
    intro x b hx
    have : x ≠ a := fun e => by rw [e, hr] at hx; cases hx
    simp only [allocMap, this, ↓reduceIte]; exact hx
  have hnO : ∀ x, ρ x ≠ some hO.nextAddr := fun x hc =>
    absurd (H.base.bound _ _ hc).2 (Nat.lt_irrefl _)
  have ho' : o'.minRc ≤ o'.rc := by rw [hrel.minRc_eq, hrel.1]; exact Heap.lookup?_minRc hl
  have cases_map : ∀ {x b}, allocMap ρ a hO.nextAddr x = some b →
      (x = a ∧ b = hO.nextAddr) ∨ (x ≠ a ∧ ρ x = some b) := by
    intro x b h
    simp only [allocMap] at h
    split at h
    · cases h; exact .inl ⟨by assumption, rfl⟩
    · exact .inr ⟨by assumption, h⟩
  have look : ∀ x, (hide (less G a) hR).lookup? x = if x = a then some o else (hide G hR).lookup? x := by
    intro x
    rw [lookup_hide, lookup_hide]
    by_cases e : x = a
    · subst e; simp [less, hl]
    · simp [less, e]
  refine ⟨hext, ⟨⟨?_, ?_, H.base.n0R, Nat.le_succ_of_le H.base.n0O, ?_, ?_, ?_, ?_, ?_,
    cellsPos_writeCell H.base.posO _ ho', ?_, keysNodup_writeCell H.base.nodupO _ _⟩, ?_, ?_, H.pos, H.nodup⟩⟩
  · intro x y b h1 h2
    rcases cases_map h1 with ⟨rfl, rfl⟩ | ⟨_, h1'⟩ <;> rcases cases_map h2 with ⟨h3, h⟩ | ⟨_, h2'⟩
    · exact h3.symm
    · exact absurd h2' (hnO _)
    · exact absurd (h ▸ h1') (hnO _)
    · exact H.base.inj _ _ _ h1' h2'
  · intro x b h h2
    rcases cases_map h with ⟨rfl, rfl⟩ | ⟨_, h1⟩
    · rcases h2 with h2 | h2
      · exact absurd h2 (Nat.not_lt.mpr (H.low _ ha).1)
      · exact absurd h2 (Nat.not_lt.mpr H.base.n0O)
    · exact H.base.fixes _ _ h1 h2
  · intro x b h
    rcases cases_map h with ⟨rfl, rfl⟩ | ⟨_, h1⟩
    · exact ⟨(H.low _ ha).2, Nat.lt_succ_self _⟩
    · exact ⟨(H.base.bound _ _ h1).1, Nat.lt_succ_of_lt (H.base.bound _ _ h1).2⟩
  · intro x hx
    unfold Heap.isLive at hx
    rw [look] at hx
    by_cases e : x = a
    · exact ⟨hO.nextAddr, by simp [allocMap, e]⟩
    · rw [ite_eq_right e] at hx
      obtain ⟨b, hb⟩ := H.base.liveR x hx
      exact ⟨b, hext _ _ hb⟩
  · intro b hb
    by_cases e : b = hO.nextAddr
    · exact ⟨a, by simp [allocMap, e]⟩
    · unfold Heap.isLive at hb
      rw [show ({ hO.writeCell hO.nextAddr o' with nextAddr := hO.nextAddr + 1 } : Heap).lookup? b
        = (hO.writeCell hO.nextAddr o').lookup? b from rfl, lookup_writeCell_ne _ _ (Ne.symm e)] at hb
      obtain ⟨x, hx⟩ := H.base.liveO b hb
      exact ⟨x, hext _ _ hx⟩
  · intro x b h
    rw [look]
    show OptObjRel _ _ ((hO.writeCell hO.nextAddr o').lookup? b)
    rcases cases_map h with ⟨rfl, rfl⟩ | ⟨e, h1⟩
    · rw [ite_eq_left rfl, lookup_writeCell_self _ _ _ ho']; exact objRel_mono hext hrel
    · rw [ite_eq_right e, lookup_writeCell_ne _ _ (fun e => hnO x (h1.trans (congrArg some e.symm)))]
      exact optObjRel_mono hext (H.base.corr _ _ h1)
  · intro c hc
    exact H.pos c (List.mem_filter.mp hc).1
  · exact List.Nodup.sublist ((List.filter_sublist).map _) H.nodup
  · intro x b h
    rcases cases_map h with ⟨rfl, rfl⟩ | ⟨e, h1⟩
    · simp [less]
    · simp [less, H.vis _ _ h1]
  · intro x hx
    simp only [less, Bool.and_eq_true] at hx
    exact H.low x hx.2

end

/-! ## What a caller can observe -/

theorem denote_pos {f : Nat} {h : Heap} {v : Val} {t : ValTree} : denoteAux f h v = some t → 0 < sizeOf t := by
  intro _; cases t <;> simp <;> omega

mutual
theorem denoteAux_erase {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) {ta : ValTree}
    (ha : ∀ g t, denoteAux g h (.ptr a) = some t → t = ta) :
    ∀ (f : Nat) (v : Val) (t : ValTree), denoteAux f h v = some t → sizeOf t < sizeOf ta →
      denoteAux f (h.eraseCell a) v = some t
  | f, .word s x, t, hd, _ => by cases f <;> simpa [denoteAux] using hd
  | f, .imm k, t, hd, _ => by cases f <;> simpa [denoteAux] using hd
  | f, .unit, t, hd, _ => by cases f <;> simpa [denoteAux] using hd
  | 0, .ptr b, t, hd, _ => by simp [denoteAux] at hd
  | f + 1, .ptr b, t, hd, hs => by
    by_cases e : a = b
    · subst e; rw [ha _ _ hd] at hs; exact absurd hs (Nat.lt_irrefl _)
    · simp only [denoteAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd ⊢
      obtain ⟨o', ho', ts, hts, rfl⟩ := hd
      refine ⟨o', (lookup_eraseCell_ne h e).trans ho', ts, ?_, rfl⟩
      exact denoteListAux_erase hl ha f _ _ hts (by simp at hs ⊢; omega)
theorem denoteListAux_erase {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) {ta : ValTree}
    (ha : ∀ g t, denoteAux g h (.ptr a) = some t → t = ta) :
    ∀ (f : Nat) (vs : List Val) (ts : List ValTree), denoteListAux f h vs = some ts → sizeOf ts < sizeOf ta →
      denoteListAux f (h.eraseCell a) vs = some ts
  | f, [], ts, hd, _ => by simpa [denoteListAux] using hd
  | f, v :: vs, ts, hd, hs => by
    simp only [denoteListAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd ⊢
    obtain ⟨t, ht, r, hr, rfl⟩ := hd
    simp only [List.cons.sizeOf_spec] at hs
    exact ⟨t, denoteAux_erase hl ha f v t ht (by omega), r, denoteListAux_erase hl ha f vs r hr (by omega), rfl⟩
end

mutual
theorem denoteAux_up {h : Heap} : ∀ (f g : Nat) (v : Val) (t : ValTree), f ≤ g → denoteAux f h v = some t →
    denoteAux g h v = some t
  | f, g, .word s x, t, _, hd => by cases f <;> cases g <;> simpa [denoteAux] using hd
  | f, g, .imm k, t, _, hd => by cases f <;> cases g <;> simpa [denoteAux] using hd
  | f, g, .unit, t, _, hd => by cases f <;> cases g <;> simpa [denoteAux] using hd
  | 0, _, .ptr b, t, _, hd => by simp [denoteAux] at hd
  | f + 1, 0, .ptr b, t, hg, hd => by omega
  | f + 1, g + 1, .ptr b, t, hg, hd => by
    simp only [denoteAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd ⊢
    obtain ⟨o', ho', ts, hts, rfl⟩ := hd
    exact ⟨o', ho', ts, denoteListAux_up f g _ _ (by omega) hts, rfl⟩
theorem denoteListAux_up {h : Heap} : ∀ (f g : Nat) (vs : List Val) (ts : List ValTree), f ≤ g →
    denoteListAux f h vs = some ts → denoteListAux g h vs = some ts
  | f, g, [], ts, _, hd => by simpa [denoteListAux] using hd
  | f, g, v :: vs, ts, hg, hd => by
    simp only [denoteListAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd ⊢
    obtain ⟨t, ht, r, hr, rfl⟩ := hd
    exact ⟨t, denoteAux_up f g v t hg ht, r, denoteListAux_up f g vs r hg hr, rfl⟩
end

/-- A value has the same tree for all amounts of fuel that give one. -/
theorem denoteAux_unique {h : Heap} {f g : Nat} {v : Val} {t u : ValTree} (h1 : denoteAux f h v = some t)
    (h2 : denoteAux g h v = some u) : u = t := by
  rcases Nat.le_total f g with l | l
  · exact Option.some.inj (h2.symm.trans (denoteAux_up f g v t l h1))
  · exact Option.some.inj ((denoteAux_up g f v u l h2).symm.trans h1)

theorem denoteList_of_all {h : Heap} (g : Nat) : ∀ (f : Nat) (vs : List Val) (ts : List ValTree),
    denoteListAux f h vs = some ts →
    (∀ v ∈ vs, ∀ t, denoteAux f h v = some t → denoteAux g h v = some t) → denoteListAux g h vs = some ts
  | f, [], ts, hd, _ => by simpa [denoteListAux] using hd
  | f, v :: vs, ts, hd, ha => by
    simp only [denoteListAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd ⊢
    obtain ⟨t, ht, r, hr, rfl⟩ := hd
    exact ⟨t, ha v List.mem_cons_self t ht, r,
      denoteList_of_all g f vs r hr (fun v hv => ha v (List.mem_cons_of_mem _ hv)), rfl⟩

/-- One unit of fuel for each cell is enough. -/
theorem denoteAux_fuel : ∀ (n : Nat) (h : Heap), h.cells.length ≤ n → ∀ (f : Nat) (v : Val) (t : ValTree),
    denoteAux f h v = some t → denoteAux n h v = some t
  | n, h, hn, f, .word s x, t, hd => by cases f <;> cases n <;> simpa [denoteAux] using hd
  | n, h, hn, f, .imm k, t, hd => by cases f <;> cases n <;> simpa [denoteAux] using hd
  | n, h, hn, f, .unit, t, hd => by cases f <;> cases n <;> simpa [denoteAux] using hd
  | n, h, hn, 0, .ptr b, t, hd => by simp [denoteAux] at hd
  | n, h, hn, f + 1, .ptr b, t, hd => by
    have hd0 := hd
    simp only [denoteAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd
    obtain ⟨o, ho, ts, hts, rfl⟩ := hd
    have hlt := eraseCell_length_lt ho
    match n, hn with
    | 0, hn => omega
    | n + 1, hn =>
      simp only [denoteAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq]
      refine ⟨o, ho, ts, ?_, rfl⟩
      have h1 := denoteListAux_erase ho (ta := .node o.tag ts o.scalars)
        (fun g u hu => denoteAux_unique hd0 hu) f _ _ hts (by simp; omega)
      have h2 := denoteList_of_all n f _ _ h1
        (fun v _ t ht => denoteAux_fuel n (h.eraseCell b) (by omega) f v t ht)
      -- back to the whole heap
      exact back n _ _ h2
where
  back {h : Heap} {b : Addr} : ∀ (n : Nat) (vs : List Val) (ts : List ValTree),
      denoteListAux n (h.eraseCell b) vs = some ts → denoteListAux n h vs = some ts := fun n vs ts =>
    denoteListAux_sub (fun a o hl => by
      by_cases e : b = a
      · subst e; rw [lookup_eraseCell_self] at hl; cases hl
      · rwa [lookup_eraseCell_ne _ e] at hl) n vs ts
  denoteAux_sub {h h' : Heap} (hs : ∀ a o, h.lookup? a = some o → h'.lookup? a = some o) :
      ∀ (n : Nat) (v : Val) (t : ValTree), denoteAux n h v = some t → denoteAux n h' v = some t
    | f, .word s x, t, hd => by cases f <;> simpa [denoteAux] using hd
    | f, .imm k, t, hd => by cases f <;> simpa [denoteAux] using hd
    | f, .unit, t, hd => by cases f <;> simpa [denoteAux] using hd
    | 0, .ptr b, t, hd => by simp [denoteAux] at hd
    | f + 1, .ptr b, t, hd => by
      simp only [denoteAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd ⊢
      obtain ⟨o', ho', ts, hts, rfl⟩ := hd
      exact ⟨o', hs _ _ ho', ts, denoteListAux_sub hs f _ _ hts, rfl⟩
  denoteListAux_sub {h h' : Heap} (hs : ∀ a o, h.lookup? a = some o → h'.lookup? a = some o) :
      ∀ (n : Nat) (vs : List Val) (ts : List ValTree), denoteListAux n h vs = some ts →
        denoteListAux n h' vs = some ts
    | f, [], ts, hd => by simpa [denoteListAux] using hd
    | f, v :: vs, ts, hd => by
      simp only [denoteListAux, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hd ⊢
      obtain ⟨t, ht, r, hr, rfl⟩ := hd
      exact ⟨t, denoteAux_sub hs f v t ht, r, denoteListAux_sub hs f vs r hr, rfl⟩

section
variable {n₀ : Nat} {ρ : AMap} {G : Addr → Bool} {hR hO : Heap}

mutual
theorem denoteAux_hide (H : Rel n₀ ρ G hR hO) : ∀ (f : Nat) {v w : Val}, ValRel ρ v w →
    denoteAux f (hide G hR) v = denoteAux f hR v
  | f, .word _ _, _, _ => by cases f <;> simp [denoteAux]
  | f, .imm _, _, _ => by cases f <;> simp [denoteAux]
  | f, .unit, _, _ => by cases f <;> simp [denoteAux]
  | 0, .ptr _, _, _ => by simp [denoteAux]
  | f + 1, .ptr a, _, h => by
    obtain ⟨b, hab, -⟩ := h
    simp only [denoteAux, H.lookup_eq hab]
    cases hl : hR.lookup? a with
    | none => rfl
    | some o =>
      obtain ⟨o', -, hrel⟩ := H.lookup hab hl
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [denoteListAux_hide H f hrel.2.2.2.1]
theorem denoteListAux_hide (H : Rel n₀ ρ G hR hO) : ∀ (f : Nat) {vs ws : List Val}, ValsRel ρ vs ws →
    denoteListAux f (hide G hR) vs = denoteListAux f hR vs
  | _, [], [], _ => by simp [denoteListAux]
  | f, _ :: _, _ :: _, h => by simp only [denoteListAux]; rw [denoteAux_hide H f h.1, denoteListAux_hide H f h.2]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
end

theorem Rel.denote_eq (H : Rel n₀ ρ G hR hO) {v w : Val} (hv : ValRel ρ v w) :
    denote (hide G hR) v = denote hR v := by
  unfold denote
  have hle : (hide G hR).cells.length ≤ hR.cells.length := List.length_filter_le _ _
  rw [denoteAux_hide H _ hv]
  cases h1 : denoteAux (hR.cells.length + 1) hR v with
  | some t =>
    rw [← denoteAux_hide H _ hv] at h1 ⊢
    exact denoteAux_fuel _ _ (Nat.le_succ _) _ _ _ h1
  | none =>
    cases h2 : denoteAux ((hide G hR).cells.length + 1) hR v with
    | none => rfl
    | some t => rw [denoteAux_up _ _ _ _ (Nat.succ_le_succ hle) h2] at h1; cases h1

theorem Rel.obs (H : Rel n₀ ρ G hR hO) {v w : Val} (hv : ValRel ρ v w) {roots : List Addr}
    (hroots : ∀ r ∈ roots, r < n₀) : ObsEquiv roots v hR w hO := by
  have h1 := obsEquiv_of_heapRel H.base hv hroots
  unfold ObsEquiv observe at h1 ⊢
  rw [← h1, H.denote_eq hv]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hg : G r = false := by
    cases h : G r with
    | false => rfl
    | true => exact absurd (hroots r hr) (Nat.not_lt.mpr (H.low r h).1)
  have hlive : (hide G hR).isLive r = hR.isLive r := by simp [Heap.isLive, lookup_hide, hg]
  rw [hlive]
  cases hl : hR.isLive r with
  | false => rw [denote_dead hl, denote_dead (hlive.trans hl)]
  | true =>
    obtain ⟨b, hb⟩ := H.base.liveR r (hlive.trans hl)
    rw [H.denote_eq (v := .ptr r) (w := .ptr b) ⟨b, hb, rfl⟩]
end

end LeanNative.Proofs.Passes.HiddenCells
