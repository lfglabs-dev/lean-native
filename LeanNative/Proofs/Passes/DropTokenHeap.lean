import LeanNative.Proofs.Passes.BlankCells
import LeanNative.Proofs.Passes.PerceusUniqStep
import LeanNative.Transform.DropToken

/-!
# A waiting cell in the heap (`LeanNative.Proofs.Passes.DropTokenHeap`)

The heap steps of `DropToken`. The optimized heap has blank cells `G` that the reference heap does not have
(`GOk`). `HeapRel` relates the reference heap to `strip G hO`.

* `alloc_blank`, `drop_blank`: a blank cell appears and disappears, and the relation stays.
* `reuse_blank`: the reference allocates at its next address, and the optimized code writes into a cell of `G`.
-/

namespace LeanNative.Proofs.Passes.DropTokenSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.BlankCells

/-- No reference address is mapped into `G`. -/
def Off (ρ : AMap) (G : List Addr) : Prop := ∀ a b, ρ a = some b → b ∉ G

def GOk (n₀ : Nat) (ρ : AMap) (G : List Addr) (h : Heap) : Prop :=
  G.Nodup ∧ Off ρ G ∧ ∀ g ∈ G, n₀ ≤ g ∧ g < h.nextAddr ∧ ∃ o, h.lookup? g = some o ∧ Blank o

theorem gOk_step {n₀ : Nat} {ρ ρ' : AMap} {G : List Addr} {h h' : Heap} (hG : GOk n₀ ρ G h) (hk : Keep G h h')
    (hn : h.nextAddr ≤ h'.nextAddr) (ho : Off ρ' G) : GOk n₀ ρ' G h' :=
  ⟨hG.1, ho, fun g hg => by
    obtain ⟨h1, h2, o, h3, h4⟩ := hG.2.2 g hg
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hn, o, (hk g hg).trans h3, h4⟩⟩

theorem gOk_fresh {n₀ : Nat} {ρ : AMap} {G : List Addr} {h : Heap} (hG : GOk n₀ ρ G h) : h.nextAddr ∉ G :=
  fun hm => Nat.lt_irrefl _ (hG.2.2 _ hm).2.1

theorem strip_congr {G G' : List Addr} (hG : ∀ a, a ∈ G ↔ a ∈ G') (h : Heap) : strip G h = strip G' h := by
  simp only [strip, List.contains_eq_mem, hG]

theorem gOk_perm {n₀ : Nat} {ρ : AMap} {G G' : List Addr} {h : Heap} (hp : G.Perm G') (hG : GOk n₀ ρ G h) :
    GOk n₀ ρ G' h :=
  ⟨hp.nodup_iff.mp hG.1, fun a b hab hm => hG.2.1 a b hab (hp.mem_iff.mpr hm), fun g hg => hG.2.2 g (hp.mem_iff.mpr hg)⟩

theorem strip_cons (g : Addr) (G : List Addr) (h : Heap) : strip (g :: G) h = strip G (h.eraseCell g) := by
  simp only [strip, Heap.eraseCell, List.filter_filter, Heap.mk.injEq, and_true]
  refine List.filter_congr fun c _ => ?_
  by_cases hc : c.1 = g <;> simp [hc]

theorem off_allocMap {ρ : AMap} {G : List Addr} (ho : Off ρ G) (nR : Addr) {nO : Addr} (hn : nO ∉ G) :
    Off (allocMap ρ nR nO) G := by
  intro a b hab
  simp only [allocMap] at hab
  split at hab
  · cases hab; exact hn
  · exact ho a b hab

theorem alloc_next' {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (hA : heapAlloc h tag objs scs = some (v, h')) : h'.nextAddr = h.nextAddr + 1 := by
  obtain ⟨-, -, rfl⟩ := PerceusUniq.heapAlloc_eq hA; rfl

/-- An allocation in the presence of `G`. -/
theorem alloc_step {n₀ : Nat} {ρ : AMap} {G : List Addr} {hR hR' hO : Heap} (H : HeapRel n₀ ρ hR (strip G hO))
    (hG : GOk n₀ ρ G hO) {tag : Nat} {objs objs' : List Val} {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (hobjs : ValsRel ρ objs objs') (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapAlloc hO tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      HeapRel n₀ ρ' hR' (strip G hO') ∧ GOk n₀ ρ' G hO' := by
  obtain ⟨w, hS, e, hext, hv, H'⟩ := heapAlloc_rel H hobjs hA
  obtain ⟨hO', e', rfl, hk⟩ := heapAlloc_strip (gOk_fresh hG) e
  exact ⟨_, w, hO', e', hext, hv, H', gOk_step hG hk (alloc_next' e' ▸ Nat.le_succ _)
    (off_allocMap (nO := hO.nextAddr) hG.2.1 _ (gOk_fresh hG))⟩

/-- The reuse of an old slot in the presence of `G`. -/
theorem reuse_step {n₀ : Nat} {ρ : AMap} {G : List Addr} {hR hR' hO : Heap} (H : HeapRel n₀ ρ hR (strip G hO))
    (hG : GOk n₀ ρ G hO) {sR sO : Val} (hs : ValRel ρ sR sO) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (hobjs : ValsRel ρ objs objs') (hU : heapReuse hR sR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapReuse hO sO tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      HeapRel n₀ ρ' hR' (strip G hO') ∧ GOk n₀ ρ' G hO' := by
  have hs0 := hs
  cases sR with
  | imm k =>
    rw [show sO = .imm k from hs]
    exact alloc_step H hG hobjs hU
  | word _ _ => simp [heapReuse] at hU
  | unit => simp [heapReuse] at hU
  | ptr a =>
    obtain ⟨b, hab, rfl⟩ := hs
    -- the values of `ρ'` are those of `ρ` and possibly the next address
    have key : ∃ ρ' w hS, heapReuse (strip G hO) (.ptr b) tag objs' scs = some (w, hS) ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
        HeapRel n₀ ρ' hR' hS ∧ Off ρ' G ∧ hO.nextAddr ≤ hS.nextAddr := by
      simp only [heapReuse] at hU ⊢
      cases hl : hR.lookup? a with
      | none => simp [hl] at hU
      | some o =>
        obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hl
        simp only [hl, ho', Option.bind_eq_bind, Option.bind_some, hrel.1] at hU ⊢
        by_cases h1 : (o.rc == 1) = true
        · simp only [h1, ↓reduceIte] at hU ⊢
          cases hd : heapRcDecList hR.cells.length (hR.eraseCell a) o.objs with
          | none => simp [hd] at hU
          | some hD =>
            obtain ⟨hD', hd', HD⟩ := heapRcDecList_rel _ (heapRel_erase H hab) hrel.2.2.2 hd
            have hnx : hD'.nextAddr = hO.nextAddr := ((_root_.ThreadRules.dec_next _).2 _ _ _ hd').trans rfl
            rw [← H.length_eq, hd']
            simp only [hd, Option.bind_some] at hU ⊢
            rw [all_wf_rel HD hobjs]
            by_cases hw : objs.all (valWellFormed hD) = true
            · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hU ⊢
              rw [hrel.2.2.1, valsRel_length hrel.2.2.2, valsRel_length hobjs]
              by_cases hc : (o.objs.length == objs.length &&
                  o.scalars.map Prod.fst == scs.map Prod.fst) = true
              · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hU ⊢
                obtain ⟨rfl, rfl⟩ := hU
                exact ⟨ρ, _, _, ⟨rfl, rfl⟩, aext_refl ρ, ⟨b, hab, rfl⟩,
                  heapRel_write HD hab (Nat.le_refl 1) ⟨rfl, rfl, rfl, hobjs⟩, hG.2.1, Nat.le_of_eq hnx.symm⟩
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hU ⊢
                obtain ⟨w, hS, e, hext, hv, H'⟩ := heapAlloc_rel HD hobjs hU
                exact ⟨_, w, hS, e, hext, hv, H', off_allocMap hG.2.1 _ (hnx ▸ gOk_fresh hG),
                  by rw [alloc_next' e, hnx]; exact Nat.le_succ _⟩
            · simp [hw] at hU
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hU ⊢
          cases hd : heapRcDec hR (.ptr a) 1 with
          | none => simp [hd] at hU
          | some hD =>
            obtain ⟨hD', hd', HD⟩ := heapRcDec_rel H (v := .ptr a) (w := .ptr b) ⟨b, hab, rfl⟩ hd
            have hnx : hD'.nextAddr = hO.nextAddr := ((_root_.ThreadRules.dec_next _).1 _ _ _ _ hd').trans rfl
            rw [hd']
            simp only [hd, Option.bind_some] at hU ⊢
            obtain ⟨w, hS, e, hext, hv, H'⟩ := heapAlloc_rel HD hobjs hU
            exact ⟨_, w, hS, e, hext, hv, H', off_allocMap hG.2.1 _ (hnx ▸ gOk_fresh hG),
              by rw [alloc_next' e, hnx]; exact Nat.le_succ _⟩
    obtain ⟨ρ', w, hS, e, hext, hv, H', ho, hn⟩ := key
    obtain ⟨hO', e', rfl, hk⟩ := heapReuse_strip (gOk_fresh hG) e
    exact ⟨ρ', w, hO', e', hext, hv, H', gOk_step hG hk hn ho⟩

/-- More unused addresses on the optimized side. -/
theorem heapRel_next {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {n : Nat} (hn : hO.nextAddr ≤ n) :
    HeapRel n₀ ρ hR { hO with nextAddr := n } :=
  ⟨H.inj, H.fixes, H.n0R, Nat.le_trans H.n0O hn,
    fun a b h => ⟨(H.bound a b h).1, Nat.lt_of_lt_of_le (H.bound a b h).2 hn⟩, H.liveR, H.liveO, H.corr, H.posR, H.posO,
    H.nodupR, H.nodupO⟩

/-- The optimized code makes a blank cell. -/
theorem alloc_blank {n₀ : Nat} {ρ : AMap} {G : List Addr} {hR hO : Heap} (H : HeapRel n₀ ρ hR (strip G hO))
    (hG : GOk n₀ ρ G hO) (tag : Nat) {objs : List Val} (hb : ∀ v ∈ objs, v = .imm 0) :
    ∃ hO', heapAlloc hO tag objs [] = some (.ptr hO.nextAddr, hO') ∧
      HeapRel n₀ ρ hR (strip (hO.nextAddr :: G) hO') ∧ GOk n₀ ρ (hO.nextAddr :: G) hO' := by
  have hw : objs.all (valWellFormed hO) = true := List.all_eq_true.mpr fun v hv => by rw [hb v hv]; rfl
  have hf := gOk_fresh hG
  have hoff : Off ρ [hO.nextAddr] := fun a b hab hm => by
    rw [List.mem_singleton.mp hm] at hab; exact Nat.lt_irrefl _ (H.bound _ _ hab).2
  have hdead : ∀ c ∈ hO.cells, c.1 = hO.nextAddr → c.1 ∈ G := by
    intro c hc e
    by_cases hm : c.1 ∈ G
    · exact hm
    · have hmem : c ∈ (strip G hO).cells := List.mem_filter.mpr ⟨hc, by simp [hm]⟩
      have hk : (strip G hO).isLive c.1 = true := live_of_mem_keys H.posO (List.mem_map_of_mem hmem)
      obtain ⟨a, ha⟩ := H.liveO _ hk
      exact absurd (H.bound _ _ ha).2 (by rw [e]; exact Nat.lt_irrefl _)
  refine ⟨{ hO.writeCell hO.nextAddr { rc := 1, tag := tag, objs := objs, scalars := [] } with nextAddr := hO.nextAddr + 1 },
    by simp only [heapAlloc, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte], ?_, ?_⟩
  · have e : strip (hO.nextAddr :: G) { hO.writeCell hO.nextAddr { rc := 1, tag := tag, objs := objs, scalars := [] } with
        nextAddr := hO.nextAddr + 1 } = { strip G hO with nextAddr := hO.nextAddr + 1 } := by
      simp only [strip, Heap.writeCell, Heap.mk.injEq, and_true]
      rw [List.filter_cons_of_neg (by simp), List.filter_filter]
      refine List.filter_congr fun c hc => ?_
      by_cases h1 : c.1 = hO.nextAddr
      · have := hdead c hc h1; rw [h1] at this; exact absurd this hf
      · simp [h1]
    rw [e]; exact heapRel_next H (Nat.le_succ _)
  · refine ⟨List.nodup_cons.mpr ⟨hf, hG.1⟩, fun a b hab hm => ?_, fun g hg => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hoff a _ hab (List.mem_singleton_self _)
      · exact hG.2.1 a b hab hm
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨H.n0O, Nat.lt_succ_self _, _, lookup_writeCell_self _ _ _ (Nat.le_refl 1), rfl, rfl, hb⟩
      · obtain ⟨h1, h2, o, h3, h4⟩ := hG.2.2 g hg
        exact ⟨h1, Nat.lt_succ_of_lt h2, o, (lookup_writeCell_ne _ _ (Nat.ne_of_gt h2)).trans h3, h4⟩

/-- The optimized code drops a blank cell. -/
theorem drop_blank {n₀ : Nat} {ρ : AMap} {g : Addr} {G : List Addr} {hR hO : Heap}
    (H : HeapRel n₀ ρ hR (strip (g :: G) hO)) (hG : GOk n₀ ρ (g :: G) hO) :
    ∃ hO', heapRcDec hO (.ptr g) 1 = some hO' ∧ HeapRel n₀ ρ hR (strip G hO') ∧ GOk n₀ ρ G hO' := by
  obtain ⟨-, -, o, hl, hb⟩ := hG.2.2 g List.mem_cons_self
  obtain ⟨hg, hn⟩ := List.nodup_cons.mp hG.1
  exact ⟨_, heapRcDec_blank hl hb, strip_cons g G hO ▸ H, hn, fun a b hab hm => hG.2.1 a b hab (List.mem_cons_of_mem _ hm),
    fun c hc => by
      obtain ⟨h1, h2, o, h3, h4⟩ := hG.2.2 c (List.mem_cons_of_mem _ hc)
      exact ⟨h1, h2, o, (lookup_eraseCell_ne _ (fun e => hg (by rw [e]; exact hc))).trans h3, h4⟩⟩

/-- The reference allocates, and the optimized side writes to the unused address `g`. -/
theorem heapRel_place {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {g : Addr} (hg : n₀ ≤ g)
    (hgn : g < hO.nextAddr) (hoff : ∀ a, ρ a ≠ some g) {o o' : HeapObj} (ho : ObjRel ρ o o') (h1 : o.rc = 1) :
    AExt ρ (allocMap ρ hR.nextAddr g) ∧
    HeapRel n₀ (allocMap ρ hR.nextAddr g) { hR.writeCell hR.nextAddr o with nextAddr := hR.nextAddr + 1 }
      (hO.writeCell g o') := by
  have p1 : 1 ≤ o.rc := Nat.le_of_eq h1.symm
  have p2 : 1 ≤ o'.rc := by rw [ho.1]; exact p1
  have hnR : ρ hR.nextAddr = none := by
    cases hc : ρ hR.nextAddr with
    | none => rfl
    | some b => exact absurd (H.bound _ _ hc).1 (Nat.lt_irrefl _)
  have hext : AExt ρ (allocMap ρ hR.nextAddr g) := by
    intro a b hab
    have : a ≠ hR.nextAddr := fun e => by rw [e, hnR] at hab; cases hab
    simp only [allocMap, this, ↓reduceIte]; exact hab
  have hcase : ∀ {a b}, allocMap ρ hR.nextAddr g a = some b →
      (a = hR.nextAddr ∧ b = g) ∨ (a ≠ hR.nextAddr ∧ b ≠ g ∧ ρ a = some b) := by
    intro a b h
    simp only [allocMap] at h
    by_cases e : a = hR.nextAddr
    · simp only [e, ↓reduceIte, Option.some.injEq] at h; exact .inl ⟨e, h.symm⟩
    · simp only [e, ↓reduceIte] at h; exact .inr ⟨e, fun e' => hoff a (e' ▸ h), h⟩
  have lkR : ∀ {a}, a ≠ hR.nextAddr →
      ({ hR.writeCell hR.nextAddr o with nextAddr := hR.nextAddr + 1 } : Heap).lookup? a = hR.lookup? a :=
    fun e => lookup_writeCell_ne hR o (Ne.symm e)
  refine ⟨hext, ?_, ?_, Nat.le_succ_of_le H.n0R, H.n0O, ?_, ?_, ?_, ?_, cellsPos_writeCell H.posR _ p1,
    cellsPos_writeCell H.posO _ p2, keysNodup_writeCell H.nodupR _ _, keysNodup_writeCell H.nodupO _ _⟩
  · intro a1 a2 b e1 e2
    rcases hcase e1 with ⟨x1, y1⟩ | ⟨x1, y1, z1⟩ <;> rcases hcase e2 with ⟨x2, y2⟩ | ⟨x2, y2, z2⟩
    · rw [x1, x2]
    · exact absurd y1 y2
    · exact absurd y2 y1
    · exact H.inj a1 a2 b z1 z2
  · intro a b e hlt
    rcases hcase e with ⟨rfl, rfl⟩ | ⟨-, -, z⟩
    · rcases hlt with h | h
      · exact absurd h (Nat.not_lt.mpr H.n0R)
      · exact absurd h (Nat.not_lt.mpr hg)
    · exact H.fixes a b z hlt
  · intro a b e
    rcases hcase e with ⟨rfl, rfl⟩ | ⟨-, -, z⟩
    · exact ⟨Nat.lt_succ_self _, hgn⟩
    · exact ⟨Nat.lt_succ_of_lt (H.bound a b z).1, (H.bound a b z).2⟩
  · intro a hl
    by_cases e : a = hR.nextAddr
    · exact ⟨g, by simp [allocMap, e]⟩
    · unfold Heap.isLive at hl; rw [lkR e] at hl
      obtain ⟨b, hb⟩ := H.liveR a hl; exact ⟨b, hext a b hb⟩
  · intro b hl
    by_cases e : b = g
    · exact ⟨hR.nextAddr, by simp [allocMap, e]⟩
    · unfold Heap.isLive at hl; rw [lookup_writeCell_ne _ _ (Ne.symm e)] at hl
      obtain ⟨a, ha⟩ := H.liveO b hl; exact ⟨a, hext a b ha⟩
  · intro a b e
    rcases hcase e with ⟨rfl, rfl⟩ | ⟨x, y, z⟩
    · rw [show ({ hR.writeCell hR.nextAddr o with nextAddr := hR.nextAddr + 1 } : Heap).lookup? hR.nextAddr = some o
        from lookup_writeCell_self hR _ _ p1, lookup_writeCell_self _ _ _ p2]
      exact ⟨ho.1, ho.2.1, ho.2.2.1, valsRel_mono hext ho.2.2.2⟩
    · rw [lkR x, lookup_writeCell_ne _ _ (Ne.symm y)]
      exact optObjRel_mono hext (H.corr a b z)

/-- The reference allocates, and the optimized code reuses a blank cell. -/
theorem reuse_blank {n₀ : Nat} {ρ : AMap} {g : Addr} {G : List Addr} {hR hR' hO : Heap}
    (H : HeapRel n₀ ρ hR (strip (g :: G) hO)) (hG : GOk n₀ ρ (g :: G) hO) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} (hobjs : ValsRel ρ objs objs')
    (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapReuse hO (.ptr g) tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      HeapRel n₀ ρ' hR' (strip G hO') ∧ GOk n₀ ρ' G hO' := by
  obtain ⟨hgl, hgn, o, hl, hb⟩ := hG.2.2 g List.mem_cons_self
  obtain ⟨hgG, -⟩ := List.nodup_cons.mp hG.1
  obtain ⟨hO1, e1, H1, G1⟩ := drop_blank H hG
  obtain rfl : hO.eraseCell g = hO1 := Option.some.inj ((heapRcDec_blank hl hb).symm.trans e1)
  obtain ⟨hw, rfl, rfl⟩ := PerceusUniq.heapAlloc_eq hA
  have hwO : objs'.all (valWellFormed (hO.eraseCell g)) = true := all_wf_of_strip ((all_wf_rel H1 hobjs).trans hw)
  simp only [heapReuse, hl, Option.bind_eq_bind, Option.bind_some, hb.1, beq_self_eq_true, ↓reduceIte,
    decList_imm _ _ _ hb.2.2, hwO, Bool.not_true, Bool.false_eq_true]
  split
  · have hoff : ∀ a, ρ a ≠ some g := fun a h => hG.2.1 a g h List.mem_cons_self
    obtain ⟨hext, H'⟩ := heapRel_place H1 hgl hgn hoff
      (o := { rc := 1, tag := tag, objs := objs, scalars := scs })
      (o' := { rc := 1, tag := tag, objs := objs', scalars := scs }) ⟨rfl, rfl, rfl, hobjs⟩ rfl
    refine ⟨_, _, _, rfl, hext, ⟨g, by simp [allocMap], rfl⟩, ?_, ?_⟩
    · rw [strip_writeCell _ _ hgG]; exact H'
    · exact gOk_step G1 (keep_writeCell _ _ hgG) (Nat.le_refl _) (off_allocMap G1.2.1 _ hgG)
  · exact alloc_step H1 G1 hobjs hA

theorem rcInc_step {n₀ : Nat} {ρ : AMap} {G : List Addr} {hR hR' hO : Heap} (H : HeapRel n₀ ρ hR (strip G hO))
    (hG : GOk n₀ ρ G hO) {v w : Val} (hv : ValRel ρ v w) {n : Nat} (hI : heapRcInc hR v n = some hR') :
    ∃ hO', heapRcInc hO w n = some hO' ∧ HeapRel n₀ ρ hR' (strip G hO') ∧ GOk n₀ ρ G hO' := by
  obtain ⟨hS, e, H'⟩ := heapRcInc_rel H hv hI
  obtain ⟨hO', e', rfl, hk⟩ := heapRcInc_strip e
  exact ⟨hO', e', H', gOk_step hG hk (Nat.le_of_eq (_root_.ThreadRules.inc_next e').symm) hG.2.1⟩

theorem rcDec_step {n₀ : Nat} {ρ : AMap} {G : List Addr} {hR hR' hO : Heap} (H : HeapRel n₀ ρ hR (strip G hO))
    (hG : GOk n₀ ρ G hO) {v w : Val} (hv : ValRel ρ v w) {n : Nat} (hD : heapRcDec hR v n = some hR') :
    ∃ hO', heapRcDec hO w n = some hO' ∧ HeapRel n₀ ρ hR' (strip G hO') ∧ GOk n₀ ρ G hO' := by
  obtain ⟨hS, e, H'⟩ := heapRcDec_rel H hv hD
  obtain ⟨hO', e', rfl, hk⟩ := heapRcDec_strip e
  exact ⟨hO', e', H', gOk_step hG hk (Nat.le_of_eq ((_root_.ThreadRules.dec_next _).1 _ _ _ _ e').symm) hG.2.1⟩

end LeanNative.Proofs.Passes.DropTokenSim
