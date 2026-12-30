import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Proofs.Passes.PerceusUniqHeap

/-!
# Heaps related up to dead cells (`LeanNative.Proofs.Passes.DeadRel`)

`HeapRel n₀ ρ` relates the cell at every mapped address, live or dead. A fused `reuse` breaks that:
the reference frees `a` and allocates a new address, the optimized program writes the new cell at
`ρ a`, and any remaining pointer to `a` (another variable, a field of another cell) is dangling in
the reference and live in the optimized run.

`DRel ρ hR hO` asks only for the *live* cells of the reference: they correspond one to one, through
`ρ`, to the live cells of the optimized heap. `ρ` may map several addresses to one, of which at most
one is live. A dangling reference pointer is still related to a definite optimized pointer, so
`ValRel`, `EnvRel` and the join-point relations are the ones of `HeapRename`. This is enough for the
simulation, because the reference is stuck at each use of a dangling pointer that could see the
difference.

* `drel_write`, `drel_erase`, `drel_rcStable`: writes, erasure and reference counting;
* `drel_new`: a new reference cell at any optimized address that is not live;
* `drel_fuse`: `rcDec a 1` and an allocation against `reuse`, with no condition on aliases;
* `LiftD`, `liftD_trans`, `liftD_comp`: postconditions along `DRel`, and their composition.
-/

namespace LeanNative.Proofs.Passes.DeadRel

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

/-- The live cells of `hR` and `hO` correspond one to one through `ρ`. -/
def DRel (ρ : AMap) (hR hO : Heap) : Prop :=
  (∀ a b, ρ a = some b → a < hR.nextAddr ∧ b < hO.nextAddr) ∧
  (∀ a o, hR.lookup? a = some o →
    ∃ b o', ρ a = some b ∧ hO.lookup? b = some o' ∧ ObjRel ρ o o') ∧
  (∀ a1 a2 b, hR.isLive a1 = true → hR.isLive a2 = true → ρ a1 = some b → ρ a2 = some b → a1 = a2) ∧
  (∀ b, hO.isLive b = true → ∃ a, hR.isLive a = true ∧ ρ a = some b) ∧
  CellsPos hR ∧ CellsPos hO ∧ KeysNodup hR ∧ KeysNodup hO

section Proj
variable {ρ : AMap} {hR hO : Heap} (H : DRel ρ hR hO)
include H

theorem DRel.bound : ∀ a b, ρ a = some b → a < hR.nextAddr ∧ b < hO.nextAddr := H.1
theorem DRel.cells : ∀ a o, hR.lookup? a = some o →
    ∃ b o', ρ a = some b ∧ hO.lookup? b = some o' ∧ ObjRel ρ o o' := H.2.1
theorem DRel.inj : ∀ a1 a2 b, hR.isLive a1 = true → hR.isLive a2 = true → ρ a1 = some b →
    ρ a2 = some b → a1 = a2 := H.2.2.1
theorem DRel.liveO : ∀ b, hO.isLive b = true → ∃ a, hR.isLive a = true ∧ ρ a = some b := H.2.2.2.1
theorem DRel.posR : CellsPos hR := H.2.2.2.2.1
theorem DRel.posO : CellsPos hO := H.2.2.2.2.2.1
theorem DRel.nodupR : KeysNodup hR := H.2.2.2.2.2.2.1
theorem DRel.nodupO : KeysNodup hO := H.2.2.2.2.2.2.2

theorem DRel.look : LookRel ρ hR hO := fun a b o hab hl => by
  obtain ⟨b', o', hab', ho', hrel⟩ := H.cells a o hl
  obtain rfl := Option.some.inj (hab.symm.trans hab')
  exact ⟨o', ho', hrel⟩

theorem DRel.live {a b : Addr} (hab : ρ a = some b) (hl : hR.isLive a = true) :
    hO.isLive b = true := wf_look H.look (v := .ptr a) ⟨b, hab, rfl⟩ hl

/-- Both heaps have the same number of cells, so `heapRcDec` has the same fuel. -/
theorem DRel.length_eq : hR.cells.length = hO.cells.length := by
  have key : ∀ h : Heap, h.cells.length = (h.cells.map Prod.fst).length := by simp
  rw [key hR, key hO]
  apply Nat.le_antisymm
  · refine length_le_of_inj (fun a b => hR.isLive a = true ∧ ρ a = some b)
      (fun a a' b h1 h2 => H.inj a a' b h1.1 h2.1 h1.2 h2.2) _ _ H.nodupR (fun a ha => ?_)
    have hlive := live_of_mem_keys H.posR ha
    obtain ⟨o, hl⟩ := Option.isSome_iff_exists.mp hlive
    obtain ⟨b, -, hb, -⟩ := H.cells a o hl
    exact ⟨b, mem_keys_of_live (H.live hb hlive), hlive, hb⟩
  · refine length_le_of_inj (fun b a => ρ a = some b)
      (fun b b' a h1 h2 => Option.some.inj (h1.symm.trans h2)) _ _ H.nodupO (fun b hb => ?_)
    obtain ⟨a, hlive, ha⟩ := H.liveO b (live_of_mem_keys H.posO hb)
    exact ⟨a, mem_keys_of_live hlive, ha⟩

end Proj

theorem drel_of_heapRel {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) :
    DRel ρ hR hO := by
  refine ⟨H.bound, fun a o hl => ?_, fun a1 a2 b _ _ => H.inj a1 a2 b, fun b hb => ?_, H.posR, H.posO,
    H.nodupR, H.nodupO⟩
  · obtain ⟨b, hb⟩ := H.liveR a (by simp [Heap.isLive, hl])
    obtain ⟨o', ho', hrel⟩ := lookup_rel H hb hl
    exact ⟨b, o', hb, ho', hrel⟩
  · obtain ⟨a, ha⟩ := H.liveO b hb
    exact ⟨a, (H.isLive_eq ha).symm.trans hb, ha⟩

section Ops
variable {ρ : AMap} {hR hO : Heap}

/-- Only the address `a` may be live at `b`. -/
def Owns (ρ : AMap) (hR : Heap) (a b : Addr) : Prop :=
  ∀ a', hR.isLive a' = true → ρ a' = some b → a' = a

theorem DRel.owns (H : DRel ρ hR hO) {a b : Addr} (hab : ρ a = some b) (hl : hR.isLive a = true) :
    Owns ρ hR a b := fun a' hl' hab' => H.inj a' a b hl' hl hab' hab

theorem DRel.owns_dead (H : DRel ρ hR hO) {a b : Addr} (hd : hO.isLive b = false) : Owns ρ hR a b :=
  fun a' hl' hab' => by rw [H.live hab' hl'] at hd; cases hd

theorem isLive_writeCell_ne (h : Heap) {a a' : Addr} (o : HeapObj) (ha : a ≠ a') :
    (h.writeCell a o).isLive a' = h.isLive a' := by
  unfold Heap.isLive; rw [lookup_writeCell_ne _ _ ha]

theorem isLive_eraseCell_ne (h : Heap) {a a' : Addr} (ha : a ≠ a') :
    (h.eraseCell a).isLive a' = h.isLive a' := by
  unfold Heap.isLive; rw [lookup_eraseCell_ne _ ha]

theorem drel_write (H : DRel ρ hR hO) {a b : Addr} (hab : ρ a = some b) (hown : Owns ρ hR a b)
    {o o' : HeapObj} (ho : o.minRc ≤ o.rc) (hrel : ObjRel ρ o o') :
    DRel ρ (hR.writeCell a o) (hO.writeCell b o') := by
  have ho' : o'.minRc ≤ o'.rc := by rw [hrel.minRc_eq, hrel.1]; exact ho
  have hne : ∀ a', a ≠ a' → hR.isLive a' = true → ρ a' ≠ some b :=
    fun a' h1 hl h2 => h1 (hown a' hl h2).symm
  have live' : ∀ a', a ≠ a' → (hR.writeCell a o).isLive a' = true → hR.isLive a' = true :=
    fun a' h1 h2 => by rwa [isLive_writeCell_ne _ _ h1] at h2
  refine ⟨H.bound, fun a' c hl => ?_, fun a1 a2 b' h1 h2 e1 e2 => ?_, fun b' hl => ?_,
    cellsPos_writeCell H.posR a ho, cellsPos_writeCell H.posO b ho', keysNodup_writeCell H.nodupR a o,
    keysNodup_writeCell H.nodupO b o'⟩
  · by_cases h1 : a = a'
    · subst h1
      rw [lookup_writeCell_self _ _ _ ho] at hl
      cases hl
      exact ⟨b, o', hab, lookup_writeCell_self _ _ _ ho', hrel⟩
    · rw [lookup_writeCell_ne _ _ h1] at hl
      obtain ⟨b', c', hb', hc', hr⟩ := H.cells a' c hl
      have h2 : b ≠ b' := fun e => hne a' h1 (by simp [Heap.isLive, hl]) (e ▸ hb')
      exact ⟨b', c', hb', by rw [lookup_writeCell_ne _ _ h2]; exact hc', hr⟩
  · by_cases g1 : a = a1
    · by_cases g2 : a = a2
      · exact g1.symm.trans g2
      · subst g1
        obtain rfl := Option.some.inj (hab.symm.trans e1)
        exact absurd e2 (hne a2 g2 (live' a2 g2 h2))
    · by_cases g2 : a = a2
      · subst g2
        obtain rfl := Option.some.inj (hab.symm.trans e2)
        exact absurd e1 (hne a1 g1 (live' a1 g1 h1))
      · exact H.inj a1 a2 b' (live' a1 g1 h1) (live' a2 g2 h2) e1 e2
  · by_cases h1 : b = b'
    · subst h1
      exact ⟨a, by simp [Heap.isLive, lookup_writeCell_self _ _ _ ho], hab⟩
    · rw [isLive_writeCell_ne _ _ h1] at hl
      obtain ⟨a', hl', ha'⟩ := H.liveO b' hl
      have h2 : a ≠ a' := fun e => h1 (Option.some.inj (hab.symm.trans (e ▸ ha')))
      exact ⟨a', by rw [isLive_writeCell_ne _ _ h2]; exact hl', ha'⟩

theorem drel_erase (H : DRel ρ hR hO) {a b : Addr} (hab : ρ a = some b) (hla : hR.isLive a = true) :
    DRel ρ (hR.eraseCell a) (hO.eraseCell b) := by
  have dead : ∀ a', (hR.eraseCell a).isLive a' = true → a ≠ a' := fun a' h e => by
    subst e; simp [Heap.isLive, lookup_eraseCell_self] at h
  have live' : ∀ a', (hR.eraseCell a).isLive a' = true → hR.isLive a' = true :=
    fun a' h => by rwa [isLive_eraseCell_ne _ (dead a' h)] at h
  refine ⟨H.bound, fun a' c hl => ?_, fun a1 a2 b' h1 h2 => H.inj a1 a2 b' (live' a1 h1) (live' a2 h2),
    fun b' hl => ?_, cellsPos_eraseCell H.posR a, cellsPos_eraseCell H.posO b,
    keysNodup_eraseCell H.nodupR a, keysNodup_eraseCell H.nodupO b⟩
  · have hlv : (hR.eraseCell a).isLive a' = true := by simp [Heap.isLive, hl]
    rw [lookup_eraseCell_ne _ (dead a' hlv)] at hl
    obtain ⟨b', c', hb', hc', hr⟩ := H.cells a' c hl
    have h2 : b ≠ b' := fun e => dead a' hlv (H.inj a a' b hla (live' a' hlv) hab (e ▸ hb'))
    exact ⟨b', c', hb', by rw [lookup_eraseCell_ne _ h2]; exact hc', hr⟩
  · have h1 : b ≠ b' := fun e => by subst e; simp [Heap.isLive, lookup_eraseCell_self] at hl
    rw [isLive_eraseCell_ne _ h1] at hl
    obtain ⟨a', hl', ha'⟩ := H.liveO b' hl
    have h2 : a ≠ a' := fun e => h1 (Option.some.inj (hab.symm.trans (e ▸ ha')))
    exact ⟨a', by rw [isLive_eraseCell_ne _ h2]; exact hl', ha'⟩

/-- `DRel` is preserved by reference counting. -/
theorem drel_rcStable : RcStable ρ (DRel ρ) := fun hR _ H =>
  ⟨H.look, fun a _ o hab hl => by
    have hlv : hR.isLive a = true := by simp [Heap.isLive, hl]
    exact ⟨fun _ _ hc hrel => drel_write H hab (H.owns hab hlv) hc hrel, drel_erase H hab hlv⟩⟩

theorem heapRcDec_drel (H : DRel ρ hR hO) {v w : Val} (hv : ValRel ρ v w) {n : Nat} {hR' : Heap}
    (hD : heapRcDec hR v n = some hR') :
    ∃ hO', heapRcDec hO w n = some hO' ∧ DRel ρ hR' hO' := by
  unfold heapRcDec at hD ⊢
  rw [← H.length_eq]
  exact heapRcDecAux_of drel_rcStable _ H hv hD

/-! ## Allocation and reuse -/

theorem drel_ext (H : DRel ρ hR hO) {ρ' : AMap} (hext : AExt ρ ρ') {nR nO : Nat}
    (hb : ∀ a b, ρ' a = some b → a < nR ∧ b < nO) :
    DRel ρ' { hR with nextAddr := nR } { hO with nextAddr := nO } := by
  have cells : ∀ a, hR.isLive a = true → ∃ b, ρ a = some b := fun a hl => by
    obtain ⟨o, hl⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨b, -, hb, -⟩ := H.cells a o hl
    exact ⟨b, hb⟩
  refine ⟨hb, fun a o hl => ?_, fun a1 a2 b h1 h2 e1 e2 => ?_, fun b hl => ?_, H.posR, H.posO, H.nodupR,
    H.nodupO⟩
  · obtain ⟨b, o', h1, h2, h3⟩ := H.cells a o hl
    exact ⟨b, o', hext _ _ h1, h2, objRel_mono hext h3⟩
  · obtain ⟨b1, g1⟩ := cells a1 h1
    obtain ⟨b2, g2⟩ := cells a2 h2
    obtain rfl := Option.some.inj (e1.symm.trans (hext _ _ g1))
    obtain rfl := Option.some.inj (e2.symm.trans (hext _ _ g2))
    exact H.inj a1 a2 _ h1 h2 g1 g2
  · obtain ⟨a, h1, h2⟩ := H.liveO b hl
    exact ⟨a, h1, hext _ _ h2⟩

theorem DRel.next_none (H : DRel ρ hR hO) : ρ hR.nextAddr = none := by
  cases hc : ρ hR.nextAddr with
  | none => rfl
  | some b' => exact absurd (H.bound _ _ hc).1 (Nat.lt_irrefl _)

theorem aext_allocMap {N b : Addr} (hN : ρ N = none) : AExt ρ (allocMap ρ N b) := fun c d hc => by
  have : c ≠ N := fun e => by rw [e, hN] at hc; cases hc
  simpa [allocMap, this] using hc

/-- A new reference cell against a write at any optimized address `b` that is not live. -/
theorem drel_new (H : DRel ρ hR hO) {b : Addr} {nO : Nat} (hd : hO.isLive b = false) (hbn : b < nO)
    (hle : hO.nextAddr ≤ nO) {o o' : HeapObj} (ho : o.minRc ≤ o.rc) (hrel : ObjRel ρ o o') :
    DRel (allocMap ρ hR.nextAddr b)
      { hR.writeCell hR.nextAddr o with nextAddr := hR.nextAddr + 1 }
      { hO.writeCell b o' with nextAddr := nO } := by
  have hext := aext_allocMap (b := b) H.next_none
  have H' : DRel (allocMap ρ hR.nextAddr b) { hR with nextAddr := hR.nextAddr + 1 }
      { hO with nextAddr := nO } := drel_ext H hext fun a c hc => by
    simp only [allocMap] at hc
    split at hc
    · rename_i e; cases hc; subst e; exact ⟨Nat.lt_succ_self _, hbn⟩
    · exact ⟨Nat.lt_succ_of_lt (H.bound a c hc).1, Nat.lt_of_lt_of_le (H.bound a c hc).2 hle⟩
  exact drel_write H' (by simp [allocMap]) (H'.owns_dead hd) ho (objRel_mono hext hrel)

theorem heapAlloc_drel (H : DRel ρ hR hO) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} {hR' : Heap} (hobjs : ValsRel ρ objs objs')
    (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapAlloc hO tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      DRel ρ' hR' hO' := by
  unfold heapAlloc at hA ⊢
  by_cases hw : objs.all (valWellFormed hR) = true
  · simp only [hw, all_wf_look H.look hobjs hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at hA ⊢
    obtain ⟨rfl, rfl⟩ := hA
    have hd : hO.isLive hO.nextAddr = false := Bool.eq_false_iff.mpr fun hl => by
      obtain ⟨a, -, ha⟩ := H.liveO _ hl
      exact absurd (H.bound _ _ ha).2 (Nat.lt_irrefl _)
    exact ⟨allocMap ρ hR.nextAddr hO.nextAddr, _, _, ⟨rfl, rfl⟩, aext_allocMap H.next_none,
      ⟨hO.nextAddr, by simp [allocMap], rfl⟩,
      drel_new H hd (Nat.lt_succ_self _) (Nat.le_succ _) (HeapObj.minRc_new) ⟨rfl, rfl, rfl, hobjs, rfl⟩⟩
  · simp [hw] at hA

/-- **The fused step.** The reference drops one count of `a` and allocates; the optimized program
    runs `reuse` at `ρ a`. Nothing is asked about other pointers to `a`. -/
theorem drel_fuse {hR0 : Heap} (H : DRel ρ hR0 hO) {a b : Addr} (hab : ρ a = some b)
    (hD : heapRcDec hR0 (.ptr a) 1 = some hR) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} (hobjs : ValsRel ρ objs objs') {v : Val} {hR' : Heap}
    (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapReuse hO (.ptr b) tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      DRel ρ' hR' hO' := by
  obtain ⟨hO1, hd', HD⟩ := heapRcDec_drel H (v := .ptr a) (w := .ptr b) ⟨b, hab, rfl⟩ hD
  have halloc := heapAlloc_drel HD hobjs hA
  have hw' : objs.all (valWellFormed hR) = true := by
    by_cases hw : objs.all (valWellFormed hR) = true
    · exact hw
    · simp [heapAlloc, hw] at hA
  have hl : ∃ o, hR0.lookup? a = some o := by
    cases hl : hR0.lookup? a with
    | none => simp [heapRcDec, heapRcDecAux, hl] at hD
    | some o => exact ⟨o, rfl⟩
  obtain ⟨o, hl⟩ := hl
  obtain ⟨o', ho', hrel⟩ := H.look a b o hab hl
  simp only [heapReuse, ho', Option.bind_eq_bind, Option.bind_some]
  by_cases h1 : o'.rc = 1
  · rw [PerceusUniq.heapRcDec_unique_drop ho' h1 hd']
    simp only [h1, beq_self_eq_true, ↓reduceIte, Option.bind_some, all_wf_look HD.look hobjs hw',
      Bool.not_true, Bool.false_eq_true]
    split
    · have hdead : hO1.isLive b = false := by
        unfold heapRcDec at hd'
        obtain ⟨f, hf⟩ : ∃ f, hO.cells.length = f + 1 :=
          ⟨hO.cells.length - 1, by have := eraseCell_length_lt ho'; omega⟩
        rw [hf] at hd'
        simp only [heapRcDecAux, ho', Option.bind_eq_bind, Option.bind_some, h1,
          Heap.lookup?_one ho' h1, Bool.false_eq_true, Nat.lt_irrefl, ↓reduceIte] at hd'
        simp [Heap.isLive, PerceusUniq.dead_of_objsSub (PerceusUniq.heapRcDecList_objsSub_of f
          (PerceusUniq.heapRcDecAux_objsSub f) hd') (lookup_eraseCell_self hO b)]
      simp only [heapAlloc, hw', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hA
      obtain ⟨rfl, rfl⟩ := hA
      exact ⟨allocMap ρ hR.nextAddr b, _, _, rfl, aext_allocMap HD.next_none,
        ⟨b, by simp [allocMap], rfl⟩, drel_new (nO := hO1.nextAddr) HD hdead (HD.bound a b hab).2
          (Nat.le_refl _) (HeapObj.minRc_new) ⟨rfl, rfl, rfl, hobjs, rfl⟩⟩
    · exact halloc
  · have h1' : (o'.rc == 1) = false := by simpa using h1
    simp only [h1', Bool.false_eq_true, ↓reduceIte, hd', Option.bind_some]
    exact halloc

/-- A `reuse` of the source program, on both sides. -/
theorem heapReuse_drel (H : DRel ρ hR hO) {sR sO : Val} (hs : ValRel ρ sR sO) {tag : Nat}
    {objs objs' : List Val} {scs : List (ScalarTy × BitVec 64)} {v : Val} {hR' : Heap}
    (hobjs : ValsRel ρ objs objs') (hU : heapReuse hR sR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapReuse hO sO tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      DRel ρ' hR' hO' := by
  cases sR with
  | imm k =>
    rw [show sO = .imm k from hs]
    exact heapAlloc_drel H hobjs hU
  | word _ _ => simp [heapReuse] at hU
  | unit => simp [heapReuse] at hU
  | ptr a =>
    obtain ⟨b, hab, rfl⟩ := hs
    simp only [heapReuse] at hU ⊢
    cases hl : hR.lookup? a with
    | none => simp [hl] at hU
    | some o =>
      obtain ⟨o', ho', hrel⟩ := H.look a b o hab hl
      have hlv : hR.isLive a = true := by simp [Heap.isLive, hl]
      simp only [hl, ho', Option.bind_eq_bind, Option.bind_some, hrel.1] at hU ⊢
      by_cases h1 : (o.rc == 1) = true
      · simp only [h1, ↓reduceIte] at hU ⊢
        cases hd : heapRcDecList hR.cells.length (hR.eraseCell a) o.objs with
        | none => simp [hd] at hU
        | some hD =>
          obtain ⟨hD', hd', HD⟩ := heapRcDecList_rel_of _ (heapRcDecAux_of drel_rcStable _)
            (drel_erase H hab hlv) hrel.2.2.2.1 hd
          rw [← H.length_eq, hd']
          simp only [hd, Option.bind_some] at hU ⊢
          by_cases hw : objs.all (valWellFormed hD) = true
          · simp only [hw, all_wf_look HD.look hobjs hw, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte] at hU ⊢
            rw [hrel.2.2.1, valsRel_length hrel.2.2.2.1, valsRel_length hobjs]
            by_cases hc : (o.objs.length == objs.length &&
                (layoutScalars o.scalars).map Prod.fst == (layoutScalars scs).map Prod.fst) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hU ⊢
              obtain ⟨rfl, rfl⟩ := hU
              have hdead : hD'.isLive b = false := by
                simp [Heap.isLive, PerceusUniq.dead_of_objsSub (PerceusUniq.heapRcDecList_objsSub_of _
                  (PerceusUniq.heapRcDecAux_objsSub _) hd') (lookup_eraseCell_self hO b)]
              exact ⟨ρ, _, _, ⟨rfl, rfl⟩, aext_refl ρ, ⟨b, hab, rfl⟩,
                drel_write HD hab (HD.owns_dead hdead) (HeapObj.minRc_new) ⟨rfl, rfl, rfl, hobjs, rfl⟩⟩
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hU ⊢
              exact heapAlloc_drel HD hobjs hU
          · simp [hw] at hU
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hU ⊢
        cases hd : heapRcDec hR (.ptr a) 1 with
        | none => simp [hd] at hU
        | some hD =>
          obtain ⟨hD', hd', HD⟩ := heapRcDec_drel H (v := .ptr a) (w := .ptr b) ⟨b, hab, rfl⟩ hd
          rw [hd']
          simp only [hd, Option.bind_some] at hU ⊢
          exact heapAlloc_drel HD hobjs hU

end Ops

/-! ## Postconditions -/

/-- `Q` transported along an extension of `ρ`, up to dead cells. -/
def LiftD (ρ : AMap) (Q : Val → Heap → Prop) : Val → Heap → Prop :=
  fun w hO => ∃ ρ', AExt ρ ρ' ∧ ∃ v hR, Q v hR ∧ ValRel ρ' v w ∧ DRel ρ' hR hO

theorem liftD_mono {ρ ρ' : AMap} {Q : Val → Heap → Prop} (he : AExt ρ ρ') {w : Val} {hO : Heap}
    (hL : LiftD ρ' Q w hO) : LiftD ρ Q w hO := by
  obtain ⟨ρ'', he', hrest⟩ := hL
  exact ⟨ρ'', aext_trans he he', hrest⟩

theorem drel_trans {σ ρ : AMap} {h1 h2 h3 : Heap} (H1 : DRel ρ h1 h2) (H2 : DRel σ h2 h3) :
    DRel (amapComp σ ρ) h1 h3 := by
  have live : ∀ {a b}, h1.isLive a = true → ρ a = some b → h2.isLive b = true :=
    fun hl hb => H1.live hb hl
  refine ⟨fun a c e => ?_, fun a o hl => ?_, fun a1 a2 c l1 l2 e1 e2 => ?_, fun c hl => ?_, H1.posR,
    H2.posO, H1.nodupR, H2.nodupO⟩
  · obtain ⟨b, hb, hc⟩ := amapComp_some e
    exact ⟨(H1.bound a b hb).1, (H2.bound b c hc).2⟩
  · obtain ⟨b, o', hb, ho', r1⟩ := H1.cells a o hl
    obtain ⟨c, o'', hc, ho'', r2⟩ := H2.cells b o' ho'
    exact ⟨c, o'', amapComp_of hb hc, ho'', r2.1.trans r1.1, r2.2.1.trans r1.2.1,
      r2.2.2.1.trans r1.2.2.1, valsRel_comp r1.2.2.2.1 r2.2.2.2.1, r2.2.2.2.2.trans r1.2.2.2.2⟩
  · obtain ⟨b1, hb1, hc1⟩ := amapComp_some e1
    obtain ⟨b2, hb2, hc2⟩ := amapComp_some e2
    obtain rfl := H2.inj b1 b2 c (live l1 hb1) (live l2 hb2) hc1 hc2
    exact H1.inj a1 a2 b1 l1 l2 hb1 hb2
  · obtain ⟨b, hb, hc⟩ := H2.liveO c hl
    obtain ⟨a, ha, hab⟩ := H1.liveO b hb
    exact ⟨a, ha, amapComp_of hab hc⟩

theorem liftD_trans {N : Nat} {ρ : AMap} {Q : Val → Heap → Prop} (hb : ∀ a b, ρ a = some b → b < N)
    {w : Val} {h : Heap} (hL : LiftD (idBelow N) (LiftD ρ Q) w h) : LiftD ρ Q w h := by
  obtain ⟨σ', hσ, v', h', ⟨ρ', hρ, v, h0, hq, hv, H1⟩, hv', H2⟩ := hL
  exact ⟨amapComp σ' ρ', fun a b hab => amapComp_of (hρ a b hab) (hσ b b (idBelow_of_lt (hb a b hab))),
    v, h0, hq, valRel_comp hv hv', drel_trans H1 H2⟩

/-- A full renaming after a relation up to dead cells. -/
theorem liftD_comp {n₀ N : Nat} {ρ : AMap} {Q : Val → Heap → Prop} (hb : ∀ a b, ρ a = some b → b < N)
    {w : Val} {h : Heap} (hL : Lift n₀ (idBelow N) (LiftD ρ Q) w h) : LiftD ρ Q w h := by
  obtain ⟨σ', hσ, v', h', hq, hv', H2⟩ := hL
  exact liftD_trans hb ⟨σ', hσ, v', h', hq, hv', drel_of_heapRel H2⟩

/-- `ρ` is the identity below `n₀`: it moves none of the objects that exist before the run starts. -/
def Keeps (n₀ : Nat) (ρ : AMap) : Prop := ∀ a, a < n₀ → ρ a = some a

theorem keeps_zero (ρ : AMap) : Keeps 0 ρ := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Keeps.mono {n₀ : Nat} {ρ ρ' : AMap} (hK : Keeps n₀ ρ) (he : AExt ρ ρ') : Keeps n₀ ρ' :=
  fun a h => he a a (hK a h)

theorem Keeps.anti {n₀ n₁ : Nat} {ρ : AMap} (hK : Keeps n₁ ρ) (h : n₀ ≤ n₁) : Keeps n₀ ρ :=
  fun a ha => hK a (Nat.lt_of_lt_of_le ha h)

theorem keeps_idBelow {n₀ N : Nat} (h : n₀ ≤ N) : Keeps n₀ (idBelow N) :=
  fun _ ha => idBelow_of_lt (Nat.lt_of_lt_of_le ha h)

/-- Kept addresses are allocated in the optimized heap too. -/
theorem Keeps.le_next {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (hK : Keeps n₀ ρ) (H : DRel ρ hR hO) :
    n₀ ≤ hO.nextAddr :=
  Nat.le_of_not_lt fun h => absurd (H.bound _ _ (hK _ h)).2 (Nat.lt_irrefl _)

/-- The optimized heap is related to itself by the identity, which fixes every address below `n₀`. -/
theorem drel_selfFrom {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : DRel ρ hR hO)
    (hn : n₀ ≤ hO.nextAddr) : HeapRel n₀ (idBelow hO.nextAddr) hO hO := by
  have hb : ∀ a b, ρ a = some b → b < hO.nextAddr := fun a b h => (H.bound a b h).2
  have hlive : ∀ b, hO.isLive b = true → b < hO.nextAddr := fun b hl => by
    obtain ⟨a, -, ha⟩ := H.liveO b hl; exact hb a b ha
  refine ⟨fun a1 a2 b h1 h2 => (idBelow_some h1).1.symm.trans (idBelow_some h2).1,
    fun a b h _ => (idBelow_some h).1.symm, hn, hn, fun a b h => ?_,
    fun a hl => ⟨a, idBelow_of_lt (hlive a hl)⟩, fun b hl => ⟨b, idBelow_of_lt (hlive b hl)⟩,
    fun a b h => ?_, H.posO, H.posO, H.nodupO, H.nodupO⟩
  · obtain ⟨rfl, ha⟩ := idBelow_some h; exact ⟨ha, ha⟩
  · rw [(idBelow_some h).1]
    cases hl : hO.lookup? a with
    | none => trivial
    | some o' =>
      obtain ⟨a0, hl0, ha0⟩ := H.liveO a (by simp [Heap.isLive, hl])
      obtain ⟨o, hl0⟩ := Option.isSome_iff_exists.mp hl0
      obtain ⟨o'', ho'', hrel⟩ := H.look a0 a o ha0 hl0
      obtain rfl := Option.some.inj (hl.symm.trans ho'')
      exact ⟨rfl, rfl, rfl, valsRel_self hb hrel.2.2.2.1, rfl⟩

theorem drel_self {ρ : AMap} {hR hO : Heap} (H : DRel ρ hR hO) :
    HeapRel 0 (idBelow hO.nextAddr) hO hO := drel_selfFrom H (Nat.zero_le _)

/-! ## Guards -/

theorem lookup_map_look {ρ : AMap} {hR hO : Heap} (H : LookRel ρ hR hO) {a b : Addr}
    (hab : ρ a = some b) {β : Type} (f : HeapObj → β) (hf : ∀ o o', ObjRel ρ o o' → f o' = f o) {r : β}
    (hr : (hR.lookup? a).map f = some r) : (hO.lookup? b).map f = some r := by
  obtain ⟨o, hl, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨o', ho', hrel⟩ := H a b o hab hl
  rw [ho']; exact congrArg some (hf o o' hrel)

/-- A guard that the reference can evaluate has the same value in the optimized run. -/
theorem evalGuard_drel {ρ : AMap} {hR hO : Heap} (H : DRel ρ hR hO) {envR envO : VarEnv}
    (hE : EnvRel ρ [] envR envO) :
    ∀ (g : GuardCond) {r : Bool}, evalGuard g envR hR = some r → evalGuard g envO hO = some r
  | .constBool _, _, h => h
  | .varTrue v, _, h => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, hr⟩ := envRel_lookup hE List.not_mem_nil hx
    refine ⟨y, hy, ?_⟩
    rcases valRel_cases hr with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩
    · cases h
    · exact h
  | .nonZero _ v, _, h => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, hr⟩ := envRel_lookup hE List.not_mem_nil hx
    refine ⟨y, hy, ?_⟩
    rcases valRel_cases hr with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩
    · cases h
    · exact h
  | .hasTag v tag, _, h => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, hr⟩ := envRel_lookup hE List.not_mem_nil hx
    refine ⟨y, hy, ?_⟩
    rcases valRel_cases hr with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, hn⟩
    · exact lookup_map_look H.look hab (·.tag == tag) (fun o o' h => by simp [h.2.1]) h
    · cases y <;> first | exact h | exact absurd rfl (hn _)
  | .isUniqueObj v, _, h => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, hr⟩ := envRel_lookup hE List.not_mem_nil hx
    refine ⟨y, hy, ?_⟩
    rcases valRel_cases hr with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, hn⟩
    · exact lookup_map_look H.look hab (·.rc == 1) (fun o o' h => by simp [h.1]) h
    · cases y <;> first | exact h | exact absurd rfl (hn _)
  | .wordEq _ a b, _, h => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, x2, hx2, h⟩ := h
    obtain ⟨y, hy, hr⟩ := envRel_lookup hE List.not_mem_nil hx
    obtain ⟨y2, hy2, hr2⟩ := envRel_lookup hE List.not_mem_nil hx2
    refine ⟨y, hy, y2, hy2, ?_⟩
    rcases valRel_cases hr with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩
    · cases h
    rcases valRel_cases hr2 with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩
    · cases y <;> cases h
    · exact h
  | .wordUlt _ a b, _, h => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, x2, hx2, h⟩ := h
    obtain ⟨y, hy, hr⟩ := envRel_lookup hE List.not_mem_nil hx
    obtain ⟨y2, hy2, hr2⟩ := envRel_lookup hE List.not_mem_nil hx2
    refine ⟨y, hy, y2, hy2, ?_⟩
    rcases valRel_cases hr with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩
    · cases h
    rcases valRel_cases hr2 with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩
    · cases y <;> cases h
    · exact h
  | .ptrDisjoint a b, r, h => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, x2, hx2, h⟩ := h
    obtain ⟨y, hy, hr⟩ := envRel_lookup hE List.not_mem_nil hx
    obtain ⟨y2, hy2, hr2⟩ := envRel_lookup hE List.not_mem_nil hx2
    refine ⟨y, hy, y2, hy2, ?_⟩
    cases x with
    | ptr p =>
      cases x2 with
      | ptr q =>
        obtain ⟨p', hp, rfl⟩ := hr
        obtain ⟨q', hq, rfl⟩ := hr2
        simp only at h ⊢
        by_cases hl : (hR.isLive p && hR.isLive q) = true
        · simp only [hl, ↓reduceIte, Option.some.injEq] at h
          simp only [Bool.and_eq_true] at hl
          simp only [H.live hp hl.1, H.live hq hl.2, Bool.and_self, ↓reduceIte, Option.some.injEq, ← h]
          by_cases e : p = q
          · subst e; rw [hp] at hq; cases hq; simp
          · have e' : p' ≠ q' := fun e' => e (H.inj p q p' hl.1 hl.2 hp (e' ▸ hq))
            simp [bne, beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr e']
        · simp [hl] at h
      | word _ _ => cases h
      | imm _ => cases h
      | unit => cases h
    | word _ _ => cases h
    | imm _ => cases h
    | unit => cases h
  | .conj g1 g2, _, h => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b1, h1, b2, h2, h⟩ := h
    exact ⟨b1, evalGuard_drel H hE g1 h1, b2, evalGuard_drel H hE g2 h2, h⟩

end LeanNative.Proofs.Passes.DeadRel
