import LeanNative.Proofs.Passes.HeapRename
import LeanNative.Semantics.LCNFEval
import LeanNative.Semantics.OmniEval

/-!
# Heap properties that every operation keeps (`LeanNative.Proofs.Persistent.Invariant`)

`OpClosed I`: the property `I` of heaps survives each write of the two semantics. There are four: replace a live cell
that is not marked by another one that is not marked, erase such a cell, fill an address without a live cell, and
allocate. No operation writes or erases a marked cell, and none sets a mark; the lemmas `*.keeps` prove that by going
through all operations. So a property has to be checked for these four writes only, and `OmniEval.keeps` and
`LCNFEval.keeps` carry it through a run, if the declared functions keep it.
-/

namespace LeanNative.Proofs.Persistent

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Passes.HeapRename

/-- `I` survives the writes of `inc` and `dec`. -/
structure RcClosed (I : Heap → Prop) : Prop where
  write : ∀ {h a o c}, I h → h.lookup? a = some o → o.pers = false → c.pers = false → I (h.writeCell a c)
  erase : ∀ {h a o}, I h → h.lookup? a = some o → o.pers = false → I (h.eraseCell a)

/-- `I` survives every write of the semantics. -/
structure OpClosed (I : Heap → Prop) : Prop extends RcClosed I where
  fill : ∀ {h a c}, I h → h.lookup? a = none → c.pers = false → I (h.writeCell a c)
  alloc : ∀ {h c}, I h → c.pers = false → I { h.writeCell h.nextAddr c with nextAddr := h.nextAddr + 1 }

theorem RcClosed.and {I J : Heap → Prop} (hI : RcClosed I) (hJ : RcClosed J) : RcClosed fun h => I h ∧ J h where
  write H a b c := ⟨hI.write H.1 a b c, hJ.write H.2 a b c⟩
  erase H a b := ⟨hI.erase H.1 a b, hJ.erase H.2 a b⟩

theorem OpClosed.and {I J : Heap → Prop} (hI : OpClosed I) (hJ : OpClosed J) : OpClosed fun h => I h ∧ J h where
  toRcClosed := hI.toRcClosed.and hJ.toRcClosed
  fill H a b := ⟨hI.fill H.1 a b, hJ.fill H.2 a b⟩
  alloc H a := ⟨hI.alloc H.1 a, hJ.alloc H.2 a⟩

/-! ## The operations -/

section
variable {I : Heap → Prop}

theorem rcInc_keeps (hI : RcClosed I) {h h' : Heap} {v : Val} {n : Nat} (H : I h) (e : heapRcInc h v n = some h') : I h' := by
  unfold heapRcInc at e
  split at e
  · split at e <;> cases e; exact H
  · split at e
    · cases e; exact H
    · cases e; exact H
    · cases e; exact H
    · split at e
      · cases e
      · rename_i o ho
        split at e <;> cases e
        · exact H
        · rename_i hp; exact hI.write H ho (by simpa using hp) (by simpa using hp)

theorem rcDecs_keep (hI : RcClosed I) : ∀ fuel : Nat,
    (∀ (h : Heap) v n h', I h → heapRcDecAux fuel h v n = some h' → I h') ∧
    (∀ (vs : List Val) (h h' : Heap), I h → heapRcDecList fuel h vs = some h' → I h') := by
  have list {fuel : Nat} (one : ∀ (h : Heap) v n h', I h → heapRcDecAux fuel h v n = some h' → I h') :
      ∀ (vs : List Val) (h h' : Heap), I h → heapRcDecList fuel h vs = some h' → I h' := by
    intro vs
    induction vs with
    | nil => intro h h' H e; simp only [heapRcDecList] at e; cases e; exact H
    | cons v vs ih =>
      intro h h' H e
      simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨h1, e1, e2⟩ := e
      exact ih _ _ (one _ _ _ _ H e1) e2
  intro fuel
  induction fuel with
  | zero =>
    have one : ∀ (h : Heap) v n h', I h → heapRcDecAux 0 h v n = some h' → I h' := by
      intro h v n h' H e
      cases n with
      | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; exact H
      | succ n =>
        cases v with
        | ptr a =>
          simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
          obtain ⟨o, ho, e⟩ := e
          split at e
          · cases e; exact H
          rename_i hp
          split at e
          · cases e
          · split at e
            · cases e; exact hI.write H ho (by simpa using hp) (by simpa using hp)
            · cases e
        | _ => simp only [heapRcDecAux] at e; cases e; exact H
    exact ⟨one, list one⟩
  | succ f ihf =>
    have one : ∀ (h : Heap) v n h', I h → heapRcDecAux (f + 1) h v n = some h' → I h' := by
      intro h v n h' H e
      cases n with
      | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; exact H
      | succ n =>
        cases v with
        | ptr a =>
          simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
          obtain ⟨o, ho, e⟩ := e
          split at e
          · cases e; exact H
          rename_i hp
          split at e
          · cases e
          · split at e
            · cases e; exact hI.write H ho (by simpa using hp) (by simpa using hp)
            · exact ihf.2 _ _ _ (hI.erase H ho (by simpa using hp)) e
        | _ => simp only [heapRcDecAux] at e; cases e; exact H
    exact ⟨one, list one⟩

theorem rcDec_keeps (hI : RcClosed I) {h h' : Heap} {v : Val} {n : Nat} (H : I h) (e : heapRcDec h v n = some h') : I h' :=
  (rcDecs_keep hI _).1 _ _ _ _ H e

/-- `dec` revives nothing. -/
theorem dead_rcClosed (a : Addr) : RcClosed fun h => h.lookup? a = none where
  write {h b o c} H hb _ _ := by
    have hne : b ≠ a := fun e => by subst e; rw [H] at hb; cases hb
    rw [lookup_writeCell_ne h c hne]; exact H
  erase {h b o} H hb _ := by
    have hne : b ≠ a := fun e => by subst e; rw [H] at hb; cases hb
    rw [lookup_eraseCell_ne h hne]; exact H

/-- `dec` sets no mark. -/
theorem unmarked_rcClosed (a : Addr) : RcClosed fun h => ∀ o, h.lookup? a = some o → o.pers = false where
  write {h b o c} H hb _ hc := by
    intro o' ho'
    by_cases hne : b = a
    · subst hne
      obtain ⟨_, rfl⟩ | ⟨h1, _⟩ : (h.writeCell b c).lookup? b = some o' ∧ o' = c ∨ False ∧ True := by
        simp only [Heap.writeCell, Heap.lookup?, List.find?_cons, beq_self_eq_true] at ho'
        split at ho' <;> cases ho'
        exact .inl ⟨by simp_all [Heap.writeCell, Heap.lookup?], rfl⟩
      · exact hc
      · exact h1.elim
    · rw [lookup_writeCell_ne h c hne] at ho'; exact H _ ho'
  erase {h b o} H hb _ := by
    intro o' ho'
    by_cases hne : b = a
    · subst hne; rw [lookup_eraseCell_self] at ho'; cases ho'
    · rw [lookup_eraseCell_ne h hne] at ho'; exact H _ ho'

theorem alloc_keeps (hI : OpClosed I) {h h' : Heap} {t os ss v} (H : I h) (e : heapAlloc h t os ss = some (v, h')) : I h' := by
  unfold heapAlloc at e
  split at e
  · cases e
  · cases e; exact hI.alloc H rfl

theorem reuse_keeps (hI : OpClosed I) {h h' : Heap} {s t os ss v} (H : I h) (e : heapReuse h s t os ss = some (v, h')) : I h' := by
  unfold heapReuse at e
  split at e
  · exact alloc_keeps hI H e
  · rename_i a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨o, ho, e⟩ := e
    split at e
    · rename_i h1
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hD, e1, e⟩ := e
      have hE := hI.erase H ho (Heap.lookup?_one ho (by simpa using h1))
      have HD := (rcDecs_keep hI.toRcClosed _).2 _ _ _ hE e1
      have hd := (rcDecs_keep (dead_rcClosed a) _).2 _ _ _ (lookup_eraseCell_self h a) e1
      split at e
      · cases e
      · split at e
        · cases e; exact hI.fill HD hd rfl
        · exact alloc_keeps hI HD e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hD, e1, e⟩ := e
      exact alloc_keeps hI (rcDec_keeps hI.toRcClosed H e1) e
  · cases e

/-! ## The operations of the source semantics only -/

open Wave1Specs (heapObjSet heapScalarSet heapTagSet)

theorem objSet_keeps (hI : RcClosed I) {h h' : Heap} {a i v} (H : I h) (e : heapObjSet h a i v = some h') : I h' := by
  unfold heapObjSet at e
  split at e
  · rename_i o ho
    split at e
    · rename_i h1
      have hp := Heap.lookup?_one ho h1
      split at e
      · split at e <;> cases e; exact hI.write H ho hp hp
      · cases e
    · cases e
  · cases e

theorem scalarSet_keeps (hI : RcClosed I) {h h' : Heap} {a i s b} (H : I h) (e : heapScalarSet h a i s b = some h') : I h' := by
  unfold heapScalarSet at e
  split at e
  · rename_i o ho
    split at e
    · split at e
      · rename_i h1
        have hp := Heap.lookup?_one ho h1
        split at e <;> cases e; exact hI.write H ho hp hp
      · cases e
    · cases e
  · cases e

theorem tagSet_keeps (hI : RcClosed I) {h h' : Heap} {a t} (H : I h) (e : heapTagSet h a t = some h') : I h' := by
  unfold heapTagSet at e
  split at e
  · rename_i o ho
    split at e
    · rename_i h1
      have hp := Heap.lookup?_one ho h1
      cases e; exact hI.write H ho hp hp
    · cases e
  · cases e

theorem writeScalar_keeps (hI : RcClosed I) {h h' : Heap} {a n s b} (H : I h) (e : writeLcnfScalar? h a n s b = some h') : I h' := by
  simp only [writeLcnfScalar?, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨o, ho, e⟩ := e
  split at e
  · cases e
  rename_i h1
  have hp := Heap.lookup?_one ho (Decidable.not_not.1 h1)
  split at e
  · cases e
  split at e
  · obtain ⟨sc, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; exact hI.write H ho hp hp
  · obtain ⟨j, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact scalarSet_keeps hI H e

theorem releaseFields_keeps (hI : RcClosed I) {h : Heap} {a : Addr} {o : HeapObj} (H : I h) (ho : h.lookup? a = some o)
    (hp : o.pers = false) : ∀ {n h'}, releaseFields h a n = some h' →
      I h' ∧ ∀ o, h'.lookup? a = some o → o.pers = false := by
  have hJ := hI.and (unmarked_rcClosed a)
  intro n
  induction n with
  | zero => intro h' e; cases e; exact ⟨H, fun o' ho' => by rw [ho] at ho'; cases ho'; exact hp⟩
  | succ i ih =>
    intro h' e
    simp only [releaseFields, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, o1, ho1, v, -, h2, e2, o2, ho2, e⟩ := e
    cases e
    have H2 := rcDec_keeps hJ (ih e1) e2
    have hp2 := H2.2 _ ho2
    exact hJ.write H2 ho2 hp2 hp2

theorem reuseInPlace_keeps (hI : RcClosed I) {h h' : Heap} {a c u os} (H : I h) (e : reuseInPlace h a c u os = some h') : I h' := by
  simp only [reuseInPlace, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨o, ho, e⟩ := e
  split at e
  · rename_i h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hp := Heap.lookup?_one ho h1.1.1
    cases e; exact hI.write H ho hp hp
  · cases e

end

/-! ## Runs -/

/-- Every call that `call` allows from a heap with `I` can only end in a heap with `I`. -/
def CallKeeps {α : Type} (I : Heap → Prop) (call : α → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ f vs h Q, I h → call f vs h Q → call f vs h fun v h' => Q v h' ∧ I h'

/-- **A run of LNIR0 keeps every property that the four writes and the declared functions keep.** -/
theorem OmniEval.keeps {I : Heap → Prop} (hI : OpClosed I) {prog : ProgEnv} (hX : CallKeeps I prog.extCall)
    {env jps h c Q} (hr : OmniEval prog env jps h c Q) (H : I h) :
    OmniEval prog env jps h c fun v h' => Q v h' ∧ I h' := by
  induction hr with
  | ret a b c => exact .ret a b ⟨c, H⟩
  | letLit _ ih => exact .letLit (ih H)
  | letOp a b _ ih => exact .letOp a b (ih H)
  | alloc a b c _ ih => exact .alloc a b c (ih (alloc_keeps hI H c))
  | reuse a b c d _ ih => exact .reuse a b c d (ih (reuse_keeps hI H d))
  | rcInc a b _ ih => exact .rcInc a b (ih (rcInc_keeps hI.toRcClosed H b))
  | rcDec a b _ ih => exact .rcDec a b (ih (rcDec_keeps hI.toRcClosed H b))
  | callInternal a b c _ _ ihb ihk => exact .callInternal a b c (ihb H) fun v hm q => ihk v hm q.1 q.2
  | callExtern a b c _ ihk => exact .callExtern a b (hX _ _ _ _ H c) fun v hm q => ihk v hm q.1 q.2
  | cases a b _ ih => exact .cases a b (ih H)
  | jp _ ih => exact .jp (ih H)
  | jmp a b c _ ih => exact .jmp a b c (ih H)
  | guardTrue a _ ih => exact .guardTrue a (ih H)
  | guardFalse a _ ih => exact .guardFalse a (ih H)

/-- **The same for a run of impure LCNF**; closures are called through `applyCall`. -/
theorem LCNFEval.keeps {ok : HeapObj → Prop} {I : Heap → Prop} (hI : OpClosed I) {prog : LProg} (hX : CallKeeps I prog.extCall)
    (hA : CallKeeps I prog.applyCall) {ρ jps h c Q} (hr : LCNFEvalOn ok prog ρ jps h c Q) (H : I h) :
    LCNFEvalOn ok prog ρ jps h c fun v h' => Q v h' ∧ I h' := by
  have hR := hI.toRcClosed
  induction hr with
  | ret a b c => exact .ret a b ⟨c, H⟩
  | lit a b _ ih => exact .lit a b (ih H)
  | erased a _ ih => exact .erased a (ih H)
  | oproj a b c d _ ih => exact .oproj a b c d (ih H)
  | uproj a b c d _ ih => exact .uproj a b c d (ih H)
  | sproj a b c d e _ ih => exact .sproj a b c d e (ih H)
  | ctorBool a b _ ih => exact .ctorBool a b (ih H)
  | ctorNullary a b c d e _ ih => exact .ctorNullary a b c d e (ih H)
  | ctorAlloc a b c d e f _ ih => exact .ctorAlloc a b c d e f (ih (alloc_keeps hI H f))
  | resetExcl a b c d e _ ih =>
    exact .resetExcl a b c d e (ih (releaseFields_keeps hR H c (Heap.lookup?_one c d) e).1)
  | resetShared a b c d e _ ih => exact .resetShared a b c d e (ih (rcDec_keeps hR H e))
  | reuseAlloc a b c d e _ ih => exact .reuseAlloc a b c d e (ih (alloc_keeps hI H e))
  | reuseInPlace a b c d _ ih => exact .reuseInPlace a b c d (ih (reuseInPlace_keeps hR H d))
  | boxSmall a b c d _ ih => exact .boxSmall a b c d (ih H)
  | boxWide a b c d e _ ih => exact .boxWide a b c d e (ih (alloc_keeps hI H e))
  | unboxSmall a b c d _ ih => exact .unboxSmall a b c d (ih H)
  | unboxWide a b c d e f _ ih => exact .unboxWide a b c d e f (ih H)
  | isShared a b c _ ih => exact .isShared a b c (ih H)
  | fvarCopy a b c _ ih => exact .fvarCopy a b c (ih H)
  | fapPrim a b c _ ih => exact .fapPrim a b c (ih H)
  | fapLocal a b c d e f _ _ ihb ihk => exact .fapLocal a b c d e f (ihb H) fun v hm q => ihk v hm q.1 q.2
  | fapExt a b c d e _ ihk => exact .fapExt a b c d (hX _ _ _ _ H e) fun v hm q => ihk v hm q.1 q.2
  | fvarApp a b c d e _ ihk => exact .fvarApp a b c d (hA _ _ _ _ H e) fun v hm q => ihk v hm q.1 q.2
  | inc a b c _ ih => exact .inc a b c (ih (rcInc_keeps hR H c))
  | dec a b c _ ih => exact .dec a b c (ih (rcDec_keeps hR H c))
  | decKnown a b c d _ ih => exact .decKnown a b c d (ih (rcDec_keeps hR H d))
  | incPersistent a b _ ih => exact .incPersistent a b (ih H)
  | decPersistent a b _ ih => exact .decPersistent a b (ih H)
  | delPtr a b c _ ih => exact .delPtr a b c (ih (hR.erase H b c))
  | delScalar a _ ih => exact .delScalar a (ih H)
  | oset a b s c _ ih => exact .oset a b s c (ih (objSet_keeps hR H c))
  | uset a b c d s e _ ih => exact .uset a b c d s e (ih (scalarSet_keeps hR H e))
  | sset a b c d s e _ ih => exact .sset a b c d s e (ih (writeScalar_keeps hR H e))
  | setTag a s b _ ih => exact .setTag a s b (ih (tagSet_keeps hR H b))
  | cases a b c _ ih => exact .cases a b c (ih H)
  | jp _ ih => exact .jp (ih H)
  | jmp a b c _ ih => exact .jmp a b c (ih H)

end LeanNative.Proofs.Persistent
