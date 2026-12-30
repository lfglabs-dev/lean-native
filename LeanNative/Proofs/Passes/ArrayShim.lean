import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.OmniEvalRename
import LeanNative.Proofs.Passes.ValNormPost
import LeanNative.Proofs.Passes.ExtOn
import LeanNative.Proofs.Passes.DeadPass

/-!
# Runtime Array Shim Contract & Concrete Heap Model (`LeanNative.Proofs.Passes.ArrayShim`)

`ArrayShimSpec ext` states the elimination contract on `lean_native_rt_*array*` runtime primitives
needed by `UnboxScalarArray` and `BitpackArray`:
- Every clause is an implication `... → ext fn args h Q → ...`, so any oracle without array calls
  (`(fun _ _ _ _ => False)`, `PipelineRefines.model'`, `ScalarSetter.model`) satisfies it trivially,
  while `arrayModel` provides a non-vacuous concrete `tag = 246` array oracle satisfying
  `ArrayShimSpec`, `ExtRename`, `ExtDead`, and `ExtNorm` simultaneously.
-/

namespace LeanNative.Proofs.Passes.ArrayShim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.DeadRel

/-- Lean runtime dynamic array tag (`LeanArray = 246`). -/
def arrTag : Nat := 246

/-- Allocate a fresh exclusive array cell at `h.nextAddr` holding elements `elems`. -/
def freshArr (h : Heap) (elems : List Val) : Heap :=
  { (h.writeCell h.nextAddr ⟨1, arrTag, elems, [], false⟩) with nextAddr := h.nextAddr + 1 }

/-- All elements in `elems` are immediate tagged values (`Val.imm _`). -/
def AllImm (elems : List Val) : Prop :=
  ∀ e ∈ elems, ∃ k, e = .imm k

/-- Outcome of `lean_array_push` on an exclusive (`rc = 1`) all-immediate array cell `a`:
    either in-place append at `a` (when `size < capacity`) or reallocation to `h.nextAddr`
    freeing `a` (`lean_copy_expand_array(a, true)` when `size == capacity`). -/
def IsPushOutcome (h : Heap) (a : Addr) (elems' : List Val) (v : Val) (h' : Heap) : Prop :=
  (v = .ptr a ∧ h' = h.writeCell a ⟨1, arrTag, elems', [], false⟩) ∨
  (v = .ptr h.nextAddr ∧ h' = freshArr (h.eraseCell a) elems')

/-- Elimination contract on Lean's `Array` runtime shims over immediate scalar/finite-domain elements. -/
structure ArrayShimSpec (ext : ExtOracle) : Prop where
  mkEmpty : ∀ (cap : Nat) (h : Heap) (Q : Val → Heap → Prop),
    ext "lean_native_rt_mk_empty_array_with_capacity" [.imm cap] h Q →
    Q (.ptr h.nextAddr) (freshArr h []) ∧
      ext "lean_native_rt_mk_empty_array_with_capacity" [.imm cap] h
        (fun v h' => Q v h' ∧ v = .ptr h.nextAddr ∧ h' = freshArr h [])
  mkArray : ∀ (len n : Nat) (h : Heap) (Q : Val → Heap → Prop),
    ext "lean_native_rt_mk_array" [.imm len, .imm n] h Q →
    Q (.ptr h.nextAddr) (freshArr h (List.replicate len (.imm n))) ∧
      ext "lean_native_rt_mk_array" [.imm len, .imm n] h
        (fun v h' => Q v h' ∧ v = .ptr h.nextAddr ∧
          h' = freshArr h (List.replicate len (.imm n)))
  pushImm : ∀ (a : Addr) (elems : List Val) (n : Nat) (h : Heap) (Q : Val → Heap → Prop),
    h.lookup? a = some ⟨1, arrTag, elems, [], false⟩ →
    AllImm elems →
    ext "lean_native_rt_array_push" [.ptr a, .imm n] h Q →
    (∃ v h', IsPushOutcome h a (elems ++ [.imm n]) v h' ∧ Q v h') ∧
      ext "lean_native_rt_array_push" [.ptr a, .imm n] h
        (fun v h' => Q v h' ∧ IsPushOutcome h a (elems ++ [.imm n]) v h')
  fgetImm : ∀ (fn : String) (a : Addr) (rc : Nat) (elems : List Val) {pers : Bool} (idx v : Nat)
    (h : Heap) (Q : Val → Heap → Prop),
    (fn = "lean_native_rt_array_fget_borrowed" ∨ fn = "lean_native_rt_array_fget") →
    h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ →
    elems[idx]? = some (.imm v) →
    ext fn [.ptr a, .imm idx] h Q →
    Q (.imm v) h
  ugetImm : ∀ (fn : String) (a : Addr) (rc : Nat) (elems : List Val) {pers : Bool} (idxVal : Val)
    (h : Heap) (Q : Val → Heap → Prop),
    (fn = "lean_native_rt_array_uget_borrowed" ∨ fn = "lean_native_rt_array_uget") →
    h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ →
    AllImm elems →
    ext fn [.ptr a, idxVal] h Q →
    ∃ (idx : BitVec 64) (hlt : idx.toNat < elems.length),
      idxVal = .word .usize idx ∧ Q (elems[idx.toNat]'hlt) h
  fsetPost : ∀ (arrVal : Val) (idx n : Nat) (h : Heap) (Q : Val → Heap → Prop),
    ext "lean_native_rt_array_fset" [arrVal, .imm idx, .imm n] h Q →
    ext "lean_native_rt_array_fset" [arrVal, .imm idx, .imm n] h fun dstVal h' =>
      Q dstVal h' ∧
      ∃ a' elems',
        dstVal = .ptr a' ∧
        h'.lookup? a' = some ⟨1, arrTag, elems', [], false⟩ ∧
        idx < elems'.length ∧
        elems'[idx]? = some (.imm n) ∧
        (∀ a0 rc0 elems0 pers0, arrVal = .ptr a0 → h.lookup? a0 = some ⟨rc0, arrTag, elems0, [], pers0⟩ →
          elems'.length = elems0.length ∧ ∀ j, j ≠ idx → elems'[j]? = elems0[j]?)
  fsetReplaceImm : ∀ (a : Addr) (elems1 elems2 : List Val) (j old1 old2 n2 : Nat) (h1 h2 : Heap)
    (Q : Val → Heap → Prop),
    h1.lookup? a = some ⟨1, arrTag, elems1, [], false⟩ →
    h2.lookup? a = some ⟨1, arrTag, elems2, [], false⟩ →
    elems1.length = elems2.length →
    elems1[j]? = some (.imm old1) →
    elems2[j]? = some (.imm old2) →
    ext "lean_native_rt_array_fset" [.ptr a, .imm j, .imm n2] h1 Q →
    j < elems1.length ∧
      Q (.ptr a) (h1.writeCell a ⟨1, arrTag, elems1.set j (.imm n2), [], false⟩) ∧
      ∀ (P : Val → Heap → Prop),
        P (.ptr a) (h2.writeCell a ⟨1, arrTag, elems2.set j (.imm n2), [], false⟩) →
        ext "lean_native_rt_array_fset" [.ptr a, .imm j, .imm n2] h2 P
  usetExclImm : ∀ (a : Addr) (elems : List Val) (idxVal : Val) (n : Nat)
    (h : Heap) (Q : Val → Heap → Prop),
    h.lookup? a = some ⟨1, arrTag, elems, [], false⟩ →
    AllImm elems →
    ext "lean_native_rt_array_uset" [.ptr a, idxVal, .imm n] h Q →
    ∃ idx : BitVec 64,
      idxVal = .word .usize idx ∧
      idx.toNat < elems.length ∧
      Q (.ptr a) (h.writeCell a ⟨1, arrTag, elems.set idx.toNat (.imm n), [], false⟩)
  arraySize : ∀ (a : Addr) (rc : Nat) (elems : List Val) {pers : Bool} (h : Heap) (Q : Val → Heap → Prop),
    h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ →
    elems.length < 2 ^ 63 →
    ext "lean_native_rt_array_size" [.ptr a] h Q →
    Q (.word .usize (BitVec.ofNat 64 elems.length)) h
  arrayGetSize : ∀ (a : Addr) (rc : Nat) (elems : List Val) {pers : Bool} (h : Heap) (Q : Val → Heap → Prop),
    h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ →
    elems.length < 2 ^ 63 →
    ext "lean_native_rt_array_get_size" [.ptr a] h Q →
    Q (.imm elems.length) h
  pureQuery : ∀ (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop),
    (fn = "lean_native_rt_array_fget_borrowed" ∨
     fn = "lean_native_rt_array_size" ∨
     fn = "lean_native_rt_array_get_size") →
    ext fn args h Q →
    ext fn args h (fun v h' => Q v h' ∧ h' = h)

theorem ArrayShimSpec.fsetExcl {ext : ExtOracle} (hS : ArrayShimSpec ext)
    (a : Addr) (elems : List Val) (j old n : Nat) (h : Heap) (Q : Val → Heap → Prop)
    (hl : h.lookup? a = some ⟨1, arrTag, elems, [], false⟩)
    (he : elems[j]? = some (.imm old))
    (hc : ext "lean_native_rt_array_fset" [.ptr a, .imm j, .imm n] h Q) :
    j < elems.length ∧ Q (.ptr a) (h.writeCell a ⟨1, arrTag, elems.set j (.imm n), [], false⟩) := by
  have ⟨hlt, hQ, _⟩ := hS.fsetReplaceImm a elems elems j old old n h h Q hl hl rfl he he hc
  exact ⟨hlt, hQ⟩

theorem spec_none : ArrayShimSpec (fun _ _ _ _ => False) where
  mkEmpty _ _ _ h := h.elim
  mkArray _ _ _ _ h := h.elim
  pushImm _ _ _ _ _ _ _ h := h.elim
  fgetImm _ _ _ _ {_} _ _ _ _ _ _ _ h := h.elim
  ugetImm _ _ _ _ {_} _ _ _ _ _ _ h := h.elim
  fsetPost _ _ _ _ _ h := h.elim
  fsetReplaceImm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  usetExclImm _ _ _ _ _ _ _ _ h := h.elim
  arraySize _ _ _ {_} _ _ _ _ h := h.elim
  arrayGetSize _ _ _ {_} _ _ _ _ h := h.elim
  pureQuery _ _ _ _ _ h := h.elim

/-- Any oracle that returns `False` on all 11 array shim symbols satisfies `ArrayShimSpec`. -/
theorem spec_of_disjoint {ext : ExtOracle}
    (hDisj : ∀ fn args h Q,
      fn ∈ ["lean_native_rt_mk_empty_array_with_capacity", "lean_native_rt_mk_array",
        "lean_native_rt_array_push", "lean_native_rt_array_fget_borrowed",
        "lean_native_rt_array_fget", "lean_native_rt_array_uget_borrowed",
        "lean_native_rt_array_uget", "lean_native_rt_array_fset",
        "lean_native_rt_array_uset", "lean_native_rt_array_size",
        "lean_native_rt_array_get_size"] → ¬ ext fn args h Q) :
    ArrayShimSpec ext where
  mkEmpty _ _ _ hc := (hDisj _ _ _ _ (by simp) hc).elim
  mkArray _ _ _ _ hc := (hDisj _ _ _ _ (by simp) hc).elim
  pushImm _ _ _ _ _ _ _ hc := (hDisj _ _ _ _ (by simp) hc).elim
  fgetImm fn _ _ _ {_} _ _ _ _ hfn _ _ hc := by
    rcases hfn with rfl | rfl
    · exact (hDisj _ _ _ _ (by simp) hc).elim
    · exact (hDisj _ _ _ _ (by simp) hc).elim
  ugetImm fn _ _ _ {_} _ _ _ hfn _ _ hc := by
    rcases hfn with rfl | rfl
    · exact (hDisj _ _ _ _ (by simp) hc).elim
    · exact (hDisj _ _ _ _ (by simp) hc).elim
  fsetPost _ _ _ _ _ hc := (hDisj _ _ _ _ (by simp) hc).elim
  fsetReplaceImm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc := (hDisj _ _ _ _ (by simp) hc).elim
  usetExclImm _ _ _ _ _ _ _ _ hc := (hDisj _ _ _ _ (by simp) hc).elim
  arraySize _ _ _ {_} _ _ _ _ hc := (hDisj _ _ _ _ (by simp) hc).elim
  arrayGetSize _ _ _ {_} _ _ _ _ hc := (hDisj _ _ _ _ (by simp) hc).elim
  pureQuery fn _ _ _ hfn hc := by
    rcases hfn with rfl | rfl | rfl
    · exact (hDisj _ _ _ _ (by simp) hc).elim
    · exact (hDisj _ _ _ _ (by simp) hc).elim
    · exact (hDisj _ _ _ _ (by simp) hc).elim

theorem arrayShimSpec_extOn {ext : ExtOracle} (A : String → Bool) (hS : ArrayShimSpec ext) :
    ArrayShimSpec (extOn A ext) where
  mkEmpty cap h Q hc :=
    let ⟨h1, h2⟩ := hS.mkEmpty cap h Q hc.2
    ⟨h1, hc.1, h2⟩
  mkArray len n h Q hc :=
    let ⟨h1, h2⟩ := hS.mkArray len n h Q hc.2
    ⟨h1, hc.1, h2⟩
  pushImm a elems n h Q hl hAll hc :=
    let ⟨h1, h2⟩ := hS.pushImm a elems n h Q hl hAll hc.2
    ⟨h1, hc.1, h2⟩
  fgetImm fn a rc elems {_} idx v h Q hfn hl he hc := hS.fgetImm fn a rc elems idx v h Q hfn hl he hc.2
  ugetImm fn a rc elems {_} idx h Q hfn hl ha hc := hS.ugetImm fn a rc elems idx h Q hfn hl ha hc.2
  fsetPost arrVal idx n h Q hc := ⟨hc.1, hS.fsetPost arrVal idx n h Q hc.2⟩
  fsetReplaceImm a e1 e2 j old1 old2 n2 h1 h2 Q hl1 hl2 hlen he1 he2 hc :=
    let ⟨hlt, hQ, hRep⟩ := hS.fsetReplaceImm a e1 e2 j old1 old2 n2 h1 h2 Q hl1 hl2 hlen he1 he2 hc.2
    ⟨hlt, hQ, fun P hP => ⟨hc.1, hRep P hP⟩⟩
  usetExclImm a elems idx n h Q hl ha hc := hS.usetExclImm a elems idx n h Q hl ha hc.2
  arraySize a rc elems {_} h Q hl hb hc := hS.arraySize a rc elems h Q hl hb hc.2
  arrayGetSize a rc elems {_} h Q hl hb hc := hS.arrayGetSize a rc elems h Q hl hb hc.2
  pureQuery fn args h Q hfn hc := ⟨hc.1, hS.pureQuery fn args h Q hfn hc.2⟩

/-! ## Concrete Non-Vacuous Array Oracle (`arrayModel`) -/

def arrayModel (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (fn = "lean_native_rt_mk_empty_array_with_capacity" ∧
    ∃ cap, args = [.imm cap] ∧ Q (.ptr h.nextAddr) (freshArr h [])) ∨
  (fn = "lean_native_rt_mk_array" ∧
    ∃ len n, args = [.imm len, .imm n] ∧ Q (.ptr h.nextAddr) (freshArr h (List.replicate len (.imm n)))) ∨
  (fn = "lean_native_rt_array_push" ∧
    ∃ a n elems, args = [.ptr a, .imm n] ∧ AllImm elems ∧
      h.lookup? a = some ⟨1, arrTag, elems, [], false⟩ ∧
      (∀ v h', IsPushOutcome h a (elems ++ [.imm n]) v h' → Q v h')) ∨
  ((fn = "lean_native_rt_array_fget_borrowed" ∨ fn = "lean_native_rt_array_fget") ∧
    ∃ a idx rc elems v pers, args = [.ptr a, .imm idx] ∧
      h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ ∧
      elems[idx]? = some (.imm v) ∧ Q (.imm v) h) ∨
  ((fn = "lean_native_rt_array_uget_borrowed" ∨ fn = "lean_native_rt_array_uget") ∧
    ∃ a idx rc elems v pers, args = [.ptr a, .word .usize idx] ∧
      h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ ∧
      elems[idx.toNat]? = some (.imm v) ∧ Q (.imm v) h) ∨
  (fn = "lean_native_rt_array_fset" ∧
    ∃ a idx n elems old, args = [.ptr a, .imm idx, .imm n] ∧
      h.lookup? a = some ⟨1, arrTag, elems, [], false⟩ ∧
      elems[idx]? = some (.imm old) ∧
      Q (.ptr a) (h.writeCell a ⟨1, arrTag, elems.set idx (.imm n), [], false⟩)) ∨
  (fn = "lean_native_rt_array_uset" ∧
    ∃ a idx n elems old, args = [.ptr a, .word .usize idx, .imm n] ∧ AllImm elems ∧
      h.lookup? a = some ⟨1, arrTag, elems, [], false⟩ ∧
      elems[idx.toNat]? = some (.imm old) ∧
      Q (.ptr a) (h.writeCell a ⟨1, arrTag, elems.set idx.toNat (.imm n), [], false⟩)) ∨
  (fn = "lean_native_rt_array_size" ∧
    ∃ a rc elems pers, args = [.ptr a] ∧
      h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ ∧
      elems.length < 2 ^ 63 ∧ Q (.word .usize (BitVec.ofNat 64 elems.length)) h) ∨
  (fn = "lean_native_rt_array_get_size" ∧
    ∃ a rc elems pers, args = [.ptr a] ∧
      h.lookup? a = some ⟨rc, arrTag, elems, [], pers⟩ ∧
      elems.length < 2 ^ 63 ∧ Q (.imm elems.length) h)

private theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem lookup_writeCell_pos (h : Heap) (a : Addr) (o : HeapObj) (ho : o.minRc ≤ o.rc) :
    (h.writeCell a o).lookup? a = some o := by
  simp [Heap.lookup?, Heap.writeCell, ho]

theorem arrayModel_spec : ArrayShimSpec arrayModel where
  mkEmpty cap h Q hc := by
    rcases hc with ⟨_, cap', hEq, hQ⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
      ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
    · simp only [List.cons.injEq, Val.imm.injEq, and_true] at hEq
      subst hEq
      exact ⟨hQ, Or.inl ⟨rfl, cap, rfl, hQ, rfl, rfl⟩⟩
    all_goals simp at hF
  mkArray len n h Q hc := by
    rcases hc with ⟨hF, _⟩ | ⟨_, len', n', hEq, hQ⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
      ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
    any_goals simp at hF
    simp only [List.cons.injEq, Val.imm.injEq, and_true] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨hQ, Or.inr (Or.inl ⟨rfl, len, n, rfl, hQ, rfl, rfl⟩)⟩
  pushImm a elems n h Q hl _ hc := by
    rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, a', n', elems', hEq, hAll, hl', hQ⟩ | ⟨hF, _⟩ |
      ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
    any_goals simp at hF
    simp only [List.cons.injEq, Val.ptr.injEq, Val.imm.injEq, and_true] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    rw [hl] at hl'
    injection hl' with hObj
    cases hObj
    exact ⟨⟨.ptr h.nextAddr, freshArr (h.eraseCell a) (elems ++ [.imm n]),
        Or.inr ⟨rfl, rfl⟩, hQ _ _ (Or.inr ⟨rfl, rfl⟩)⟩,
      Or.inr (Or.inr (Or.inl ⟨rfl, a, n, elems, rfl, hAll, hl,
        fun v h' hOut => ⟨hQ v h' hOut, hOut⟩⟩))⟩
  fgetImm fn a rc elems {_} idx v h Q hfn hl he hc := by
    rcases hfn with rfl | rfl
    · rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, a', idx', rc', elems', v', _, hEq, hl', he', hQ⟩ |
        ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
      any_goals simp at hF
      simp only [List.cons.injEq, Val.ptr.injEq, Val.imm.injEq, and_true] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      rw [hl] at hl'
      injection hl' with hObj
      cases hObj
      rw [he] at he'
      injection he' with hv
      cases hv
      exact hQ
    · rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨_, a', idx', rc', elems', v', _, hEq, hl', he', hQ⟩ |
        ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
      any_goals simp at hF
      simp only [List.cons.injEq, Val.ptr.injEq, Val.imm.injEq, and_true] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      rw [hl] at hl'
      injection hl' with hObj
      cases hObj
      rw [he] at he'
      injection he' with hv
      cases hv
      exact hQ
  ugetImm fn a rc elems {_} idxVal h Q hfn hl _ hc := by
    rcases hfn with rfl | rfl
    · rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
        ⟨_, a', idx', rc', elems', v', _, hEq, hl', he', hQ⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
      any_goals simp at hF
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      rw [hl] at hl'
      injection hl' with hObj
      cases hObj
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he'
      exact ⟨idx', hlt, rfl, hget.symm ▸ hQ⟩
    · rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
        ⟨_, a', idx', rc', elems', v', _, hEq, hl', he', hQ⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
      any_goals simp at hF
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      rw [hl] at hl'
      injection hl' with hObj
      cases hObj
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he'
      exact ⟨idx', hlt, rfl, hget.symm ▸ hQ⟩
  fsetPost arrVal idx n h Q hc := by
    rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
      ⟨_, a, idx', n', elems, old, hEq, hl, he, hQ⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
    any_goals simp at hF
    simp only [List.cons.injEq, Val.imm.injEq, and_true] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    have hlt : idx < elems.length := getElem?_some_lt he
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, a, idx, n, elems, old, rfl,
      hl, he, hQ, a, elems.set idx (.imm n), rfl, lookup_writeCell_pos h a _ (by simp), ?_,
      List.getElem?_set_self hlt, ?_⟩)))))
    · simpa using hlt
    · intro a0 rc0 elems0 _ hptr hl0
      injection hptr with ha
      subst ha
      rw [hl] at hl0
      injection hl0 with hObj
      cases hObj
      exact ⟨List.length_set, fun j hj => List.getElem?_set_ne (Ne.symm hj)⟩
  fsetReplaceImm a elems1 elems2 j old1 old2 n2 h1 h2 Q hl1 hl2 _ he1 he2 hc := by
    rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
      ⟨_, a', j', n2', elems', _, hEq, hl1', _, hQ⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
    any_goals simp at hF
    simp only [List.cons.injEq, Val.ptr.injEq, Val.imm.injEq, and_true] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    rw [hl1] at hl1'
    injection hl1' with hObj
    cases hObj
    exact ⟨getElem?_some_lt he1, hQ, fun P hP =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, a, j, n2, elems2, old2, rfl,
        hl2, he2, hP⟩)))))⟩
  usetExclImm a elems idxVal n h Q hl _ hc := by
    rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
      ⟨_, a', idx', n', elems', _, hEq, _, hl', he', hQ⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
    any_goals simp at hF
    simp only [List.cons.injEq, Val.ptr.injEq, Val.imm.injEq, and_true] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    rw [hl] at hl'
    injection hl' with hObj
    cases hObj
    exact ⟨idx', rfl, getElem?_some_lt he', hQ⟩
  arraySize a rc elems {_} h Q hl _ hc := by
    rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
      ⟨_, a', rc', elems', _, hEq, hl', _, hQ⟩ | ⟨hF, _⟩
    any_goals simp at hF
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hEq
    subst hEq
    rw [hl] at hl'
    injection hl' with hObj
    cases hObj
    exact hQ
  arrayGetSize a rc elems {_} h Q hl _ hc := by
    rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
      ⟨hF, _⟩ | ⟨_, a', rc', elems', _, hEq, hl', _, hQ⟩
    any_goals simp at hF
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hEq
    subst hEq
    rw [hl] at hl'
    injection hl' with hObj
    cases hObj
    exact hQ
  pureQuery fn args h Q hfn hc := by
    rcases hfn with rfl | rfl | rfl
    · rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hfn', a, idx, rc, elems, v, pers, hEq, hl, he, hQ⟩ |
        ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩
      any_goals simp at hF
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn', a, idx, rc, elems, v, pers, hEq, hl, he, hQ, rfl⟩)))
    · rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
        ⟨_, a, rc, elems, pers, hEq, hl, hb, hQ⟩ | ⟨hF, _⟩
      any_goals simp at hF
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, a, rc, elems, pers, hEq, hl, hb, hQ, rfl⟩)))))))
    · rcases hc with ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ | ⟨hF, _⟩ |
        ⟨hF, _⟩ | ⟨_, a, rc, elems, pers, hEq, hl, hb, hQ⟩
      any_goals simp at hF
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, a, rc, elems, pers, hEq, hl, hb, hQ, rfl⟩)))))))

theorem freshArr_eq_alloc (h : Heap) (elems : List Val) (hwf : elems.all (valWellFormed h) = true) :
    heapAlloc h arrTag elems [] = some (.ptr h.nextAddr, freshArr h elems) := by
  simp [heapAlloc, hwf, freshArr]

theorem allImm_wellFormed (h : Heap) {elems : List Val} (hAll : AllImm elems) :
    elems.all (valWellFormed h) = true := by
  refine List.all_eq_true.mpr fun e he => ?_
  obtain ⟨k, rfl⟩ := hAll e he
  rfl

theorem allImm_replicate (len n : Nat) : AllImm (List.replicate len (.imm n)) := by
  intro e he
  exact ⟨n, List.eq_of_mem_replicate he⟩

theorem arrayModel_extNorm (m : Module) : ExtNorm (progOf arrayModel m) := by
  intro fn args h Q hc _ hh
  simp only [progOf] at hc ⊢
  rcases hc with ⟨hfn, cap, rfl, hQ⟩ | ⟨hfn, len, n, rfl, hQ⟩ |
    ⟨hfn, a, n, elems, rfl, hAll, hl, hQ⟩ | ⟨hfn, a, idx, rc, elems, v, pers, rfl, hl, he, hQ⟩ |
    ⟨hfn, a, idx, rc, elems, v, pers, rfl, hl, he, hQ⟩ | ⟨hfn, a, idx, n, elems, old, rfl, hl, he, hQ⟩ |
    ⟨hfn, a, idx, n, elems, old, rfl, hAll, hl, he, hQ⟩ | ⟨hfn, a, rc, elems, pers, rfl, hl, hb, hQ⟩ |
    ⟨hfn, a, rc, elems, pers, rfl, hl, hb, hQ⟩
  · refine Or.inl ⟨hfn, cap, rfl, hQ, trivial, ?_⟩
    exact (heapAlloc_norm hh (by simp) (freshArr_eq_alloc h [] rfl)).2
  · refine Or.inr (Or.inl ⟨hfn, len, n, rfl, hQ, trivial, ?_⟩)
    have ha := freshArr_eq_alloc h (List.replicate len (.imm n))
      (allImm_wellFormed h (allImm_replicate len n))
    exact (heapAlloc_norm hh (fun v hv => by rw [List.eq_of_mem_replicate hv]; trivial) ha).2
  · refine Or.inr (Or.inr (Or.inl ⟨hfn, a, n, elems, rfl, hAll, hl, ?_⟩))
    rintro v h' hOut
    rcases hOut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hQ _ _ (Or.inl ⟨rfl, rfl⟩), trivial, ?_⟩
      intro c hc' v hv
      rcases List.mem_cons.mp hc' with rfl | hm
      · rcases List.mem_append.mp hv with h1 | h2
        · exact lookup_objs_norm hh hl v h1
        · simp only [List.mem_singleton] at h2; subst h2; trivial
      · exact hh c (List.mem_filter.mp hm).1 v hv
    · refine ⟨hQ _ _ (Or.inr ⟨rfl, rfl⟩), trivial, ?_⟩
      have hhErase : HeapNorm (h.eraseCell a) := fun c hc' v hv =>
        hh c (List.mem_filter.mp hc').1 v hv
      have hAll' : AllImm (elems ++ [.imm n]) := fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hAll e h1
        · simp only [List.mem_singleton] at h2; exact ⟨n, h2⟩
      have ha := freshArr_eq_alloc (h.eraseCell a) (elems ++ [.imm n])
        (allImm_wellFormed (h.eraseCell a) hAll')
      exact (heapAlloc_norm hhErase
        (fun v hv => by obtain ⟨k, rfl⟩ := hAll' v hv; trivial) ha).2
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, a, idx, rc, elems, v, pers, rfl, hl, he, hQ, trivial, hh⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, a, idx, rc, elems, v, pers, rfl, hl, he, hQ, trivial, hh⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, a, idx, n, elems, old, rfl, hl, he,
      hQ, trivial, ?_⟩)))))
    intro c hc' v hv
    rcases List.mem_cons.mp hc' with rfl | hm
    · rcases List.mem_or_eq_of_mem_set hv with h1 | rfl
      · exact lookup_objs_norm hh hl v h1
      · trivial
    · exact hh c (List.mem_filter.mp hm).1 v hv
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, a, idx, n, elems, old, rfl, hAll, hl, he,
      hQ, trivial, ?_⟩))))))
    intro c hc' v hv
    rcases List.mem_cons.mp hc' with rfl | hm
    · rcases List.mem_or_eq_of_mem_set hv with h1 | rfl
      · exact lookup_objs_norm hh hl v h1
      · trivial
    · exact hh c (List.mem_filter.mp hm).1 v hv
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hfn, a, rc, elems, pers, rfl, hl, hb, hQ, AiPccJoinProofs.i64_clamp _, hh⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hfn, a, rc, elems, pers, rfl, hl, hb, hQ, trivial, hh⟩)))))))

private theorem valsRel_allImm_eq {ρ : AMap} :
    ∀ {xs ys : List Val}, AllImm xs → ValsRel ρ xs ys → ys = xs
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hAll, ⟨hv, hvs⟩ => by
    obtain ⟨k, rfl⟩ := hAll x List.mem_cons_self
    simp only [ValRel] at hv
    subst hv
    exact congrArg (Val.imm k :: ·)
      (valsRel_allImm_eq (fun e he => hAll e (List.mem_cons_of_mem _ he)) hvs)
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem valsRel_allImm_refl (ρ : AMap) :
    ∀ {xs : List Val}, AllImm xs → ValsRel ρ xs xs
  | [], _ => trivial
  | x :: xs, hAll => by
    obtain ⟨k, rfl⟩ := hAll x List.mem_cons_self
    exact ⟨rfl, valsRel_allImm_refl ρ (fun e he => hAll e (List.mem_cons_of_mem _ he))⟩

private theorem valsRel_getElem?_imm {ρ : AMap} {v : Nat} :
    ∀ {xs ys : List Val} {i : Nat}, ValsRel ρ xs ys → xs[i]? = some (.imm v) → ys[i]? = some (.imm v)
  | [], _, _, _, he => by simp at he
  | _ :: _, [], _, h, _ => h.elim
  | x :: _, y :: _, 0, ⟨hv, _⟩, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    simp only [ValRel] at hv
    subst hv
    rfl
  | _ :: xs, _ :: ys, i + 1, ⟨_, hvs⟩, he => by
    simp only [List.getElem?_cons_succ] at he ⊢
    exact valsRel_getElem?_imm hvs he

private theorem valsRel_ptr_one {ρ : AMap} {a : Addr} {args' : List Val}
    (hv : ValsRel ρ [.ptr a] args') : ∃ b, ρ a = some b ∧ args' = [.ptr b] := by
  cases args' with
  | nil => exact hv.elim
  | cons v1 rest =>
    cases rest with
    | cons _ _ => exact hv.2.elim
    | nil =>
      obtain ⟨⟨b, hab, rfl⟩, _⟩ := hv
      exact ⟨b, hab, rfl⟩

private theorem valsRel_ptr_noPtr {ρ : AMap} {a : Addr} (tl : List Val) {args' : List Val}
    (hnp : NoPtr tl) (hv : ValsRel ρ (.ptr a :: tl) args') :
    ∃ b, ρ a = some b ∧ args' = .ptr b :: tl := by
  cases args' with
  | nil => exact hv.elim
  | cons v1 rest =>
    obtain ⟨⟨b, hab, rfl⟩, htl⟩ := hv
    exact ⟨b, hab, congrArg (Val.ptr b :: ·) (valsRel_noPtr hnp htl)⟩

private theorem valsRel_set_imm' {ρ : AMap} (n : Nat) :
    ∀ {xs ys : List Val} (j : Nat), ValsRel ρ xs ys →
      ValsRel ρ (xs.set j (.imm n)) (ys.set j (.imm n))
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, 0, ⟨_, hvs⟩ => ⟨rfl, hvs⟩
  | _ :: _, _ :: _, j + 1, ⟨hv, hvs⟩ => ⟨hv, valsRel_set_imm' n j hvs⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem arrayModel_extRename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf arrayModel m) := by
  intro fn args args' hR hO ρ Q hc H hv
  simp only [progOf] at hc ⊢
  rcases hc with ⟨hfn, cap, rfl, hQ⟩ | ⟨hfn, len, n, rfl, hQ⟩ |
    ⟨hfn, a, n, elems, rfl, hAll, hl, hQ⟩ | ⟨hfn, a, idx, rc, elems, v, pers, rfl, hl, he, hQ⟩ |
    ⟨hfn, a, idx, rc, elems, v, pers, rfl, hl, he, hQ⟩ | ⟨hfn, a, idx, n, elems, old, rfl, hl, he, hQ⟩ |
    ⟨hfn, a, idx, n, elems, old, rfl, hAll, hl, he, hQ⟩ | ⟨hfn, a, rc, elems, pers, rfl, hl, hb, hQ⟩ |
    ⟨hfn, a, rc, elems, pers, rfl, hl, hb, hQ⟩
  · have hargs : args' = [.imm cap] := valsRel_noPtr (by simp [NoPtr]) hv
    have haR := freshArr_eq_alloc hR [] rfl
    obtain ⟨ρ', w, hO', haO, hext, hw, H'⟩ :=
      heapAlloc_rel' H (objs := []) (objs' := []) trivial haR
    rw [freshArr_eq_alloc hO [] rfl] at haO
    injection haO with hPair; cases hPair
    exact Or.inl ⟨hfn, cap, hargs, ρ', hext, .ptr hR.nextAddr, freshArr hR [], hQ, hw, H'⟩
  · have hargs : args' = [.imm len, .imm n] := valsRel_noPtr (by simp [NoPtr]) hv
    have hAll := allImm_replicate len n
    have haR := freshArr_eq_alloc hR (List.replicate len (.imm n)) (allImm_wellFormed hR hAll)
    obtain ⟨ρ', w, hO', haO, hext, hw, H'⟩ :=
      heapAlloc_rel' H (objs := List.replicate len (.imm n))
        (objs' := List.replicate len (.imm n)) (valsRel_allImm_refl ρ hAll) haR
    rw [freshArr_eq_alloc hO (List.replicate len (.imm n)) (allImm_wellFormed hO hAll)] at haO
    injection haO with hPair; cases hPair
    exact Or.inr (Or.inl ⟨hfn, len, n, hargs, ρ', hext, .ptr hR.nextAddr, _, hQ, hw, H'⟩)
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.imm n] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := lookup_rel H hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    have heq : objs' = elems := valsRel_allImm_eq hAll hvs
    cases heq
    have hAll' : AllImm (elems ++ [.imm n]) := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hAll e h1
      · simp only [List.mem_singleton] at h2; exact ⟨n, h2⟩
    refine Or.inr (Or.inr (Or.inl ⟨hfn, b, n, elems, hargs, hAll, hl', ?_⟩))
    rintro vO hO' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨ρ, aext_refl ρ, .ptr a, _, hQ _ _ (Or.inl ⟨rfl, rfl⟩), ⟨b, hab, rfl⟩,
        heapRel_write H hab HeapObj.minRc_new ⟨rfl, rfl, rfl, valsRel_allImm_refl ρ hAll', rfl⟩⟩
    · have HE := heapRel_erase H hab
      have haR := freshArr_eq_alloc (hR.eraseCell a) (elems ++ [.imm n])
        (allImm_wellFormed (hR.eraseCell a) hAll')
      obtain ⟨ρ', w, hO1, haO, hext, hw, H'⟩ :=
        heapAlloc_rel' HE (objs := elems ++ [.imm n]) (objs' := elems ++ [.imm n])
          (valsRel_allImm_refl ρ hAll') haR
      rw [freshArr_eq_alloc (hO.eraseCell b) (elems ++ [Val.imm n])
        (allImm_wellFormed (hO.eraseCell b) hAll')] at haO
      injection haO with hPair; cases hPair
      exact ⟨ρ', hext, .ptr (hR.eraseCell a).nextAddr, _,
        hQ _ _ (Or.inr ⟨rfl, rfl⟩), hw, H'⟩
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.imm idx] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := lookup_rel H hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, b, idx, rc, objs', v, pers, hargs, hl',
      valsRel_getElem?_imm hvs he, ρ, aext_refl ρ, .imm v, hR, hQ, rfl, H⟩)))
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.word .usize idx] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := lookup_rel H hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, b, idx, rc, objs', v, pers, hargs, hl',
      valsRel_getElem?_imm hvs he, ρ, aext_refl ρ, .imm v, hR, hQ, rfl, H⟩))))
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.imm idx, .imm n] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := lookup_rel H hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, b, idx, n, objs', old, hargs, hl',
      valsRel_getElem?_imm hvs he, ρ, aext_refl ρ, .ptr a, _, hQ, ⟨b, hab, rfl⟩, ?_⟩)))))
    exact heapRel_write H hab HeapObj.minRc_new ⟨rfl, rfl, rfl, valsRel_set_imm' n idx hvs, rfl⟩
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.word .usize idx, .imm n] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := lookup_rel H hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    have heq : objs' = elems := valsRel_allImm_eq hAll hvs
    cases heq
    have hAll' : AllImm (elems.set idx.toNat (.imm n)) := fun e he' => by
      rcases List.mem_or_eq_of_mem_set he' with h1 | rfl
      · exact hAll e h1
      · exact ⟨n, rfl⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, b, idx, n, elems, old, hargs,
      hAll, hl', he, ρ, aext_refl ρ, .ptr a, _, hQ, ⟨b, hab, rfl⟩, ?_⟩))))))
    exact heapRel_write H hab HeapObj.minRc_new ⟨rfl, rfl, rfl, valsRel_allImm_refl ρ hAll', rfl⟩
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_one hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := lookup_rel H hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    have hlen : objs'.length = elems.length := valsRel_length hvs
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hfn, b, rc, objs', pers, hargs, hl', hlen.symm ▸ hb, ρ, aext_refl ρ,
        .word .usize (BitVec.ofNat 64 objs'.length), hR, by rw [hlen]; exact hQ, rfl, H⟩)))))))
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_one hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := lookup_rel H hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    have hlen : objs'.length = elems.length := valsRel_length hvs
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hfn, b, rc, objs', pers, hargs, hl', hlen.symm ▸ hb, ρ, aext_refl ρ,
        .imm objs'.length, hR, by rw [hlen]; exact hQ, rfl, H⟩)))))))

theorem arrayModel_dead (m : Module) : ExtDead (progOf arrayModel m) := by
  intro fn args args' hR hO ρ Q hc H hv
  simp only [progOf] at hc ⊢
  rcases hc with ⟨hfn, cap, rfl, hQ⟩ | ⟨hfn, len, n, rfl, hQ⟩ |
    ⟨hfn, a, n, elems, rfl, hAll, hl, hQ⟩ | ⟨hfn, a, idx, rc, elems, v, pers, rfl, hl, he, hQ⟩ |
    ⟨hfn, a, idx, rc, elems, v, pers, rfl, hl, he, hQ⟩ | ⟨hfn, a, idx, n, elems, old, rfl, hl, he, hQ⟩ |
    ⟨hfn, a, idx, n, elems, old, rfl, hAll, hl, he, hQ⟩ | ⟨hfn, a, rc, elems, pers, rfl, hl, hb, hQ⟩ |
    ⟨hfn, a, rc, elems, pers, rfl, hl, hb, hQ⟩
  · have hargs : args' = [.imm cap] := valsRel_noPtr (by simp [NoPtr]) hv
    have haR := freshArr_eq_alloc hR [] rfl
    obtain ⟨ρ', w, hO', haO, hext, hw, H'⟩ :=
      heapAlloc_drel H (objs := []) (objs' := []) trivial haR
    rw [freshArr_eq_alloc hO [] rfl] at haO
    injection haO with hPair; cases hPair
    exact Or.inl ⟨hfn, cap, hargs, ρ', hext, .ptr hR.nextAddr, freshArr hR [], hQ, hw, H'⟩
  · have hargs : args' = [.imm len, .imm n] := valsRel_noPtr (by simp [NoPtr]) hv
    have hAll := allImm_replicate len n
    have haR := freshArr_eq_alloc hR (List.replicate len (.imm n)) (allImm_wellFormed hR hAll)
    obtain ⟨ρ', w, hO', haO, hext, hw, H'⟩ :=
      heapAlloc_drel H (objs := List.replicate len (.imm n))
        (objs' := List.replicate len (.imm n)) (valsRel_allImm_refl ρ hAll) haR
    rw [freshArr_eq_alloc hO (List.replicate len (.imm n)) (allImm_wellFormed hO hAll)] at haO
    injection haO with hPair; cases hPair
    exact Or.inr (Or.inl ⟨hfn, len, n, hargs, ρ', hext, .ptr hR.nextAddr, _, hQ, hw, H'⟩)
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.imm n] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := H.look a b _ hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    have heq : objs' = elems := valsRel_allImm_eq hAll hvs
    cases heq
    have hAll' : AllImm (elems ++ [.imm n]) := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hAll e h1
      · simp only [List.mem_singleton] at h2; exact ⟨n, h2⟩
    refine Or.inr (Or.inr (Or.inl ⟨hfn, b, n, elems, hargs, hAll, hl', ?_⟩))
    rintro vO hO' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨ρ, aext_refl ρ, .ptr a, _, hQ _ _ (Or.inl ⟨rfl, rfl⟩), ⟨b, hab, rfl⟩,
        drel_write H hab (H.owns hab (by simp [Heap.isLive, hl])) HeapObj.minRc_new
          ⟨rfl, rfl, rfl, valsRel_allImm_refl ρ hAll', rfl⟩⟩
    · have HE := drel_erase H hab (by simp [Heap.isLive, hl])
      have haR := freshArr_eq_alloc (hR.eraseCell a) (elems ++ [.imm n])
        (allImm_wellFormed (hR.eraseCell a) hAll')
      obtain ⟨ρ', w, hO1, haO, hext, hw, H'⟩ :=
        heapAlloc_drel HE (objs := elems ++ [.imm n]) (objs' := elems ++ [.imm n])
          (valsRel_allImm_refl ρ hAll') haR
      rw [freshArr_eq_alloc (hO.eraseCell b) (elems ++ [Val.imm n])
        (allImm_wellFormed (hO.eraseCell b) hAll')] at haO
      injection haO with hPair; cases hPair
      exact ⟨ρ', hext, .ptr (hR.eraseCell a).nextAddr, _,
        hQ _ _ (Or.inr ⟨rfl, rfl⟩), hw, H'⟩
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.imm idx] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := H.look a b _ hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, b, idx, rc, objs', v, pers, hargs, hl',
      valsRel_getElem?_imm hvs he, ρ, aext_refl ρ, .imm v, hR, hQ, rfl, H⟩)))
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.word .usize idx] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := H.look a b _ hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, b, idx, rc, objs', v, pers, hargs, hl',
      valsRel_getElem?_imm hvs he, ρ, aext_refl ρ, .imm v, hR, hQ, rfl, H⟩))))
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.imm idx, .imm n] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := H.look a b _ hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, b, idx, n, objs', old, hargs, hl',
      valsRel_getElem?_imm hvs he, ρ, aext_refl ρ, .ptr a, _, hQ, ⟨b, hab, rfl⟩, ?_⟩)))))
    exact drel_write H hab (H.owns hab (by simp [Heap.isLive, hl])) HeapObj.minRc_new
      ⟨rfl, rfl, rfl, valsRel_set_imm' n idx hvs, rfl⟩
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_noPtr [.word .usize idx, .imm n] (by simp [NoPtr]) hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := H.look a b _ hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    have heq : objs' = elems := valsRel_allImm_eq hAll hvs
    cases heq
    have hAll' : AllImm (elems.set idx.toNat (.imm n)) := fun e he' => by
      rcases List.mem_or_eq_of_mem_set he' with h1 | rfl
      · exact hAll e h1
      · exact ⟨n, rfl⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, b, idx, n, elems, old, hargs,
      hAll, hl', he, ρ, aext_refl ρ, .ptr a, _, hQ, ⟨b, hab, rfl⟩, ?_⟩))))))
    exact drel_write H hab (H.owns hab (by simp [Heap.isLive, hl])) HeapObj.minRc_new
      ⟨rfl, rfl, rfl, valsRel_allImm_refl ρ hAll', rfl⟩
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_one hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := H.look a b _ hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    have hlen : objs'.length = elems.length := valsRel_length hvs
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hfn, b, rc, objs', pers, hargs, hl', hlen.symm ▸ hb, ρ, aext_refl ρ,
        .word .usize (BitVec.ofNat 64 objs'.length), hR, by rw [hlen]; exact hQ, rfl, H⟩)))))))
  · obtain ⟨b, hab, hargs⟩ := valsRel_ptr_one hv
    obtain ⟨⟨rc', tg', objs', fs', pers'⟩, hl', hr⟩ := H.look a b _ hab hl
    simp only [ObjRel] at hr
    obtain ⟨hrc, htg, hfs, hvs, hpers⟩ := hr
    cases hrc; cases htg; cases hfs; cases hpers
    have hlen : objs'.length = elems.length := valsRel_length hvs
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hfn, b, rc, objs', pers, hargs, hl', hlen.symm ▸ hb, ρ, aext_refl ρ,
        .imm objs'.length, hR, by rw [hlen]; exact hQ, rfl, H⟩)))))))

end LeanNative.Proofs.Passes.ArrayShim
