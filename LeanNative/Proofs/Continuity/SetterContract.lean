import LeanNative.Proofs.Ingest.IngestSimHeap
import LeanNative.Proofs.Passes.UnpackExt

/-!
# What `ObjSetterSpec` adds to `ShimAgreeOn`

Both speak of `lean_native_rt_ctor_set`. `ShimAgreeOn.oset`, a premise of the ingestion theorems, says that the call
works on an object that satisfies `ok` where `heapObjSet` does, and `heapObjSet` asks that a stored pointer is live and is
not the object itself. The theorems hold for every `ok`; the final theorems have `CtorObj`, and `ObjSetterSpec` too asks for
a constructor.

* For such values and an object that satisfies `ok`, `ObjSetterSpec` follows from `oset`, `ExternDet` and
  `ExternSerial` (`setter_of_oset`). No theorem about a build takes all three.
* For a pointer to an object that is gone, or to the object itself, it does not follow (`setter_adds`). `UnpackLoops`
  needs the first: a field that the old code never reads again may hold such a pointer when the object is built again.

`ObjDeleteSpec`, about `lean_native_rt_del_object`, adds nothing to these three: it follows from `ShimAgreeOn.del`, `ExternDet`
and `ExternSerial` (`delete_of_shims`). The theorems about a build do not take `ExternSerial`, and there it is a premise of
its own (`DeleteContract.delete_adds`).
-/

namespace LeanNative.Proofs.Continuity.SetterContract

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.UnpackLoops
open LeanNative.Semantics.Wave1Specs LeanNative.Proofs.Passes LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.UnpackExt

/-- **`ObjSetterSpec` for values that `heapObjSet` takes** follows from laws that are older than the stage. -/
theorem setter_of_oset {ok : HeapObj → Prop} {ext : ExtOracle} {m : Module} (S : ShimAgreeOn ok (progOf ext m))
    (D : ExternDet (progOf ext m)) (E : ExternSerial (progOf ext m)) (a : Addr) (w : BitVec 64) (v : Val) (h : Heap)
    (o : HeapObj) (Q : Val → Heap → Prop) (hl : h.lookup? a = some o) (ho : ok o) (hr : o.rc = 1)
    (hi : w.toNat < o.objs.length) (hn : o.objs.length < 256) (hv : isObjVal v = true)
    (hw : valWellFormed (h.eraseCell a) v = true) :
    ext setter [.ptr a, .word .i32 w, v] h Q ↔ Q .unit (h.writeCell a { o with objs := o.objs.set w.toNat v }) := by
  have hs : heapObjSet h a w.toNat v = some (h.writeCell a { o with objs := o.objs.set w.toNat v }) := by
    simp [heapObjSet, hl, hr, hi, hw]
  have hc : ScalarTy.i32.clamp (BitVec.ofNat 64 w.toNat) = w := by
    exact BitVec.eq_of_toNat_eq (UnpackState.clamp32_small (by omega))
  have k := fun Qm hq => S.oset h _ a w.toNat v Qm (by omega) hv (.of hl ho) hs hq
  rw [hc] at k
  refine ⟨fun hq => ?_, k Q⟩
  obtain ⟨u, h', h1, h2, h3⟩ := E _ _ _ _ (D _ _ _ _ _ hq (k (fun u h' => u = .unit ∧
    h' = h.writeCell a { o with objs := o.objs.set w.toNat v }) ⟨rfl, rfl⟩))
  rw [h2, h3] at h1; exact h1

/-- **`ObjDeleteSpec`** follows from laws that are older than the stage. -/
theorem delete_of_shims {ok : HeapObj → Prop} {ext : ExtOracle} {m : Module} (S : ShimAgreeOn ok (progOf ext m))
    (D : ExternDet (progOf ext m)) (E : ExternSerial (progOf ext m)) : ObjDeleteSpec ext := by
  intro a h o Q hl hp hq
  have hd : heapDelShallow h (.ptr a) = some (h.eraseCell a) := by simp [heapDelShallow, hl, hp]
  obtain ⟨u, h', h1, h2, h3⟩ := E _ _ _ _ (D _ _ _ _ _ hq (S.del h _ (.ptr a)
    (fun u h' => u = .unit ∧ h' = h.eraseCell a) hd ⟨rfl, rfl⟩))
  rw [h2, h3] at h1; exact h1

/-- `ext`, with a setter that stops when it gets a pointer to an object that is gone. -/
def shy (ext : ExtOracle) : ExtOracle := fun fn args h Q =>
  ext fn args h Q ∧ (fn = setter → ∀ a w v, args = [.ptr a, w, v] → valWellFormed (h.eraseCell a) v = true)

/-- **The older laws do not give `ObjSetterSpec`**: `shy ext` keeps each and breaks it. -/
theorem setter_adds {ok : HeapObj → Prop} {ext : ExtOracle} {m : Module} (S : ShimAgreeOn ok (progOf ext m))
    (D : ExternDet (progOf ext m)) (E : ExternSerial (progOf ext m)) :
    ShimAgreeOn ok (progOf (shy ext) m) ∧ ExternDet (progOf (shy ext) m) ∧ ExternSerial (progOf (shy ext) m) ∧
      ¬ ObjSetterSpec (shy ext) := by
  refine ⟨⟨S.ext, ?_, ?_, ?_, ?_, ?_⟩, fun fn args h Q1 Q2 h1 h2 => ⟨D fn args h Q1 Q2 h1.1 h2.1, h1.2⟩,
    fun fn args h Q hc => E fn args h Q hc.1, fun hs => ?_⟩
  · intro h h' a i v Qm hi hv hk hs hq
    refine ⟨S.oset h h' a i v Qm hi hv hk hs hq, fun _ a' w' v' he => ?_⟩
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at he
    obtain ⟨rfl, -, rfl⟩ := he
    unfold heapObjSet at hs
    split at hs
    · split at hs
      · split at hs
        · split at hs
          · assumption
          · cases hs
        · cases hs
      · cases hs
    · cases hs
  · intro h h' a o i j b Qm h1 h2 h3 h4 h5 hq
    exact ⟨S.uset h h' a o i j b Qm h1 h2 h3 h4 h5 hq, fun e => absurd e (by decide)⟩
  · intro ty shim sw s h h' a o i off b Qm h1 h2 h3 h4 h5 h6 h7 hq
    refine ⟨S.sset ty shim sw s h h' a o i off b Qm h1 h2 h3 h4 h5 h6 h7 hq, fun _ a' w' v' he => ?_⟩
    simp only [List.cons.injEq, and_true] at he
    rw [← he.2.2]; rfl
  · intro h h' a c Qm h1 h2 h3 hq
    exact ⟨S.setTag h h' a c Qm h1 h2 h3 hq, fun e => absurd e (by decide)⟩
  · intro h h' v Qm h1 hq
    exact ⟨S.del h h' v Qm h1 hq, fun e => absurd e (by decide)⟩
  · -- one live object, and a pointer to address 1, where nothing is
    have h := (hs 0 0 (.ptr 1) { cells := [(0, { rc := 1, tag := 0, objs := [.imm 0], scalars := [] })], nextAddr := 2 }
      { rc := 1, tag := 0, objs := [.imm 0], scalars := [] } (fun _ _ => True) rfl rfl (by decide) (by decide) (by decide)
      rfl).2 trivial
    exact absurd (h.2 rfl 0 _ _ rfl) (by decide)

end LeanNative.Proofs.Continuity.SetterContract
