import LeanNative.Roadmap.Loop.WrapCompact
import LeanNative.Roadmap.Loop.CompactProof4

/-!
# A filter of packed numbers, for every kernel that does the work

`WrapCompact.lean` is about `compactK`. Here the wrapper gets any program `k` with `Filters p k`: on each input below
`2 ^ 60` bytes and each content of the buffer, `k` stays in bounds and leaves the image of the filtered array.
`frameK_filters` gives this for the programs of `CompactK4.lean`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.Loop.E3
open LeanNative.Loop.Walsh (slots size_slots)
open _root_.Walsh (val)
open LeanNative.LoopABI (Ptr Object)

/-- What the wrapper needs of a kernel. The first part is the implication from the guard of the wrapper to the bounds of
the kernel: the wrapper gives a buffer of this size, of any content. -/
structure Filters (p : Pred) (k : K) : Prop where
  params : k.params = [.bytes]
  size : k.out = .into (c 16 + c 8 * .bin .udiv (q 0) (c 4))
  inputs : k.body.inputsOnly = true
  run : ∀ a b : ByteArray, a.size < 2 ^ 60 → b.size = 16 + 8 * (a.size / 4) →
    (k.runOn [.bytes a] b).ok = true ∧ (k.runOn [.bytes a] b).used = 0 ∧
      ∀ i, i < 16 + (result p a).size * 8 → getB (k.denoteOn [.bytes a] b) i = getB (image (result p a) (a.size / 4)) i

theorem frameK_filters {p : Pred} {m : Stmt} (kn : String) (hm : Middle p m) (h1 : (frame p m).inputsOnly = true)
    (h2 : (frame p m).allocs = false) : Filters p (frameK kn p m) where
  params := rfl
  size := rfl
  inputs := h1
  run a b ha hb := by
    have s1 : rg ((frameK kn p m).startOn [.bytes a] b) 0 = a.size :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show a.size < 2 ^ 64 by omega))
    have s2 : ((frameK kn p m).startOn [.bytes a] b).bufs.get 0 = b := Bufs.get_put_same _ _ _
    have s3 : ((frameK kn p m).startOn [.bytes a] b).ok = true := decide_eq_true (show b.size < 2 ^ 63 by omega)
    obtain ⟨r1, r2, r3, r4⟩ := frame_exec hm (inp := inputBuf [.bytes a]) (s := (frameK kn p m).startOn [.bytes a] b)
      (n := a.size / 4) s1 rfl rfl (by rw [s2, hb]) ha s3
    refine ⟨r1, exec_used _ (frame p m) h2 _, fun i hi => getB_word ?_⟩
    have hs := result_size p a
    have hd : i / 8 < 2 + (result p a).size := by omega
    refine Eq.trans ?_ (rd_packW (w := .i64) (by decide) _ hd).symm
    show rd .i64 (((frame p m).exec (inputBuf [.bytes a]) ((frameK kn p m).startOn [.bytes a] b)).bufs.get 0) (i / 8) = _
    by_cases e0 : i / 8 = 0
    · rw [e0]; exact r2.trans (congrArg (BitVec.ofNat 64) hs.symm)
    by_cases e1 : i / 8 = 1
    · rw [e1]; exact r3
    obtain ⟨j, hj⟩ : ∃ j, i / 8 = 2 + j := ⟨i / 8 - 2, by omega⟩
    have hj' : j < (kept p a (a.size / 4)).length := by omega
    rw [hj, word_slot, result_val p a hj']
    exact r4 j hj'

/-- **The contract of the kernel.** -/
theorem Filters.fills {A : Allocator} {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {k : K} {p : Pred}
    (hk : Filters p k) (hc : k.check = true) (hM : Hosts M k) (a : ByteArray) (h1 : a.size < 2 ^ 60) :
    FillsCap A M gl k.name [.bytes] [.bytes a] (.buf (slots (result p a))) (a.size / 4) 0 := by
  intro st us q dst hm _ ha hr hl
  have hle : (result p a).size ≤ a.size / 4 := by rw [result_size]; exact kept_le p a _
  obtain ⟨F, m', g1, g2, g3, g4⟩ := lower_any_correct A k M hc hM st hm (by rw [hk.params]; exact ha) (by rw [hk.size]; rfl) hk.inputs (p := q)
    (z := 16 + 8 * (a.size / 4)) (fun i => i < 16 + (result p a).size * 8) (getB (image (result p a) (a.size / 4)))
    (fun _ => hl) (fun b hb => by
      obtain ⟨x1, x2, x3⟩ := hk.run a b h1 hb
      exact ⟨x1, by rw [x2]; exact hr, fun i _ hi => x3 i hi⟩)
  have H : Holds m' q.toNat (image (result p a) (a.size / 4)) := fun i hi => by
    rw [image, size_packW] at hi
    have hi : i < (2 + (result p a).size) * 8 := hi
    exact g3 i (by omega) (by omega)
  have hsz : (image (result p a) (a.size / 4)).size = (2 + (result p a).size) * 8 := size_packW _ _ _
  have w0 : readLE (image (result p a) (a.size / 4)) 0 8 = (result p a).size := by
    refine (rd_toNat (w := .i64) (by decide) _ 0).symm.trans ?_
    rw [image, rd_packW (by decide) _ (by omega)]
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega))
  have w1 : readLE (image (result p a) (a.size / 4)) 8 8 = a.size / 4 := by
    refine (rd_toNat (w := .i64) (by decide) _ 1).symm.trans ?_
    rw [image, rd_packW (by decide) _ (by omega)]
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega))
  refine ⟨m', slots (result p a), (result p a).size, rfl, size_slots _, hle, g1, g2, ?_, ?_, ?_, F, fun f hf => by
    have ht : k.out.ty = ptrTy := by rw [hk.size]; rfl
    exact ht ▸ g4 f hf dst⟩
  · exact (H.read (off := 0) (n := 8) (by omega)).trans (congrArg some w0)
  · exact (H.read (off := 8) (n := 8) (by omega)).trans (congrArg some w1)
  · intro i hi
    rw [size_slots] at hi
    rw [Nat.add_assoc, H (16 + i) (by omega), image_slot _ _ hi]

/-- **The guard is enough.** If the guard of the wrapper is true for the array `a`, then `k` stays in bounds on `a` and on
every buffer of the size that the wrapper makes. -/
theorem Filters.guarded {p : Pred} {k : K} (hk : Filters p k) (kn name old : String) (o : Bool) {a : ByteArray}
    (h : a.size < 2 ^ 64) (hit : (compactDesc kn name old o).hit [.bytes a] = true) :
    ((compactDesc kn name old o).size [.bytes a]).toNat = 8 * (a.size / 4) ∧
      ∀ b : ByteArray, b.size = 16 + ((compactDesc kn name old o).size [.bytes a]).toNat →
        (k.runOn [.bytes a] b).ok = true := by
  have hh : a.size < 2 ^ 60 := of_decide_eq_true ((compact_hit kn name old o h).symm.trans hit)
  have z := compact_size kn name old o hh
  exact ⟨z, fun b hb => (hk.run a b hh (by rw [hb, z])).1⟩

end LeanNative.Loop.Compact

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots size_slots)
open LeanNative.Loop.Compact

/-- **The function called `name` computes `f : ByteArray → Array UInt32`**, with the kernel `k`. As
`ComputesKept`. -/
def ComputesKeptBy (k : K) (f : ByteArray → Array UInt32) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (M : LLVMModule),
    (compactDesc k.name name old owned).placed k M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (q : Ptr) (a : ByteArray), Object st.mem q 1 a.size a →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [q] else []) ++ rest) →
    A.Room (allocCost (24 + 8 * (a.size / 4))) st.mem →
    (a.size < 2 ^ 60 → ∃ r c m', NewCap st.mem m' r 8 246 0 (f a).size c (slots (f a)) ∧
      Kept st.mem m' (if owned then [q] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ n, F ≤ n → ∀ dst, runCallWith M n st (some dst) .ccc ptrTy name [.ptr q] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr r))) ∧
    (¬ a.size < 2 ^ 60 → ∀ n dst,
      runCallWith M (n + 2) st (some dst) .ccc ptrTy name [.ptr q] A.oracle =
        runCallWith M (n + 1) st (some dst) .ccc ptrTy old [.ptr q] A.oracle)

theorem Compact.Filters.correct {p : Pred} {k : K} (hk : Filters p k) (hc : k.check = true) (name : String) :
    ComputesKeptBy k (result p) name := by
  intro A R old owned M hf st hm q a ho rest href hr
  have hrep : ObjRep st.mem (compactDesc k.name name old owned).params [.bytes a] [.ptr q] := .bytes owned a q ho .nil
  have hs := hrep.lt hm _ (List.mem_singleton.mpr rfl)
  have hown : ownedPtrs (compactDesc k.name name old owned).params [.ptr q] = if owned then [q] else [] := by
    cases owned <;> rfl
  have hit := compact_hit k.name name old owned hs
  obtain ⟨hL, hM⟩ := Desc.placed_links hf
  obtain ⟨h1, h2⟩ := wrap_does R hL st hm hrep (r := .buf (slots (result p a))) (need := 0)
    (fun hh => by
      have hh : a.size < 2 ^ 60 := of_decide_eq_true (hit.symm.trans hh)
      have z := compact_size k.name name old owned hh
      refine ⟨?_, ?_⟩
      · show FillsCap A M st.globals k.name _ _ _ (((compactDesc k.name name old owned).size [.bytes a]).toNat / 8) 0
        rw [z, Nat.mul_div_cancel_left _ (by decide)]
        exact hk.fills hc hM a hh
      · show _ < 2 ^ 63 ∧ _ % 8 = 0
        rw [z]; omega)
    (rest := rest) (by rw [hown]; exact href) (fun hh => by
      have hh : a.size < 2 ^ 60 := of_decide_eq_true (hit.symm.trans hh)
      show A.Room (0 + allocCost (24 + ((compactDesc k.name name old owned).size [.bytes a]).toNat)) _
      rw [compact_size k.name name old owned hh, Nat.zero_add]; exact hr)
  constructor
  · intro h
    obtain ⟨v, m', g, h3⟩ := h1 (hit.trans (decide_eq_true h))
    obtain ⟨r, b, c, e, rfl, g⟩ : ∃ r b c, Res.buf (slots (result p a)) = .buf b ∧ v = .ptr r ∧
      NewCap st.mem m' r 8 246 0 (b.size / 8) c b := g
    obtain rfl := Res.buf.inj e
    rw [size_slots, Nat.mul_div_cancel _ (by decide)] at g
    rw [hown] at h3
    exact ⟨r, c, m', g, h3⟩
  · intro h
    exact h2 (hit.trans (decide_eq_false h))

/-! ## The two programs -/

namespace Compact

/-- Both programs do the work, for each test and each name. -/
theorem word_filters (p : Pred) (kn : String) (h1 : (compactWordK kn p).body.inputsOnly = true)
    (h2 : (compactWordK kn p).body.allocs = false) : Filters p (compactWordK kn p) :=
  frameK_filters kn (none_middle p) h1 h2

theorem arm_filters (p : Pred) (kn : String) (h1 : (compactArmK kn p).body.inputsOnly = true)
    (h2 : (compactArmK kn p).body.allocs = false) : Filters p (compactArmK kn p) :=
  frameK_filters kn (blocks4_middle p) h1 h2

end Compact

/-- `ComputesKeptBy`, for the program in blocks of four numbers. -/
def ComputesKeptArm (p : Pred) (kn : String) : (ByteArray → Array UInt32) → String → Prop :=
  ComputesKeptBy (compactArmK kn p)

/-- As `user_compact`, for the program in blocks of four numbers. The premises but `h` are evaluated. -/
theorem user_compact_arm (p : Pred) (kn : String) (hg : p.good = true) (hc : (compactArmK kn p).check = true)
    (h1 : (compactArmK kn p).body.inputsOnly = true) (h2 : (compactArmK kn p).body.allocs = false)
    (f : ByteArray → Array UInt32) (h : f = Compact.filter p.keep) (name : String) :
    ComputesKeptArm p kn f name := by
  obtain rfl : f = result p := h.trans (funext fun b => (Compact.result_eq p hg b).symm)
  exact (arm_filters p kn h1 h2).correct hc name

end LeanNative.Loop

#print axioms LeanNative.Loop.user_compact_arm
#print axioms LeanNative.Loop.Compact.Filters.guarded
