import LeanNative.Roadmap.Loop.WrapCompact
import LeanNative.Roadmap.Loop.CompactPackedProof
import LeanNative.Roadmap.Loop.ParRound
import LeanNative.Rewrite.Packed

/-!
# The result of a packed filter is `pack` of the filtered array

`FiltersP p k` is `Filters p k` of `WrapCompactArm.lean` for a result with 4 bytes per number: on each input below
`2 ^ 60` bytes and each content of the buffer, `k` stays in bounds and leaves size, capacity and the bytes of
`Packed.pack (result p a)`. `pack` is the relation between an `Array UInt32` and its packed form in the rules of
`Rewrite/Packed.lean`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop
open LeanNative.Loop.E3
open LeanNative.Rules (Packed.pack Packed.pack_size Packed.pack_toList Packed.flat_get Packed.bytes4)
open _root_.Walsh (val)

/-- The first two words of a `ByteArray` object after its header: size and capacity. -/
def headP (size cap : Nat) : ByteArray :=
  packW .i64 2 fun i => show BitVec 64 from if i = 0 then BitVec.ofNat 64 size else BitVec.ofNat 64 cap

/-- The object `pack a` with room for `c` numbers, without its header. -/
def imageP (a : Array UInt32) (c : Nat) : ByteArray := headP (4 * a.size) (4 * c) ++ Packed.pack a

theorem size_headP (size cap : Nat) : (headP size cap).size = 16 := size_packW _ _ _

/-- A byte of a word of 4 bytes. -/
theorem getB_rd32 (b : ByteArray) (k : Nat) :
    (getB b k).toNat = (rd .i32 b (k / 4)).toNat / 256 ^ (k % 4) % 256 := by
  have h := readLE_digit b (k / 4 * 4) 4 _ (Nat.mod_lt k (by decide))
  rw [Nat.div_add_mod'] at h
  rw [rd_toNat (by decide)]; exact h.symm

theorem bytes4_get (x : UInt32) (j : Nat) (hj : j < 4) :
    ((Packed.bytes4 x)[j]?.getD 0).toNat = x.toNat / 256 ^ j % 256 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with e | e | e | e <;> subst e <;>
    simp [Packed.bytes4, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem getB_pack (a : Array UInt32) (k : Nat) (h : k < 4 * a.size) :
    (getB (Packed.pack a) k).toNat = (val a (k / 4)).toNat / 256 ^ (k % 4) % 256 := by
  have hi : k / 4 < a.toList.length := by rw [Array.length_toList]; omega
  have e := Packed.flat_get a.toList (k / 4) (k % 4) hi (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod, ← Packed.pack_toList, Array.getElem?_toList] at e
  rw [getB_eq, e, bytes4_get _ _ (Nat.mod_lt _ (by decide))]
  have v : val a (k / 4) = a.toList[k / 4] := by
    rw [val, ← Array.getElem?_toList, List.getElem?_eq_getElem hi]; rfl
  rw [v]; rfl

/-- What a caller needs of a kernel, for a buffer of this size and any content. -/
structure FiltersP (p : Pred) (k : K) : Prop where
  params : k.params = [.bytes]
  size : k.out = .into (c 16 + .bin .mul (.bin .udiv (q 0) (c 4)) (c 4))
  inputs : k.body.inputsOnly = true
  run : ∀ a b : ByteArray, a.size < 2 ^ 60 → b.size = 16 + 4 * (a.size / 4) →
    (k.runOn [.bytes a] b).ok = true ∧ (k.runOn [.bytes a] b).used = 0 ∧
      ∀ i, i < 16 + 4 * (result p a).size →
        getB (k.denoteOn [.bytes a] b) i = getB (imageP (result p a) (a.size / 4)) i

theorem framePK_filters {p : Pred} {m : Stmt} (kn : String) (hm : MiddleP p m) (h1 : (frameP p m).inputsOnly = true)
    (h2 : (frameP p m).allocs = false) : FiltersP p (framePK kn p m) where
  params := rfl
  size := rfl
  inputs := h1
  run a b ha hb := by
    have s1 : rg ((framePK kn p m).startOn [.bytes a] b) 0 = a.size :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show a.size < 2 ^ 64 by omega))
    have s2 : ((framePK kn p m).startOn [.bytes a] b).bufs.get 0 = b := Bufs.get_put_same _ _ _
    have s3 : ((framePK kn p m).startOn [.bytes a] b).ok = true := decide_eq_true (show b.size < 2 ^ 63 by omega)
    obtain ⟨r1, r2, r3, r4⟩ := frameP_exec hm (inp := inputBuf [.bytes a]) (s := (framePK kn p m).startOn [.bytes a] b)
      (n := a.size / 4) s1 rfl rfl (by rw [s2, hb]) ha s3
    refine ⟨r1, exec_used _ (frameP p m) h2 _, fun i hi => ?_⟩
    have hs := result_size p a
    show getB (((frameP p m).exec (inputBuf [.bytes a]) ((framePK kn p m).startOn [.bytes a] b)).bufs.get 0) i = _
    rw [imageP, getB_append, size_headP]
    split
    · refine getB_word (Eq.trans ?_ (rd_packW (w := .i64) (by decide) _ (show i / 8 < 2 by omega)).symm)
      rcases (by omega : i / 8 = 0 ∨ i / 8 = 1) with e | e <;> rw [e]
      · exact r2.trans (congrArg (fun n => BitVec.ofNat 64 (4 * n)) hs.symm)
      · exact r3
    · apply UInt8.toNat_inj.mp
      have hj : (i - 16) / 4 < (kept p a (a.size / 4)).length := by omega
      rw [getB_rd32, getB_pack _ _ (by omega), show i / 4 = 4 + (i - 16) / 4 by omega,
        show i % 4 = (i - 16) % 4 by omega]
      refine congrArg (fun v : BitVec 32 => v.toNat / 256 ^ ((i - 16) % 4) % 256) ?_
      exact (r4 _ hj).trans (result_val p a hj).symm

/-! ## The two programs -/

/-- Both programs do the work, for each test and each name. -/
theorem packedWord_filters (p : Pred) (kn : String) (h1 : (packedWordK kn p).body.inputsOnly = true)
    (h2 : (packedWordK kn p).body.allocs = false) : FiltersP p (packedWordK kn p) :=
  framePK_filters kn (none_middleP p) h1 h2

theorem packedArm_filters (p : Pred) (kn : String) (h1 : (packedArmK kn p).body.inputsOnly = true)
    (h2 : (packedArmK kn p).body.allocs = false) : FiltersP p (packedArmK kn p) :=
  framePK_filters kn (blocksP_middle p) h1 h2

end LeanNative.Loop.Compact

#print axioms LeanNative.Loop.Compact.packedArm_filters
#print axioms LeanNative.Loop.Compact.packedWord_filters
