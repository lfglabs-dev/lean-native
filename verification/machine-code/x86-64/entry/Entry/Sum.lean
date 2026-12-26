import Entry.SlotsProof
import X86Lower.Fast

/-!
# The rule for the array sum

`sumK` reads whole words only, and stays in bounds for every size: its guard is the empty list, the version for every CPU needs
no feature, and so its entry always runs. The fast version is the one of `compileFast`, and what it means is proved for every
kernel (`vectors_same`).
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower Programs

/-- **The vector versions of `compileFast` mean the same**, for every kernel. -/
theorem vectors_same (l n : Nat) (k : K) : (vectors l n k).params = k.params ∧ (vectors l n k).out = k.out ∧
    ∀ {xs}, k.inBounds xs = true → (vectors l n k).inBounds xs = true ∧ (vectors l n k).denote xs = k.denote xs := by
  unfold vectors
  split
  · refine ⟨?_, ?_, fun h => ⟨widenStore_inBounds l n k _ h, widenStore_denote l n k _ h⟩⟩ <;> (unfold widenStore; split <;> rfl)
  · refine ⟨?_, ?_, fun h => ⟨widen_inBounds l n k _ h, widen_denote l n k _⟩⟩ <;> (unfold widen; split <;> rfl)

/-- Two vectors of 8 lanes: the first choice of `compileFast` that compiles for `sumK`. -/
def sumFast : K := vectors 2 15 sumK

def sumPlan : Plan where
  name := "sum_u64"
  guard := []
  base := sumK
  fast := some (sumFast, [.sse2, .avx512f])

theorem load64_ok {b : ByteArray} {inp : Nat → ByteArray} {s : LeanNative.Loop.St} {x : Nat} {off : Exp .i64} {i : Nat} (h0 : inp 0 = b)
    (ho : off.eval s.vars = BitVec.ofNat 64 (8 * i)) (hi : i < b.size / 8) (hb : b.size < 2 ^ 64) (hk : s.ok = true) :
    ((Stmt.load .i64 x (.inp 0) off).exec inp s).ok = true := by
  show (s.ok && decide ((off.eval s.vars).toNat + 8 ≤ (inp 0).size)) = true
  rw [hk, h0, at_ ho (by omega), decide_eq_true (by omega)]; rfl

theorem shift3 (i : Nat) : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem sum_bounds {b : ByteArray} (hb : b.size < 2 ^ 64) : sumK.inBounds [.bytes b] = true := by
  let inp := inputBuf [.bytes b]
  let s : LeanNative.Loop.St := { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }
  let body : Stmt := .seq (.load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3))) (set 3 (v64 3 + v64 2))
  have h0 : inp 0 = b := rfl
  have hi : (lshr (v64 0) 3).eval s.vars = BitVec.ofNat 64 (0 + b.size / 8 * 1) := by
    show BitVec.ofNat 64 b.size >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  show ((Stmt.for_ 1 (c64 0) (lshr (v64 0) 3) (c64 1) body).exec inp s).ok = true
  rw [for_exec (l := 0) (n := b.size / 8) (d := 1) rfl hi rfl (by omega) (by omega) rfl]
  refine loop_inv (f := fun i t => body.exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 1) (fun _ t => t.ok = true)
    (b.size / 8) 0 s 0 rfl fun j t hj ht => ?_
  rw [show 0 + j * 1 = j by omega]
  have g : (t.setVar (.i64, 1) (BitVec.ofNat 64 j)).vars.get (.i64, 1) = BitVec.ofNat 64 j := get_setVar _ _ _
  refine load64_ok (x := 2) (i := j) (s := t.setVar (.i64, 1) (BitVec.ofNat 64 j)) h0 ?_ hj hb ht
  show (show BitVec 64 from (t.setVar (.i64, 1) (BitVec.ofNat 64 j)).vars.get (.i64, 1)) <<< 3 = _
  rw [g]; exact shift3 j

def sumRule : Rule where
  toPlan := sumPlan
  meets h _ := by
    obtain ⟨b, rfl, hb⟩ := typed_bytes h
    exact ⟨sum_bounds hb, rfl, nofun⟩
  same k fs hk := by
    have e := vectors_same 2 15 sumK
    simp only [sumPlan, Option.some.injEq, Prod.mk.injEq] at hk
    rw [← hk.1, sumFast]
    refine ⟨e.1, e.2.1, fun h _ => ?_⟩
    obtain ⟨b, rfl, hb⟩ := typed_bytes h
    exact ⟨(e.2.2 (sum_bounds hb)).1, (e.2.2 (sum_bounds hb)).2, nofun⟩

end Entry
