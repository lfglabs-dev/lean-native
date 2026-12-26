import Entry.Boxed
import LeanNative.Roadmap.Loop.CompactSlots

/-!
# A filter from the elements of one Lean array to those of another

`slotPlan p` keeps the elements of a Lean `Array UInt32` that pass the test `p`. Input and buffer have the same layout: 8 bytes
for an element. The buffer holds what is behind the header of the new array, as in `Entry.Boxed`: the number kept, the number
read as the capacity, then the kept words, `2 * x + 1` for the number `x`. `slotTask` says nothing about the words behind the last
element. `slot_fits` gives what `call_correct` needs.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result Holds)
open LeanNative.Loop.Compact (Pred SlotMiddle slotFrame slotK slotWordK slotArmK none_slotMiddle slotBlocks_middle
  slotFrame_exec keptWords keptWords_le)

/-- The kept slots of `b` as a filter from array to array leaves them at `o`: how many, how many the input has, the words. -/
structure Slotted (p : Pred) (b : ByteArray) (o : BitVec 64) (m : LeanNative.Loop.Mach.FlatMem) : Prop where
  size : rdN m o 8 = (keptWords p b (b.size / 8)).length
  capacity : rdN m (o + 8#64) 8 = b.size / 8
  slot : ∀ i, i < (keptWords p b (b.size / 8)).length →
    rdN m (o + BitVec.ofNat 64 (16 + 8 * i)) 8 = ((keptWords p b (b.size / 8)).getD i 0).toNat

/-- The guard of `boxedTask`, a buffer of 8 bytes for each slot and 16 more, and the contract for the kept slots. -/
def slotTask (p : Pred) : Task where
  params := [.bytes]
  guard := boxedGuard
  into := true
  size xs := 16 + 8 * ((inputBuf xs 0).size / 8)
  post xs o v m := v = o ∧ Slotted p (inputBuf xs 0) o m

variable {name : String} {p : Pred} {mid : Stmt} {b : ByteArray}

theorem slotK_size (hb : b.size < 2 ^ 60) : ((slotK name p mid).outSize [.bytes b]).toNat = 16 + 8 * (b.size / 8) := by
  show (16#64 + 8#64 * (BitVec.ofNat 64 b.size / 8#64)).toNat = _
  have h8 : (8#64).toNat = 8 := rfl
  have h16 : (16#64).toNat = 16 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, small (n := b.size) (by omega), h8, h16]
  omega

/-- A run stays in bounds, and the buffer is as `Slotted` says, whatever it held before. -/
theorem slotK_run (hm : SlotMiddle p mid) (hb : b.size < 2 ^ 60) {B : ByteArray}
    (hB : B.size = ((slotK name p mid).outSize [.bytes b]).toNat) :
    let t := (slotFrame p mid).exec (inputBuf [.bytes b]) { (slotK name p mid).start [.bytes b] with bufs := Bufs.put #[] 0 B }
    t.ok = true ∧ ∀ {o v : BitVec 64} {m : LeanNative.Loop.Mach.FlatMem},
      Result o v m (.buf (t.bufs.get 0)) → v = o ∧ Slotted p b o m := by
  let s : LeanNative.Loop.St := { (slotK name p mid).start [.bytes b] with bufs := Bufs.put #[] 0 B }
  have hz : (s.bufs.get 0).size = 16 + 8 * (b.size / 8) :=
    (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans (hB.trans (slotK_size hb))
  have h0 : LeanNative.Loop.E3.rg s 0 = b.size := small (n := b.size) (by omega)
  have ok : s.ok = true := by
    show (true && decide (((slotK name p mid).outSize [.bytes b]).toNat < 2 ^ 63)) = true
    rw [slotK_size hb, Bool.true_and, decide_eq_true_eq]; omega
  obtain ⟨h1, h2, h3, h4⟩ := slotFrame_exec hm (inp := inputBuf [.bytes b]) h0 rfl rfl hz hb ok
  change _ = BitVec.ofNat 64 (keptWords p b (b.size / 8)).length at h2
  change ∀ i, i < (keptWords p b (b.size / 8)).length → _ = (keptWords p b (b.size / 8)).getD i 0 at h4
  refine ⟨h1, fun {o v m} r => ?_⟩
  have r : v = o ∧ Holds m o (((slotFrame p mid).exec (inputBuf [.bytes b]) s).bufs.get 0) := r
  have size := (exec_size (inputBuf [.bytes b]) (slotFrame p mid) s 0).trans hz
  have len := keptWords_le p b (b.size / 8)
  -- word `i` of the buffer in memory
  have word : ∀ i x, i * 8 + 8 ≤ 16 + 8 * (b.size / 8) → x < 2 ^ 64 →
      rd .i64 (((slotFrame p mid).exec (inputBuf [.bytes b]) s).bufs.get 0) i = BitVec.ofNat 64 x →
      rdN m (o + BitVec.ofNat 64 (i * 8)) 8 = x := by
    intro i x hi hx e
    have e := (rd_toNat (by decide) _ i).symm.trans ((congrArg BitVec.toNat e).trans (small hx))
    exact (r.2.read 8 _ (by rw [size]; exact hi)).trans e
  refine ⟨r.1, ?_, word 1 _ (by omega) (by omega) h3, fun i hi => ?_⟩
  · have := word 0 _ (by omega) (by omega) h2
    rwa [Nat.zero_mul, show o + BitVec.ofNat 64 0 = o from BitVec.add_zero o] at this
  · have := word (2 + i) ((keptWords p b (b.size / 8)).getD i 0).toNat (by omega) (BitVec.isLt _)
      ((h4 i hi).trans (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm)
    rwa [show (2 + i) * 8 = 16 + 8 * i by omega] at this

theorem slotK_kernel (hm : SlotMiddle p mid) {c : Stmt}
    (hc : ∀ inp s, ((slotFrame p mid).exec inp s).ok = true → c.exec inp s = (slotFrame p mid).exec inp s) {f : Found}
    {is : Arm} (h : body { slotK name p mid with body := c } f true = some is) : Kernel (slotTask p) is :=
  body_any_kernel h rfl rfl fun ty hg => by
    obtain ⟨b, rfl, hb⟩ := boxed_array ty hg
    refine ⟨slotK_size (name := name) (p := p) (mid := mid) hb, fun B hB => ?_⟩
    have r := slotK_run (name := name) hm hb hB
    rw [← hc _ _ r.1] at r
    exact r

theorem slotWord_kernel {f : Found} {is : Arm} (h : body (slotWordK name p) f true = some is) : Kernel (slotTask p) is :=
  slotK_kernel (none_slotMiddle p) (fun _ _ _ => rfl) h

/-- The program for SVE, with copies of the body of its loop if it is small enough. -/
def slotSveK (name : String) (p : Pred) : K := (slotArmK name p).unroll 3

theorem slotSve_kernel {f : Found} {is : Arm} (h : body (slotSveK name p) f true = some is) : Kernel (slotTask p) is :=
  slotK_kernel (slotBlocks_middle p) (fun _ s => unroll_exec 3 _ s) h

/-! ## The entry -/

def slotPlan (name : String) (p : Pred) : Plan where
  name := name
  guard := boxedGuard
  base := slotWordK name p
  sve := some (slotSveK name p)
  keep _ := true

/-- **Accepted bytes fit the task.** -/
theorem slot_fits {f g : Found} {bytes : List (BitVec 8)} (h : check (slotPlan name p) f g bytes = true) :
    Meets (slotTask p) bytes := by
  unfold check at h
  split at h
  case h_2 => cases h
  rename_i bs sv hb
  simp only [Plan.bodies, slotPlan, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, h1, _, h2, hb⟩ := hb
  cases hb
  exact ⟨_, _, slotWord_kernel h1, fun is e => by cases e; exact slotSve_kernel h2, h⟩

end Entry
