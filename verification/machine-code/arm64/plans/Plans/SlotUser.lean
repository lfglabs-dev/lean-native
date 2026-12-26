import Entry.User
import Plans.EmitTask
import Plans.Moved

/-!
# Lean array objects before and after a call

`ObjectCall` says what the registers and the memory must be at the call, for an `Array UInt32`, and `ObjectAnswer` what they are after it.
The arguments are two Lean array objects: the code reads the slots of the first one and writes the size, the capacity and the slots of the
second one. `emit_correct` in `EmitUser.lean` goes from the one to the other.

**Where the proof stops.** That theorem begins at the call instruction and ends at the instruction after it. Outside it, and
so for the runtime or a caller to guarantee:

* `ObjectCall`: that the slots lie 24 bytes behind the start of the object, 8 bytes each, little-endian, a number `v` as
  `2 * v + 1`. This is how the runtime of Lean stores an `Array UInt32` on a 64-bit machine; the theorem does not prove that.
* The allocation of the second object, with room for as many slots as the first one has, and its header (the first 8 bytes).
* Reference counts: that nobody writes to the slots of the first object or frees it during the call.
* The feature word: it must be `AT_HWCAP` of the auxiliary vector, and the kernel must report it right, so that
  `FeatureWordTrue` is true.
* What to do with status 0: the caller has to call the ordinary compiled function. That is the answer for 2^57 elements or more. x1 holds
  `8 * xs.size` as a number (`ObjectCall.size`), so the theorem covers sizes below 2^61 and says nothing about larger ones.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result)
open Loops (rd readLE_writeWords)

/-! ## The slots as bytes -/

/-- How Lean stores a `UInt32` in a slot of an array. -/
def slotOf (x : UInt32) : BitVec 64 := BitVec.ofNat 64 (2 * x.toNat + 1)

theorem slotOf_toNat (x : UInt32) : (slotOf x).toNat = 2 * x.toNat + 1 := small (by have := x.toNat_lt; omega)

/-- The bytes of the slots of `xs`. -/
def slotBytes (xs : Array UInt32) : ByteArray := writeWords (zeros (8 * xs.size)) 0 8 ((xs.toList.map slotOf).map BitVec.toNat)

theorem size_slots (xs : Array UInt32) : (slotBytes xs).size = 8 * xs.size := by rw [slotBytes, size_writeWords, size_zeros]

theorem read_slots (xs : Array UInt32) {i : Nat} (h : i < xs.size) : readLE (slotBytes xs) (8 * i) 8 = 2 * xs[i].toNat + 1 := by
  have := readLE_writeWords 8 ((xs.toList.map slotOf).map BitVec.toNat) (zeros (8 * xs.size)) 0 i (by simpa using h)
    (by simp [size_zeros])
  rw [Nat.zero_add] at this
  rw [slotBytes, this]
  simp only [List.getElem_map, Array.getElem_toList, slotOf_toNat]
  exact Nat.mod_eq_of_lt (by have := xs[i].toNat_lt; omega)

theorem word_slots (xs : Array UInt32) {i : Nat} (h : i < xs.size) : rd .i64 (slotBytes xs) i = slotOf xs[i] := by
  show BitVec.ofNat 64 (readLE (slotBytes xs) (i * 8) 8) = _
  rw [Nat.mul_comm, read_slots xs h]; rfl

theorem slotOf_num (x : UInt32) : (slotOf x >>> 1).setWidth 32 = x.toBitVec := by
  have hx := x.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, slotOf_toNat, Nat.shiftRight_eq_div_pow]
  show (2 * x.toNat + 1) / 2 ^ 1 % 2 ^ 32 = x.toNat
  omega

theorem holds_slots {m : LeanNative.Loop.Mach.FlatMem} {p : BitVec 64} {xs : Array UInt32}
    (h : ∀ i (hi : i < xs.size), rdN m (p + BitVec.ofNat 64 (8 * i)) 8 = 2 * xs[i].toNat + 1) :
    LeanNative.Loop.Mach.Holds m p (slotBytes xs) := by
  intro j hj
  rw [size_slots] at hj
  have hi : j / 8 < xs.size := by omega
  have := holds_of_read 8 _ _ ((h _ hi).trans (read_slots xs hi).symm) (j % 8) (by omega)
  rwa [LeanNative.Loop.Mach.add_ofNat, show 8 * (j / 8) + j % 8 = j by omega] at this

/-! ## The call -/

/-- **A Lean array object at `p`, without its header**: the size, the capacity `cap`, and the slots. -/
structure ArrayAt (m : LeanNative.Loop.Mach.FlatMem) (p : BitVec 64) (cap : Nat) (ys : Array UInt32) : Prop where
  size : rdN m (p + BitVec.ofNat 64 8) 8 = ys.size
  capacity : rdN m (p + BitVec.ofNat 64 16) 8 = cap
  slots : ∀ i (hi : i < ys.size), rdN m (p + BitVec.ofNat 64 (24 + 8 * i)) 8 = 2 * ys[i].toNat + 1

/-- The bytes of the second object that the code may write: all but the header, with one slot for each element of the input. -/
def ObjectSpace (xs : Array UInt32) (s : St) (a : BitVec 64) : Prop :=
  ∃ i, i < 16 + 8 * xs.size ∧ a = s.regs.regs 2#5 + BitVec.ofNat 64 (8 + i)

/-- What the caller must do, in terms of registers and memory only: x0 is the address of the array, x1 the size of its slots in
bytes, x2 the address of the second object, x4 the feature word. (x3, the size of what may be written, is not read.) Memory
matters only for arrays that the guard lets through. -/
structure ObjectCall (cpu : Cpu) (xs : Array UInt32) (s : St) : Prop where
  running : s.status = .Running
  size : (s.regs.regs 1#5).toNat = 8 * xs.size
  feature : FeatureWordTrue cpu (s.regs.regs 4#5)
  slots : xs.size < 2 ^ 57 → ∀ i (h : i < xs.size),
    rdN s.mem.read8 (s.regs.regs 0#5 + BitVec.ofNat 64 (24 + 8 * i)) 8 = 2 * xs[i].toNat + 1
  readable : xs.size < 2 ^ 57 → ∀ i, i < 8 * xs.size →
    (s.mem.perm (s.regs.regs 0#5 + BitVec.ofNat 64 (24 + i))).r = true ∧
      ¬ ObjectSpace xs s (s.regs.regs 0#5 + BitVec.ofNat 64 (24 + i))
  buffer : xs.size < 2 ^ 57 → ∀ a, ObjectSpace xs s a →
    (s.mem.perm a).r = true ∧ (s.mem.perm a).w = true ∧ (s.mem.perm a).x = false

/-- From the objects to what the entry reads and writes. -/
def objectMoves : Moves := [(0, 24), (2, 8)]

theorem moved_reg (s : St) : (moved objectMoves s).regs.regs 0#5 = s.regs.regs 0#5 + BitVec.ofNat 64 24 ∧
    (moved objectMoves s).regs.regs 1#5 = s.regs.regs 1#5 ∧
    (moved objectMoves s).regs.regs 2#5 = s.regs.regs 2#5 + BitVec.ofNat 64 8 ∧
    (moved objectMoves s).regs.regs 4#5 = s.regs.regs 4#5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [objectMoves, moved, x, CpuState.writeReg64, CpuState.readReg64, CpuState.advancePC, RegFile.write, RegFile.read]

variable {c : Term 32 .cond} {g : Term 32 .word} {cpu : Cpu} {xs : Array UInt32} {s u : St}

theorem boxedGuard_slots (h : 8 * xs.size < 2 ^ 64) : boxedGuard.holds [.bytes (slotBytes xs)] = decide (xs.size < 2 ^ 57) := by
  show ((BitVec.ofNat 64 (slotBytes xs).size).ult 0x1000000000000000#64 && true) = _
  rw [Bool.and_true, BitVec.ult, size_slots, small h, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  show 8 * xs.size < 1152921504606846976 ↔ _
  omega

theorem space_iff {a : BitVec 64} :
    Buffer (emitTask c g) [.bytes (slotBytes xs)] (moved objectMoves s) a ↔ ObjectSpace xs s a := by
  have hz : (emitTask c g).size [.bytes (slotBytes xs)] = 16 + 8 * xs.size := by
    show 16 + 8 * ((slotBytes xs).size / 8) = _
    rw [size_slots, Nat.mul_div_cancel_left _ (by decide)]
  have hb : ∀ i, (emitTask c g).buffer (moved objectMoves s) + BitVec.ofNat 64 i = s.regs.regs 2#5 + BitVec.ofNat 64 (8 + i) :=
    fun i => (congrArg (· + BitVec.ofNat 64 i) (moved_reg s).2.2.1).trans (LeanNative.Loop.Mach.add_ofNat ..)
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨i, hz ▸ hi, e.trans (hb i)⟩
  · rintro ⟨i, hi, e⟩; exact ⟨i, hz.symm ▸ hi, e.trans (hb i).symm⟩

theorem ObjectCall.called (h : ObjectCall cpu xs s) :
    Called cpu (emitTask c g) [.bytes (slotBytes xs)] (moved objectMoves s) := by
  have h64 : 8 * xs.size < 2 ^ 64 := h.size ▸ (s.regs.regs 1#5).isLt
  obtain ⟨r0, r1, r2, r4⟩ := moved_reg s
  obtain ⟨fm, fr, -⟩ := moved_facts objectMoves s
  have hs : (emitTask c g).guard.holds [.bytes (slotBytes xs)] = true → xs.size < 2 ^ 57 := fun k =>
    of_decide_eq_true ((boxedGuard_slots h64).symm.trans k)
  refine ⟨fr.trans h.running, .bytes ((congrArg BitVec.toNat r1).trans (h.size.trans (size_slots xs).symm)) .nil,
    by show FeatureWordTrue cpu ((moved objectMoves s).regs.regs 4#5); rw [r4]; exact h.feature, fun k => ?_, fun k a ha => ?_⟩
  · have e0 : ArmLower.rg (moved objectMoves s) 0 = s.regs.regs 0#5 + BitVec.ofNat 64 24 := r0
    rw [fm]
    refine .bytes ?_ (holds_slots fun i hi => ?_) (fun i hi => ?_) .nil
    · apply BitVec.eq_of_toNat_eq
      rw [size_slots, small h64]; exact (congrArg BitVec.toNat r1).trans h.size
    · rw [e0, LeanNative.Loop.Mach.add_ofNat]; exact h.slots (hs k) i hi
    · rw [e0, LeanNative.Loop.Mach.add_ofNat]
      have := h.readable (hs k) i (size_slots xs ▸ hi)
      exact ⟨this.1, fun hb => this.2 (space_iff.1 hb)⟩
  · rw [fm]; exact h.buffer (hs k) a (space_iff.1 ha)

/-! ## The answer -/

/-- After the return to `ret`: either status 1 and the second object is the array `ys`, with room for as many elements as `xs`
has, or status 0. For a call as in `ObjectCall`, status 0 means a size from 2^57 up to, but not including, 2^61. No other byte of
memory has changed, and the registers are as the procedure call standard says. -/
structure ObjectAnswer (xs ys : Array UInt32) (s : St) (ret : BitVec 64) (u : St) : Prop where
  running : u.status = .Running
  pc : u.pc = ret
  status : u.regs.regs 1#5 = if xs.size < 2 ^ 57 then 1 else 0
  pointer : u.regs.regs 0#5 = if xs.size < 2 ^ 57 then s.regs.regs 2#5 + 8#64 else 0
  result : xs.size < 2 ^ 57 → ArrayAt u.mem.read8 (s.regs.regs 2#5) xs.size ys
  memory : ∀ a, u.mem.perm a = s.mem.perm a ∧
    (¬ (xs.size < 2 ^ 57 ∧ ObjectSpace xs s a) → u.mem.cells a = s.mem.cells a)
  sp : u.sp = s.sp
  saved : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 29 → u.regs.regs r = s.regs.regs r
  savedD : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat ≤ 15 →
    (u.vregs.regs r).setWidth 64 = (s.vregs.regs r).setWidth 64

end Entry
