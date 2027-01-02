import Entry.JoinedWitness
import Plans.ByteWitness
import Plans.Joined

/-!
# `Joined.lean` used, and its hypotheses met

* `emit_wrapper`: the wrapper computes `emit c g`, for every term for which `planOf` has a plan.
* `filter_joined`: `array_entry` on the call of `Entry/JoinedWitness.lean`, from the statement about the bytes of the filter.
* `word_met`: everything that `word_alone` asks for is true of one state, the tail `jmp` of `hashProgram` with the bytes of "Lean".
* `word_joined`: from there every execution gets back to the caller with the hash of these bytes in RAX and the same heap in memory.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower
open LeanNative.Loop.Mach (rdN FlatMem)
open LeanNative.IR (Addr)
open LeanNative.Semantics LeanNative.Replace
open Installed (Agree Used bits isCall slot)

/-! ## Arrays -/

/-- **A wrapper for every term of the class.** -/
theorem emit_wrapper {c : Term 32 .cond} {g : Term 32 .word} {p : Plan} (hp : planOf (.emit c g) = some p) {f f' : Found}
    {size bytes : Nat} (hc : check p f f' (bits (bytesOf size bytes)) = true) {cfg : UserConfig} {W : World} {file name : ByteArray}
    {allowed callers : List ByteArray} {rep : Image.Report} (q : InFile file name size bytes allowed callers rep) {P : ProgEnv} {w : ArrayWrapper}
    (here : P.decls.find? (·.name == w.name) = some (arrayWrapper w)) (others : Others P w W.Room (FeatureWordTrue cfg))
    (entry : ∀ args h Q, machineCall cfg W file (bytesOf size bytes) rep args h Q → P.extCall w.entry args h Q)
    (ordinary : Computes P w.ordinary w.owned (emit c g)) : Computes P w.name w.owned (emit c g) :=
  wrapper_computes (computes_array hp hc) emit_size_le q here others entry ordinary

theorem entry_code : bytesOf 518 filterNumber = entryCode := by decide +kernel

/-- The same call as `five_joined`, with the theorem that knows only the bytes. -/
theorem filter_joined {v₀ : View} {stack : Nat → Byte} {back : U64} {f : Array UInt32 → Array UInt32} (computes : ComputesArray 518 filterNumber 3 f)
    (small : (f five).size ≤ five.size) : Vec.Reaches host footprint (view v₀)
    (Back twoWorld (fun x h => (∃ r, r ≠ 0#64 ∧ x = .word .usize r) ∧ h.lookup? 1 = some (arrayCell 1 (f five)))
      footprint (view v₀) true 0x4000b8 back startArgs start (memory twoData stack)) start (memory twoData stack) := by
  obtain ⟨here, args, hold, feature⟩ := call_met (v₀ := v₀) (stack := stack) (back := back)
  have r := array_entry computes (file := program) (name := entryName) (allowed := [callerName]) (callers := [callerObject]) (rep := report)
    ⟨entry_code ▸ program_accepted, rfl⟩ (h := twoHeap) (src := 0) (out := 1) (rc := 1) (xs := five) (n' := sizeWord (8 * five.size))
    (Q := fun x h => (∃ r, r ≠ 0#64 ∧ x = .word .usize r) ∧ h.lookup? 1 = some (arrayCell 1 (f five)))
    small rfl rfl (by unfold ArrayFits SizeFits; decide) one_free.2 feature (fun no => absurd ⟨by decide, by decide +kernel⟩ no)
    (fun r hr => ⟨⟨r, hr, rfl⟩, by rw [lookup_write _ _ _ (arrayCell 1 _) (Nat.le_refl 1)]; rfl⟩)
    0 loaded 0x4000b8 footprint (view v₀) back start (memory twoData stack) (by rw [entry_code]; exact here) args hold
  rw [is_call] at r
  exact r

/-! ## Words -/

/-- A byte array as an object of the heap. -/
def byteCell (rc : Nat) (xs : ByteArray) : HeapObj :=
  { rc, tag := 248, objs := [], scalars := xs.data.toList.map fun b => (.i8, b.toBitVec.setWidth 64) }

theorem byteCell_inj {rc rc' : Nat} {xs ys : ByteArray} (e : byteCell rc xs = byteCell rc' ys) : xs = ys := by
  have e := congrArg HeapObj.scalars e
  have e := (List.map_inj_right fun x y hxy => ?_).1 e
  · exact ByteArray.ext (Array.toList_inj.1 e)
  · have := congrArg (BitVec.setWidth 8) (Prod.mk.inj hxy).2
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, BitVec.setWidth_eq] at this
    exact UInt8.toBitVec_inj.1 this

/-- A runtime that stores a byte array as Lean's does: the length at 8, the bytes from 24 on. It has no other kind of object but arrays. -/
def byteLayout : Layout where
  head _ _ _ := True
  head_same _ h := h
  other o p n m := ∃ rc xs, o = byteCell rc xs ∧ 24 + xs.size ≤ n ∧ rdN m (p + BitVec.ofNat 64 8) 8 = xs.size ∧
    ∀ i (hi : i < xs.size), m (p + BitVec.ofNat 64 (24 + i)) = xs[i].toBitVec
  other_same s := fun ⟨rc, xs, e, fit, size, all⟩ =>
    ⟨rc, xs, e, fit, (same_read 8 s (by omega)).symm.trans size, fun i hi => (s _ (by omega)).symm.trans (all i hi)⟩

theorem byteCell_other (rc : Nat) (xs : ByteArray) : ∀ rc' ys, byteCell rc xs ≠ arrayCell rc' ys :=
  fun _ _ e => absurd (congrArg HeapObj.tag e) (by simp [byteCell, arrayCell])

/-- `Stores` is true of this runtime, for every byte array and every reference count. -/
theorem byte_stores (rc : Nat) (xs : ByteArray) : Stores byteLayout (byteCell rc xs) xs := by
  intro p n m h
  obtain ⟨_, ys, e, fit, -, all⟩ := h.2 (byteCell_other rc xs)
  cases byteCell_inj e
  exact ⟨fit, all⟩

/-- One object at 0x2000. -/
def byteWorld : World := ⟨byteLayout, fun _ => 0x2000#64, fun _ => 64, fun _ => False⟩

/-- "Lean", with 7 references. -/
def byteHeap : Heap := ⟨[(0, byteCell 7 word4)], 1⟩

theorem byte_cells {c : Addr} {o : HeapObj} (h : byteHeap.lookup? c = some o) : c = 0 ∧ o = byteCell 7 word4 := by
  match c with
  | 0 => exact ⟨rfl, (Option.some.inj h).symm⟩
  | c + 1 =>
    have : byteHeap.lookup? (c + 1) = none := by simp [byteHeap, Heap.lookup?]
    rw [this] at h; cases h

variable {v₀ : View} {file : ByteArray}

theorem byte_holds : HeapHolds byteWorld byteHeap footprint (view v₀) 0x3008#64 (byteMemory file) where
  low c _ := by show 0x2000 + 64 ≤ 2 ^ 47; decide
  apart c d q l l' _ _ := by obtain ⟨_, l⟩ := l; obtain ⟨_, l'⟩ := l'; exact (byte_cells l).1.trans (byte_cells l').1.symm
  slotApart c q _ h := fun s => by have : q < 0x2000 + 64 := h.2; have : 0x3008 ≤ q := s.1; omega
  readable c q _ h := ⟨q, lookup_eq.2 ⟨.inr (.inl (by
    have h1 : 0x2000 ≤ q := h.1
    have h2 : q < 0x2000 + 64 := h.2
    omega)), rfl⟩, trivial⟩
  writable c q _ h _ := h.elim
  once q q' k _ _ l l' := (lookup_eq.1 l').2.symm.trans (lookup_eq.1 l).2
  object c o h := by
    obtain ⟨rfl, rfl⟩ := byte_cells h
    exact ⟨fun rc xs e => absurd e (byteCell_other _ _ rc xs),
      fun _ => ⟨7, word4, rfl, by decide, (byte_object (v₀ := v₀) (file := file)).length, (byte_object (v₀ := v₀) (file := file)).bytes⟩⟩

def wordArgs : List Val := [.ptr 0, sizeWord word4.size, .word .usize allOnes]

/-- **Everything that `word_alone` asks for is true of one state.** -/
theorem word_met : InFile hashProgram tailName 168 hashNumber [passName] [passObject] (tailReport 0x168) ∧
    byteHeap.lookup? 0 = some (byteCell 7 word4) ∧ Stores byteWorld.layout (byteCell 7 word4) word4 ∧ FeatureWordTrue host allOnes ∧
    allOnes &&& BitVec.ofNat 64 3 = BitVec.ofNat 64 3 ∧
    AtCall hashProgram (bytesOf 168 hashNumber) (tailReport 0x168) 0 (memoryOf hashProgram) 0x4000b0 footprint (view v₀) 0x5000 byteStart
      (byteMemory hashProgram) ∧
    byteWorld.Three wordArgs byteStart ∧
    HeapHolds byteWorld byteHeap footprint (view v₀) (slot (isCall (memoryOf hashProgram) (0 + 0x4000b0)) byteStart) (byteMemory hashProgram) := by
  have call := byte_call (v₀ := v₀) (file := hashProgram)
  refine ⟨⟨hash_program, rfl⟩, rfl, byte_stores _ _, all_true, BitVec.allOnes_and, ?_, ⟨_, _, _, rfl, rfl, rfl, rfl⟩, by rw [hash_jmp]; exact byte_holds⟩
  refine ⟨⟨4096, tail_loaded hash_le (by decide)⟩, .head _, by rw [size_bytesOf]; exact byte_agree (by decide), rfl, ?_, ?_, ?_, ?_⟩ <;> rw [hash_jmp]
  · exact call.slotLow
  · exact call.slotAligned
  · exact call.push
  · exact call.tail

/-- **The call on this heap**: the hash of "Lean" comes back in RAX, and the heap in memory is the same. -/
theorem word_joined : Vec.Reaches host footprint (view v₀)
    (fun b => Back byteWorld (fun x h => x = wordVal (hashLower word4) ∧ h = byteHeap) footprint (view v₀) false 0x4000b0 0x5000 wordArgs byteStart
      (byteMemory hashProgram) b) byteStart (byteMemory hashProgram) := by
  obtain ⟨p, hs, stores, feature, all, here, args, hold⟩ := word_met (v₀ := v₀)
  have r := word_alone hash_computes p (Q := fun x h => x = wordVal (hashLower word4) ∧ h = byteHeap) hs stores feature all ⟨rfl, rfl⟩
    0 _ _ footprint (view v₀) _ byteStart _ here args hold
  rw [hash_jmp] at r
  exact r

end Entry
