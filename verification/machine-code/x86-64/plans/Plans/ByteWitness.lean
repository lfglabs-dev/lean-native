import Plans.Witness
import Plans.ByteProgram

/-!
# `ComputesWord` is neither empty nor true of everything

On one concrete call, the tail `jmp` of `hashProgram`, with a `ByteArray` object that holds "Lean":

* `bytes_premises`: every premise of `ComputesWord` is true of the constructed state, with a mask that obliges the code to answer;
* `hash_unique`, `hash_not`: these bytes compute no function that gives another word for "Lean", so not the same hash with the factor 31.
-/

namespace Entry

open X86 X86.User X86.User.Linux X86.Insn Kernels X86Lower
open LeanNative.Loop hiding St zeros
open LeanNative.Loop.Mach (rdN)
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

/-- "Lean". -/
def word4 : ByteArray := ⟨#[76, 101, 97, 110]⟩

/-- The object: a header with some count (here 7, so it is shared), the size 1 of an element and the tag 248, the length, the capacity, the bytes. -/
def word4Data : List Byte :=
  [7#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 0xf8#8] ++ [4#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++ [4#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
    [76#8, 101#8, 97#8, 110#8]

/-- The CPU at the `jmp`: the object at 0x2000, its length, the feature word; RSP is 0x3008. -/
def byteStart : Vec.Registers :=
  ⟨⟨regs 0x2000 4 allOnes 0 0, 0x4000b0, ⟨false, false, false, false, false, false, false⟩⟩, .ofFn fun _ => 0, .ofFn fun _ => 0⟩

def byteMemory (file : ByteArray) : Contents := .ofFn fun c =>
  if c / 4096 = 1024 then ((memoryOf file).byte c).toBitVec else if c / 4096 = 2 then word4Data.getD (c - 0x2000) 0#8 else tailStack c

variable {v₀ : View} {file : ByteArray} {stop : Nat}

theorem byte_agree {size : Nat} (lt : size ≤ 1024) :
    Agree (Used (0 + (tailReport stop).addr) size (0 + 0x4000b0)) (memoryOf file) footprint (view v₀) (byteMemory file) := by
  have used : ∀ a, Used (0 + (tailReport stop).addr) size (0 + 0x4000b0) a → a / 4096 = 1024 := by
    intro a h
    simp only [Used, tailReport] at h
    omega
  refine ⟨fun a h => by have := used a h; omega, fun a h _ _ => ?_, fun a c h => ?_, fun a a' c h h' => ?_⟩
  · have e := used a h
    exact ⟨a, lookup_eq.2 ⟨e, rfl⟩, by simp only [byteMemory, Table.get_ofFn, e, ite_true], e⟩
  · exact decide_eq_true (lookup_eq.1 h).1
  · exact (lookup_eq.1 h).2.symm.trans (lookup_eq.1 h').2

theorem byte_shown {i : Nat} (hi : i < 64) :
    X86Lower.flat (view v₀) (byteMemory file) (0x2000#64 + BitVec.ofNat 64 i) = word4Data.getD i 0#8 := by
  have e : (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i := by simp; omega
  have found : pageMap.space.lookup .read (0x2000#64 + BitVec.ofNat 64 i).toNat = some _ := lookup_eq.2 ⟨.inr (.inl (by omega)), rfl⟩
  show shown pageMap.space _ (0x2000#64 + BitVec.ofNat 64 i) = _
  simp only [shown, found, byteMemory, Table.get_ofFn, show (0x2000#64 + BitVec.ofNat 64 i).toNat / 4096 = 2 by omega, ite_true]
  rw [show (0x2000#64 + BitVec.ofNat 64 i).toNat - 0x2000 = i by omega]
  rfl

/-- The object is one, as Lean has it. -/
theorem byte_object : ByteObject (view v₀) (byteMemory file) 0x2000#64 word4 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [rdN_eq (m' := fun q => word4Data.getD (q.toNat - 0x2000) 0#8) 8 _ fun j hj => ?_]
    · decide +kernel
    · rw [LeanNative.Loop.Mach.add_ofNat, byte_shown (by omega)]
      exact congrArg (word4Data.getD · 0#8) (by simp; omega)
  · have hi : i < 4 := hi
    rw [byte_shown (by omega)]
    have all : ∀ i (h : i < word4.size), word4Data.getD (24 + i) 0#8 = word4[i].toBitVec := by decide +kernel
    exact all i hi

/-- **The caller can do its part.** -/
theorem byte_call : ByteCall host footprint (view v₀) false 0x5000 word4 byteStart (byteMemory file) := by
  refine byte_object.call ?_ all_true (fun i hi => ⟨?_, nofun⟩) (by decide) (by decide) nofun fun _ => ⟨by decide, ⟨fun i b hi => ?_⟩⟩
  · exact (show (4 : Nat) = _ from rfl).trans (byte_object (v₀ := v₀) (file := file)).length.symm
  · have hi : i < 4 := hi
    have e : (0x2000#64 + BitVec.ofNat 64 (24 + i)).toNat = 0x2000 + (24 + i) := by simp; omega
    exact ⟨by rw [show byteStart.int.gpr.get .rdi = 0x2000#64 from rfl]; omega, _, lookup_eq.2 ⟨.inr (.inl (by
      rw [show byteStart.int.gpr.get .rdi = 0x2000#64 from rfl]; omega)), rfl⟩, trivial⟩
  · have lt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    have e : (0x3008 + i) / 4096 = 3 := by omega
    refine ⟨0x3008 + i, lookup_eq.2 ⟨.inr (.inr e), rfl⟩, ?_, trivial⟩
    simp only [byteMemory, Table.get_ofFn, e, tailStack]
    rw [show 0x3008 + i - 0x3008 = i by omega]
    exact congrArg (·.getD 0#8) hi

theorem byte_served {mask : Nat} : Served mask byteStart := BitVec.allOnes_and

theorem hash_le : 0x168 ≤ hashProgram.size := by
  rw [← ByteArray.size_data, ← Array.length_toList]; decide +kernel

theorem hash_jmp : isCall (memoryOf hashProgram) (0 + 0x4000b0) = false := by decide +kernel

/-- **Every premise of `ComputesWord 168 hashNumber` holds together**: an accepted file, a load of it, a checked call, a valid machine, memory that
agrees, and the caller's part, with a feature word for which the code has to answer. -/
theorem bytes_premises : Image.check hashProgram tailName (bytesOf 168 hashNumber) [passName] [passObject] = .ok (tailReport 0x168) ∧
    (tailReport 0x168).view.machine = .x86_64 ∧ Image.Loaded 4096 hashProgram (tailReport 0x168).view 0 (memoryOf hashProgram) ∧
    0x4000b0 ∈ (tailReport 0x168).sites ∧ host.Valid .manual ∧ footprint.Valid ∧
    Agree (Used (0 + (tailReport 0x168).addr) 168 (0 + 0x4000b0)) (memoryOf hashProgram) footprint (view v₀) (byteMemory hashProgram) ∧
    byteStart.int.rip = Bits.ofNat 64 (0 + 0x4000b0) ∧
    ByteCall host footprint (view v₀) (isCall (memoryOf hashProgram) (0 + 0x4000b0)) 0x5000 word4 byteStart (byteMemory hashProgram) ∧
    Served 3 byteStart :=
  ⟨hash_program, rfl, tail_loaded hash_le (by decide), .head _, machines_valid.1, footprint_valid, byte_agree (by decide), rfl,
    by rw [hash_jmp]; exact byte_call, byte_served⟩

/-- What `ComputesWord` says of this call. -/
theorem hash_run {mask : Nat} {f : ByteArray → UInt32} (c : ComputesWord 168 hashNumber mask f) :
    Vec.Reaches host footprint (view v₀) (Came true (f word4) (view v₀) false 0x4000b0 0x5000 byteStart (byteMemory hashProgram))
      byteStart (byteMemory hashProgram) := by
  have r := c.2 hashProgram tailName [passName] [passObject] _ hash_program rfl 4096 0 _ (tail_loaded hash_le (by decide)) 0x4000b0 (.head _) host
    footprint (view v₀) _ (byte_agree (by decide)) byteStart 0x5000 word4 rfl (by rw [hash_jmp]; exact byte_call)
  rw [hash_jmp] at r
  exact r.trans fun _ _ d => .done (d.resolve_right fun n => n.1 byte_served)

/-- **Whatever function these bytes are said to compute, with whatever mask, it gives the hash of "Lean" for "Lean".** -/
theorem hash_unique {mask : Nat} {f : ByteArray → UInt32} (c : ComputesWord 168 hashNumber mask f) : f word4 = hashLower word4 := by
  obtain ⟨_, _, h1, h2⟩ := reaches_meet (hash_run (v₀ := someView) c) (hash_run (v₀ := someView) hash_computes) (fun _ _ s => tail_away s.rip)
    fun _ _ s => tail_away s.rip
  have e : ((f word4).toBitVec).setWidth 64 = ((hashLower word4).toBitVec).setWidth 64 := h1.result.symm.trans h2.result
  have := congrArg (BitVec.setWidth 32) e
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, BitVec.setWidth_eq] at this
  exact UInt32.toBitVec_inj.1 this

/-- The same hash with another factor. -/
def hashWrong (xs : ByteArray) : UInt32 :=
  xs.foldl (fun h b => h * 31 + (if 65 ≤ b ∧ b ≤ 90 then b.toUInt32 + 32 else b.toUInt32)) 5381

/-- **These bytes do not compute it**, whatever the mask. -/
theorem hash_not (mask : Nat) : ¬ ComputesWord 168 hashNumber mask hashWrong := fun c => absurd (hash_unique c) (by decide +kernel)

end Entry
