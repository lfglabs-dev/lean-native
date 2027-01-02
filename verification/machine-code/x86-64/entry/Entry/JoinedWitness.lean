import Entry.Joined
import Entry.Witness

/-!
# The hypotheses of `Joined.lean` can be met

One world for all of it: the array 3, 5, 6, 7, 9 is in the memory of a loaded program, and there is room for a new array.
* `one_free`: the wrapper gets a new object, with room for the result.
* `call_met`: with this object, the machine is at the call instruction, the arguments are in its registers, the heap is in its memory,
  and the feature word is true. So `machineCall` speaks about at least this state, and its objects have 64 bytes each.
* `five_joined`: from there every execution gets back to the caller with a status other than 0 and the array 3, 6, 9 in memory.
* `joined_met`, `joined_result`: all hypotheses of `wrapper_on_machine` are proved for a program in this world, and it computes 3, 6, 9.

Only the state of the kernel is not written out: `v₀` is any one, with the page table and the memory of `Witness.lean` in it.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower
open LeanNative.Loop.Mach (rdN FlatMem)
open LeanNative.IR (Addr)
open LeanNative.IR.LNIR0 (Decl)
open LeanNative.Semantics LeanNative.Replace
open Installed (Agree Used isCall slot)

/-! ## A heap in memory -/

/-- The header of the runtime for an array: 4 bytes for the reference count, and the tag 246 in the last byte. There is no other kind
of object here. -/
def plainLayout : Layout where
  head rc p m := rdN m (p + BitVec.ofNat 64 0) 4 = rc ∧ rdN m (p + BitVec.ofNat 64 7) 1 = 246
  head_same s h := ⟨(same_read 4 s (by omega)).symm.trans h.1, (same_read 1 s (by omega)).symm.trans h.2⟩
  other _ _ _ _ := False
  other_same _ h := h

/-- 64 objects in page 2, with 64 bytes each and no byte in common. -/
def twoWorld : World := ⟨plainLayout, fun c => 0x2000#64 + BitVec.ofNat 64 (64 * c), fun _ => 64, fun c => c < 64⟩

/-- The array 3, 5, 6, 7, 9. -/
def oneHeap : Heap := ⟨[(0, arrayCell 1 five)], 1⟩

/-- The new object that the wrapper can get: nothing lives there, and the array has room in it. -/
theorem one_free : oneHeap.lookup? 1 = none ∧ twoWorld.Room 1 five.size := ⟨rfl, show 1 < 64 by decide, by decide⟩

/-- The heap at the call: the wrapper has the new array. -/
def twoHeap : Heap := oneHeap.writeCell 1 (arrayCell 1 #[])

/-- The bytes of a number, least first. -/
def word (n : Nat) : List Byte := (List.range 8).map fun i => BitVec.ofNat 8 (n / 256 ^ i)

def twoData : List Byte := word (1 + 246 * 2 ^ 56) ++ word 5 ++ word 5 ++ (five.toList.flatMap fun x => word (2 * x.toNat + 1)) ++
  word (1 + 246 * 2 ^ 56) ++ word 0 ++ word 5 ++ List.replicate 40 0xcc#8

theorem two_cells {c : Addr} {o : HeapObj} : twoHeap.lookup? c = some o →
    (c = 0 ∧ o = arrayCell 1 five) ∨ (c = 1 ∧ o = arrayCell 1 #[]) := by
  intro h
  match c with
  | 0 => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1 => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | c + 2 =>
    have : twoHeap.lookup? (c + 2) = none := by simp [twoHeap, oneHeap, Heap.writeCell, Heap.lookup?]
    rw [this] at h; cases h

theorem two_live {c : Addr} : Live twoHeap c → c = 0 ∨ c = 1 := by
  rintro ⟨o, h⟩
  exact (two_cells h).imp And.left And.left

theorem two_in {c q : Nat} : Live twoHeap c → twoWorld.In c q → 0x2000 + 64 * c ≤ q ∧ q < 0x2040 + 64 * c ∧ c ≤ 1 := by
  intro l
  rcases two_live l with rfl | rfl <;> exact fun h => ⟨h.1, h.2, by decide⟩

variable {v₀ : View} {stack : Nat → Byte} {a : Vec.Registers} {back : U64}

/-- What page 2 shows. -/
theorem shown_two {data : List Byte} {p : U64} {n : Nat} (low : 0x2000 ≤ p.toNat) (high : p.toNat + n ≤ 0x3000) :
    rdN (X86Lower.flat (view v₀) (memory data stack)) p n = rdN (fun q => data.getD (q.toNat - 0x2000) 0#8) p n := by
  refine rdN_eq n p fun i hi => ?_
  have e : (p + BitVec.ofNat 64 i : U64).toNat = p.toNat + i := at_offset (n := n) (by omega) hi
  have found : pageMap.space.lookup .read (p + BitVec.ofNat 64 i : U64).toNat = some _ := lookup_eq.2 ⟨.inr (.inl (by omega)), rfl⟩
  show shown pageMap.space _ (p + BitVec.ofNat 64 i) = _
  have found' : pageMap.space.lookup .read (BitVec.toNat (p + BitVec.ofNat 64 i)) = some _ := found
  simp only [shown, found', memory, Table.get_ofFn, show (p + BitVec.ofNat 64 i : U64).toNat / 4096 = 2 by omega, ite_true]
  rfl

theorem two_array {xs : Array UInt32} {p : U64} (few : xs.size ≤ 5) (low : 0x2000 ≤ p.toNat) (high : p.toNat + 64 ≤ 0x3000)
    (all : let m : FlatMem := fun q => twoData.getD (q.toNat - 0x2000) 0#8
      rdN m (p + BitVec.ofNat 64 0) 4 = 1 ∧ rdN m (p + BitVec.ofNat 64 7) 1 = 246 ∧ rdN m (p + BitVec.ofNat 64 8) 8 = xs.size ∧
        rdN m (p + BitVec.ofNat 64 16) 8 = 5 ∧
        ∀ i (hi : i < xs.size), rdN m (p + BitVec.ofNat 64 (24 + 8 * i)) 8 = 2 * xs[i].toNat + 1) :
    IsArray plainLayout 1 xs p 64 (X86Lower.flat (view v₀) (memory twoData stack)) := by
  have rd : ∀ o n, o + n ≤ 64 → 0 < n → rdN (X86Lower.flat (view v₀) (memory twoData stack)) (p + BitVec.ofNat 64 o) n =
      rdN (fun q => twoData.getD (q.toNat - 0x2000) 0#8) (p + BitVec.ofNat 64 o) n := fun o n h h0 => by
    have e : (p + BitVec.ofNat 64 o : U64).toNat = p.toNat + o := at_offset (n := 64) (by omega) (by omega)
    exact shown_two (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4, a5⟩ := all
  exact ⟨⟨(rd 0 4 (by omega) (by omega)).trans a1, (rd 7 1 (by omega) (by omega)).trans a2⟩, 5,
    ⟨(rd 8 8 (by omega) (by omega)).trans a3, (rd 16 8 (by omega) (by omega)).trans a4,
      fun i hi => (rd _ 8 (by omega) (by omega)).trans (a5 i hi)⟩, few, by omega⟩

/-- The heap of the two arrays is in memory; the return address goes to 0x3000. -/
theorem two_holds : HeapHolds twoWorld twoHeap footprint (view v₀) 0x3000#64 (memory twoData stack) where
  low c l := by rcases two_live l with rfl | rfl <;> decide
  apart c d q l l' h h' := by have := two_in l h; have := two_in l' h'; show @Eq Nat c d; omega
  slotApart c q l h := fun s => by have := two_in l h; have : 0x3000 ≤ q := s.1; omega
  readable c q l h := ⟨q, lookup_eq.2 ⟨.inr (.inl (by have := two_in l h; omega)), rfl⟩, trivial⟩
  writable c q l _ h := by
    have := two_in l h
    exact ⟨q, lookup_eq.2 ⟨.inl (by omega), rfl⟩, trivial, .inl (show @Eq Nat (q / 4096) 2 by omega)⟩
  once q q' k _ _ l l' := (lookup_eq.1 l').2.symm.trans (lookup_eq.1 l).2
  object c o h := by
    rcases two_cells h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact isObject_array.2 (two_array (p := 0x2000#64) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact isObject_array.2 (two_array (p := 0x2040#64) (by decide) (by decide) (by decide) (by decide +kernel))

/-! ## The call -/

theorem program_ok : Program program entryName entryCode [callerName] [callerObject] report := ⟨⟨_, _, entry_accepted⟩, program_accepted, rfl⟩

theorem slot_two {w : U64} (gpr : a.int.gpr = regs 0x2000 40 0x2040 40 w) : slot (isCall loaded (0 + 0x4000b8)) a = 0x3000#64 := by
  rw [is_call, slot, gpr]; show 0x3008#64 - 8#64 = 0x3000#64; decide

theorem at_call {w : U64} {data : List Byte} (gpr : a.int.gpr = regs 0x2000 40 0x2040 40 w) (rip : a.int.rip = 0x4000b8) :
    AtCall program entryCode report 0 loaded 0x4000b8 footprint (view v₀) back a (memory data stack) where
  loaded := ⟨_, is_loaded⟩
  listed := .head _
  agree := agree
  rip := rip
  slotLow := by rw [slot_two gpr]; decide
  slotAligned := by rw [slot_two gpr]; decide
  push _ i hi := by
    rw [slot_two gpr]
    refine writable (.inr ?_)
    show (0x3000#64 + BitVec.ofNat 64 i).toNat / 4096 = 3
    simp; omega
  tail e := by rw [is_call] at e; cases e

/-- The registers at the call. -/
def start : Vec.Registers :=
  ⟨⟨regs 0x2000 40 0x2040 40 wideWord, 0x4000b8, ⟨false, false, false, false, false, false, false⟩⟩, .ofFn fun _ => 0, .ofFn fun _ => 0⟩

/-- What the wrapper gives to the entry: the array, the bytes of its slots, the new array, these bytes again, the feature word. The entry
does not read the fourth. -/
def startArgs : List Val := [.ptr 0, sizeWord (8 * five.size), .ptr 1, sizeWord (8 * five.size), .word .usize wideWord]

/-- **`machineCall` is not empty**: what it asks of a state is true of this one. -/
theorem call_met : AtCall program entryCode report 0 loaded 0x4000b8 footprint (view v₀) back start (memory twoData stack) ∧
    twoWorld.Args startArgs start ∧
    HeapHolds twoWorld twoHeap footprint (view v₀) (slot (isCall loaded (0 + 0x4000b8)) start) (memory twoData stack) ∧
    FeatureWordTrue host wideWord :=
  ⟨at_call rfl rfl, ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, slot_two (a := start) rfl ▸ two_holds,
    feature_word_true (wide_valid (by decide)) 0 fun _ => rfl⟩

/-- **The call on this heap**: every execution gets back to the caller, with a status other than 0 and the array 3, 6, 9 in the place of
the new one. -/
theorem five_joined : Vec.Reaches host footprint (view v₀)
    (Back twoWorld (fun x h => (∃ r, r ≠ 0#64 ∧ x = .word .usize r) ∧ h.lookup? 1 = some (arrayCell 1 #[3, 6, 9]) ∧
        h.lookup? 0 = some (arrayCell 1 five))
      footprint (view v₀) true 0x4000b8 back startArgs start (memory twoData stack)) start (memory twoData stack) := by
  obtain ⟨here, args, hold, feature⟩ := call_met (v₀ := v₀) (stack := stack) (back := back)
  have r := machine_entry program_ok (h := twoHeap) (src := 0) (out := 1) (rc := 1) (xs := five) (n' := sizeWord (8 * five.size))
    (Q := fun x h => (∃ r, r ≠ 0#64 ∧ x = .word .usize r) ∧ h.lookup? 1 = some (arrayCell 1 #[3, 6, 9]) ∧
      h.lookup? 0 = some (arrayCell 1 five))
    rfl rfl (by unfold ArrayFits SizeFits; decide) one_free.2 feature (fun no => absurd ⟨by decide, by decide +kernel⟩ no)
    (fun r hr => ⟨⟨r, hr, rfl⟩, by rw [lookup_write _ _ _ (arrayCell 1 _) (Nat.le_refl 1), kept_five]; rfl,
      by rw [lookup_write _ _ _ (arrayCell 1 _) (Nat.le_refl 1)]; rfl⟩)
    0 loaded 0x4000b8 footprint (view v₀) back start (memory twoData stack) here args hold
  rw [is_call] at r
  exact r

/-! ## A program with the wrapper -/

def exampleWrapper : ArrayWrapper := ⟨"prog", "entry", "cpu", "ordinary", true⟩

/-- Every function does what is asked of it and nothing else. The entry is the machine code; `cpu` answers any true word; the function
for a new array gives one with enough room, or none if there is no room. -/
def exampleProgram (cfg : UserConfig) (W : World) : ProgEnv where
  decls := [arrayWrapper exampleWrapper]
  extCall fn args h Q :=
    if fn = rtSize then ∃ a rc xs, args = [.ptr a] ∧ h.lookup? a = some (arrayCell rc xs) ∧ ArrayFits xs ∧ Q (sizeWord xs.size) h
    else if fn = rtToNat then ∃ n, args = [sizeWord n] ∧ n < 2 ^ 63 ∧ Q (.imm n) h
    else if fn = rtEmpty then ∃ n, args = [.imm n] ∧ SizeFits n ∧
      ∀ b, h.lookup? b = none → W.Room b n → Q (.ptr b) (h.writeCell b (arrayCell 1 #[]))
    else if fn = "cpu" then ∀ z, FeatureWordTrue cfg z → Q (.word .usize z) h
    else if fn = "entry" then machineCall cfg W program entryCode report args h Q
    else if fn = "ordinary" then ∃ a rc xs, args = [.ptr a] ∧ h.lookup? a = some (arrayCell rc xs) ∧
      ∀ v h', Gives true h a rc xs (multiplesOf3 xs) v h' → Q v h'
    else False

/-- The program computes `multiplesOf3`; no hypothesis is left. In a world without room for new arrays this would say little:
`joined_result` is about `twoWorld`. -/
theorem joined_met (cfg : UserConfig) (W : World) : Computes (exampleProgram cfg W) "prog" true multiplesOf3 := by
  refine wrapper_on_machine (w := exampleWrapper) (cfg := cfg) (W := W) program_ok rfl
    ⟨show ∀ n ∈ _, List.find? (·.name == n) [arrayWrapper exampleWrapper] = none by decide,
      fun h a rc xs Q ha fits q => ?_, fun h n Q hn q => ?_, fun h n Q fits q => ?_, fun h n Q q => ?_⟩ (fun args h Q c => ?_) ?_
  · exact ⟨a, rc, xs, rfl, ha, fits, q⟩
  · exact ⟨n, rfl, hn, q⟩
  · exact ⟨n, rfl, fits, q⟩
  · exact q
  · exact c
  · intro env jps h a rc xs x dst rest Q hx ha _ next
    exact .callExtern (argVals := [.ptr a]) (by simp [hx]) rfl
      (show ∃ a' rc' ys, _ from ⟨a, rc, xs, rfl, ha, fun _ _ g => g⟩) next

/-- **In `twoWorld`, on the machine `host`**: the program, called with the array 3, 5, 6, 7, 9, returns an object with 3, 6, 9. -/
theorem joined_result : OmniEval (exampleProgram host twoWorld) [(0, .ptr 0)] [] oneHeap (.call 1 .obj "prog" [0] (.ret 1))
    fun v h => ∃ b rc, v = .ptr b ∧ h.lookup? b = some (arrayCell rc #[3, 6, 9]) := by
  refine joined_met host twoWorld _ _ _ 0 1 five _ _ _ _ rfl rfl (by unfold ArrayFits SizeFits; decide) fun v h' g => ?_
  obtain ⟨b, n, rfl, hb, -⟩ := g
  rw [kept_five] at hb
  exact .ret (v := .ptr b) rfl (by simp [valWellFormed, Heap.isLive, hb]) ⟨b, n, rfl, hb⟩

end Entry
