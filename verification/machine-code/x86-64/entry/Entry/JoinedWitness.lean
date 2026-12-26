import Entry.Joined
import Entry.Witness

/-!
# The hypotheses of `Joined.lean` can be met

`five_joined`: a concrete heap with two arrays, in the memory of a running program at its call site; every hypothesis about the state is
proved, and the call leaves the array 3, 6, 9. `joined_met`: a program for which all hypotheses of `wrapper_on_machine` are proved.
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

/-- Object 0 at 0x2000, every other one at 0x2040, 64 bytes each. -/
def twoWorld : World := ⟨plainLayout, fun c => if c = 0 then 0x2000#64 else 0x2040#64, fun _ => 64, fun _ => True⟩

/-- The array 3, 5, 6, 7, 9, and a new array. -/
def twoHeap : Heap := ⟨[(0, arrayCell 1 five), (1, arrayCell 1 #[])], 2⟩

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
    have : twoHeap.lookup? (c + 2) = none := by simp [twoHeap, Heap.lookup?]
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
theorem two_holds : Holds twoWorld twoHeap footprint (view v₀) 0x3000#64 (memory twoData stack) where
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

theorem program_ok : Program program entryName entryCode [callerObject] report := ⟨⟨_, _, entry_accepted⟩, program_accepted, rfl⟩

theorem slot_two {w : U64} (gpr : a.int.gpr = regs 0x2000 40 0x2040 56 w) : slot (isCall loaded (0 + 0x4000b8)) a = 0x3000#64 := by
  rw [is_call, slot, gpr]; show 0x3008#64 - 8#64 = 0x3000#64; decide

theorem at_call {w : U64} {data : List Byte} (gpr : a.int.gpr = regs 0x2000 40 0x2040 56 w) (rip : a.int.rip = 0x4000b8) :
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

/-- **The call on this heap**: every execution gets back to the caller, and the heap in memory is as before with status 0, or it has the
array 3, 6, 9 in the place of the new one. -/
theorem five_joined {cfg : UserConfig} {w : U64} (gpr : a.int.gpr = regs 0x2000 40 0x2040 56 w) (rip : a.int.rip = 0x4000b8)
    (feature : FeatureWordTrue cfg w) :
    Vec.Reaches cfg footprint (view v₀)
      (Back twoWorld (fun x h => (x = .word .usize 0#64 ∧ h = twoHeap) ∨
          (x ≠ .word .usize 0#64 ∧ h.lookup? 1 = some (arrayCell 1 #[3, 6, 9]) ∧ h.lookup? 0 = some (arrayCell 1 five)))
        footprint (view v₀) true 0x4000b8 back a) a (memory twoData stack) := by
  have r := machine_entry (cfg := cfg) (W := twoWorld) program_ok (h := twoHeap) (src := 0) (out := 1) (rc := 1) (xs := five) (z := w)
    (n := .word .usize 56#64)
    (Q := fun x h => (x = .word .usize 0#64 ∧ h = twoHeap) ∨
      (x ≠ .word .usize 0#64 ∧ h.lookup? 1 = some (arrayCell 1 #[3, 6, 9]) ∧ h.lookup? 0 = some (arrayCell 1 five)))
    rfl rfl (by unfold LeanNative.Replace.ArrayFits; decide) ⟨trivial, by decide⟩ feature (.inl ⟨rfl, rfl⟩)
    (fun r hr => .inr ⟨fun e => hr (Val.word.inj e).2, by rw [lookup_write _ _ _ _ (Nat.le_refl 1), kept_five]; rfl,
      by rw [lookup_write _ _ _ _ (Nat.le_refl 1)]; rfl⟩)
    0 loaded 0x4000b8 footprint (view v₀) back a (memory twoData stack) (at_call gpr rip)
    ⟨_, _, _, _, _, rfl, by rw [gpr]; rfl, by rw [gpr]; rfl, by rw [gpr]; rfl, by rw [gpr]; rfl, by rw [gpr]; rfl⟩
    (by rw [slot_two gpr]; exact two_holds)
  rw [is_call] at r
  exact r

/-! ## A program with the wrapper -/

def exampleWrapper : ArrayWrapper := ⟨"prog", "entry", "cpu", "ordinary", true⟩

/-- Every function does what is asked of it and nothing else. The entry is the machine code; `cpu` answers any true word; the function
for a new array gives one with enough room, or none if there is no room. -/
def exampleProgram (cfg : UserConfig) (W : World) : ProgEnv where
  decls := [arrayWrapper exampleWrapper]
  extCall fn args h Q :=
    if fn = rtSize then ∃ a rc xs, args = [.ptr a] ∧ h.lookup? a = some (arrayCell rc xs) ∧ Q (sizeWord xs.size) h
    else if fn = rtToNat then ∃ n, args = [sizeWord n] ∧ n < 2 ^ 63 ∧ Q (.imm n) h
    else if fn = rtEmpty then ∃ n, args = [.imm n] ∧
      ∀ b, h.lookup? b = none → W.Room b n → Q (.ptr b) (h.writeCell b (arrayCell 1 #[]))
    else if fn = "cpu" then ∀ z, FeatureWordTrue cfg z → Q (.word .usize z) h
    else if fn = "entry" then machineCall cfg W program entryCode report args h Q
    else if fn = "ordinary" then ∃ a rc xs, args = [.ptr a] ∧ h.lookup? a = some (arrayCell rc xs) ∧
      ∀ v h', Gives true h a rc xs (multiplesOf3 xs) v h' → Q v h'
    else False

/-- The program computes `multiplesOf3`; no hypothesis is left. -/
theorem joined_met (cfg : UserConfig) (W : World) : Computes (exampleProgram cfg W) "prog" true multiplesOf3 := by
  refine wrapper_on_machine (w := exampleWrapper) (cfg := cfg) (W := W) program_ok rfl
    ⟨show ∀ n ∈ _, List.find? (·.name == n) [arrayWrapper exampleWrapper] = none by decide,
      fun h a rc xs Q ha q => ?_, fun h n Q hn q => ?_, fun h n Q q => ?_, fun h n Q q => ?_⟩ (fun args h Q c => ?_) ?_
  · exact ⟨a, rc, xs, rfl, ha, q⟩
  · exact ⟨n, rfl, hn, q⟩
  · exact ⟨n, rfl, q⟩
  · exact q
  · exact c
  · intro env jps h a rc xs x dst rest Q hx ha _ next
    exact .callExtern (argVals := [.ptr a]) (by simp [hx]) rfl
      (show ∃ a' rc' ys, _ from ⟨a, rc, xs, rfl, ha, fun _ _ g => g⟩) next

end Entry
