import Entry.Witness
import Plans.Meet
import Plans.Programs

/-!
# `ComputesArray` is neither empty nor true of everything

On one concrete call, the tail `jmp` of the programs in `Plans/Programs.lean`, with the array 3, 5, 6, 7, 9:

* `filter_computes`: the entry of `filterPlan` computes `multiplesOf3`;
* `premises_met`: every premise of `ComputesArray` is true of the constructed state;
* `refusal_computes_nothing`: code that answers 0 to every call computes no function, for no mask;
* `filter_unique`, `filter_not`: the entry of `filterPlan` computes no function that gives another array for this one.

The last two compare what the statement asks for with what the code is proved to do, by `reaches_meet`. For this no instruction may follow the
return: the return address is on a page that is not mapped.
-/

namespace Entry

open X86 X86.User X86.User.Linux X86.Insn Kernels X86Lower
open LeanNative.Loop hiding St zeros
open LeanNative.Loop.Mach (rdN)
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

/-! ## A state of the kernel

The call does not look at it; only the page table counts, and `view` replaces that. One is built so that `View` is known to have an element. -/

instance {α β : Type} [Inhabited β] : Inhabited (X86.Table α β) := ⟨.const default⟩

deriving instance Inhabited for ForkAdvice, PageRange, Settings, Boot, Frames, MainStack, Vm, MmState, VdsoMap, Sigaction, TimerState, Signals,
  OpenFiles, ThreadGroup, ProcessState, Family, State

def someView : View := ⟨default, default, []⟩

/-! ## The call -/

/-- The feature word of `start`: every bit is set. A bit outside the table of features says nothing. -/
def allOnes : U64 := BitVec.allOnes 64

theorem all_true : FeatureWordTrue host allOnes where
  cpu f w j := by
    by_cases m : f ∈ table
    · have all : ∀ f ∈ table, wideWord &&& bit f ≠ 0 := by decide +kernel
      exact (feature_word_true (wide_valid (by decide)) 0 fun _ => rfl).cpu f (all f m) j
    · exact absurd (by rw [bit, ite_eq_right m]; exact BitVec.and_zero) w
  os _ := host_avx

/-- The CPU at the `jmp`: the array at 0x2000, the second object at 0x2040, RSP is 0x3008. -/
def tailStart : Vec.Registers :=
  ⟨⟨regs 0x2000 40 0x2040 40 allOnes, 0x4000b0, ⟨false, false, false, false, false, false, false⟩⟩, .ofFn fun _ => 0, .ofFn fun _ => 0⟩

/-- On the stack: the return address 0x5000. Nothing is mapped there. -/
def tailStack (c : Nat) : Byte := (0x5000 : U64).toBytes.getD (c - 0x3008) 0#8

/-- The physical memory: the file, the array at 0x2000, the stack. -/
def tailMemory (file : ByteArray) : Contents := .ofFn fun c =>
  if c / 4096 = 1024 then ((memoryOf file).byte c).toBitVec else if c / 4096 = 2 then fiveData.getD (c - 0x2000) 0#8 else tailStack c

variable {v₀ : View} {file : ByteArray} {stop : Nat}

theorem tail_loaded (le : stop ≤ file.size) (lt : stop ≤ 4096) : Image.Loaded 4096 file (tailReport stop).view 0 (memoryOf file) := by
  have key : ∀ i s a, Image.Quiet 4096 (tailReport stop).view i s a →
      s = ⟨1, 5, 0, 0x400000, stop, stop, 0x1000⟩ ∧ 0x400000 ≤ a ∧ a < 0x400000 + stop := by
    intro i s a q
    have hs : s = ⟨1, 5, 0, 0x400000, stop, stop, 0x1000⟩ := by
      have := List.mem_of_getElem? q.seg
      simpa [tailReport] using this
    subst hs
    exact ⟨rfl, q.inside⟩
  refine ⟨⟨12, by decide, by decide⟩, by simp [tailReport], ⟨0, rfl⟩, fun _ => rfl, by simp [tailReport]; omega, ?_, ?_, fun _ _ _ _ _ h => .inl h⟩
  · intro i s a q
    obtain ⟨rfl, h1, h2⟩ := key i s a q
    have lt : a - 0x400000 < file.size := by omega
    have e : a / 4096 = 1024 := by omega
    simp only [memoryOf, Nat.zero_add]
    rw [ite_eq_left e, Image.byteAt, dite_eq_left lt]
    rfl
  · intro i s a q
    obtain ⟨rfl, h1, h2⟩ := key i s a q
    have e : (0 + a) / 4096 = 1024 := by omega
    simp only [memoryOf, e]; simp [Image.Seg.r, Image.Seg.w, Image.Seg.x]; decide

theorem tail_agree {size : Nat} (lt : size ≤ 1024) :
    Agree (Used (0 + (tailReport stop).addr) size (0 + 0x4000b0)) (memoryOf file) footprint (view v₀) (tailMemory file) := by
  have used : ∀ a, Used (0 + (tailReport stop).addr) size (0 + 0x4000b0) a → a / 4096 = 1024 := by
    intro a h
    simp only [Used, tailReport] at h
    omega
  refine ⟨fun a h => by have := used a h; omega, fun a h _ _ => ?_, fun a c h => ?_, fun a a' c h h' => ?_⟩
  · have e := used a h
    exact ⟨a, lookup_eq.2 ⟨e, rfl⟩, by simp only [tailMemory, Table.get_ofFn, e, ite_true], e⟩
  · exact decide_eq_true (lookup_eq.1 h).1
  · exact (lookup_eq.1 h).2.symm.trans (lookup_eq.1 h').2

/-- **The caller can do its part**: `ObjectCall` holds for this state. -/
theorem tail_call : ObjectCall host footprint (view v₀) false 0x5000 five tailStart (tailMemory file) := by
  have at_ : ∀ i, i < 64 → (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i := fun i hi => by simp; omega
  have gpr : tailStart.int.gpr = regs 0x2000 40 0x2040 40 allOnes := rfl
  refine ⟨rfl, all_true, fun _ i hi => ?_, fun _ i hi => ?_, fun _ q hq => ?_, fun _ q q' c _ l _ l' => ?_, fun _ i hi q c hq l l' => ?_,
    by decide, by decide, nofun, fun _ => ⟨by decide, ⟨fun i b hi => ?_⟩⟩⟩
  · have hi : i < 5 := hi
    rw [show tailStart.int.gpr.get .rdi = 0x2000#64 from rfl, rdN_eq (m' := fun q => fiveData.getD (q.toNat - 0x2000) 0#8) 8 _ fun j hj => ?_]
    · have all : ∀ i (h : i < five.size), rdN (fun q => fiveData.getD (q.toNat - 0x2000) 0#8)
          (0x2000#64 + BitVec.ofNat 64 (24 + 8 * i)) 8 = 2 * five[i].toNat + 1 := by decide +kernel
      exact all i hi
    · rw [LeanNative.Loop.Mach.add_ofNat]
      have e := at_ (24 + 8 * i + j) (by omega)
      have found : pageMap.space.lookup .read (0x2000#64 + BitVec.ofNat 64 (24 + 8 * i + j)).toNat = some _ :=
        lookup_eq.2 ⟨.inr (.inl (by omega)), rfl⟩
      show shown pageMap.space _ (0x2000#64 + BitVec.ofNat 64 (24 + 8 * i + j)) = _
      simp only [shown, found, tailMemory, Table.get_ofFn,
        show (0x2000#64 + BitVec.ofNat 64 (24 + 8 * i + j)).toNat / 4096 = 2 by omega, ite_true]
      rfl
  · have hi : i < 40 := hi
    have e := at_ (24 + i) (by omega)
    rw [show tailStart.int.gpr.get .rdi = 0x2000#64 from rfl]
    refine ⟨⟨by omega, _, lookup_eq.2 ⟨.inr (.inl (by omega)), rfl⟩, trivial⟩, fun hq => ?_, nofun, fun q c hq l l' => ?_⟩
    · obtain ⟨j, hj, e'⟩ := space_five gpr hq
      have := e.symm.trans e'
      omega
    · obtain ⟨j, hj, e'⟩ := space_five gpr hq
      have h1 : @Eq Nat c _ := (lookup_eq.1 l).2.trans e'
      have h2 : @Eq Nat c _ := (lookup_eq.1 l').2.trans e
      omega
  · obtain ⟨j, hj, e⟩ := space_five gpr hq
    exact writable (by omega)
  · exact BitVec.eq_of_toNat_eq ((lookup_eq.1 l').2.symm.trans (lookup_eq.1 l).2)
  · obtain ⟨j, hj, e⟩ := space_five gpr hq
    replace l' : pageMap.space.lookup .read ((0x3008#64).toNat + i) = some c := l'
    have h1 : @Eq Nat c _ := (lookup_eq.1 l).2.trans e
    have h2 : @Eq Nat c (0x3008 + i) := (lookup_eq.1 l').2
    omega
  · have lt : i < 8 := (List.getElem?_eq_some_iff.1 hi).1
    have e : (0x3008 + i) / 4096 = 3 := by omega
    refine ⟨0x3008 + i, lookup_eq.2 ⟨.inr (.inr e), rfl⟩, ?_, trivial⟩
    simp only [tailMemory, Table.get_ofFn, e, tailStack]
    rw [show 0x3008 + i - 0x3008 = i by omega]
    exact congrArg (·.getD 0#8) hi

theorem tail_takes {mask : Nat} : Takes mask five tailStart := ⟨by decide, BitVec.allOnes_and⟩

/-- What `ComputesArray` says of this call. -/
theorem tail_run {size bytes mask : Nat} {f : Array UInt32 → Array UInt32} (c : ComputesArray size bytes mask f) (small : size ≤ 1024)
    (jmp : isCall (memoryOf file) (0 + 0x4000b0) = false) (ok : Image.check file tailName (bytesOf size bytes) [passName] [passObject] = .ok (tailReport stop))
    (le : stop ≤ file.size) (lt : stop ≤ 4096) :
    Vec.Reaches host footprint (view v₀) (Sent True (view v₀) false 0x4000b0 0x5000 five (f five) tailStart (tailMemory file))
      tailStart (tailMemory file) := by
  have r := c file tailName [passName] [passObject] _ ok rfl 4096 0 _ (tail_loaded le lt) 0x4000b0 (.head _) host footprint (view v₀) _
    (tail_agree small) tailStart 0x5000 five rfl (by rw [jmp]; exact tail_call)
  rw [jmp] at r
  exact r.trans fun _ _ d => .done (d.resolve_right fun n => n.1 tail_takes)

theorem tail_away {b : Vec.Registers} (rip : b.int.rip = 0x5000#64) : Stuck (view v₀) b := by
  rw [Stuck, rip]
  exact Option.eq_none_iff_forall_ne_some.2 fun c l => absurd (lookup_eq.1 l).1 (by show ¬ 5 = 1024; decide)

theorem tail_stuck {r : Prop} [Decidable r] {ys : Array UInt32} {mem : Contents} {b : Vec.Registers} {m : Contents}
    (s : Sent r (view v₀) false 0x4000b0 0x5000 five ys tailStart mem b m) : Stuck (view v₀) b := tail_away s.rip

/-! ## (a) A real kernel -/

theorem filter_computes : ComputesArray 518 filterNumber 3 multiplesOf3 :=
  computes_multiplesOf3 (by rw [filter_code]; exact entry_accepted)

theorem filter_le : 0x2c6 ≤ filterProgram.size := by
  rw [← ByteArray.size_data, ← Array.length_toList]; decide +kernel

/-! ## (b) Code that never computes

`b8 00 00 00 00  ba 00 00 00 00  c3`: EAX and EDX are 0, return. A statement with only "status 1 and the array, or status 0" would be true of
it. -/

theorem refusal_le : 0xcb ≤ refusalProgram.size := by
  rw [← ByteArray.size_data, ← Array.length_toList]; decide +kernel

theorem refusal_jmp : isCall (memoryOf refusalProgram) (0 + 0x4000b0) = false := by decide +kernel

/-- What this code does in the call above: it is back with status 0. -/
theorem refusal_answers : Vec.Reaches host footprint (view v₀) (fun b _ => b.int.rip = 0x5000#64 ∧ b.int.gpr.get .rdx = 0#64)
    tailStart (tailMemory refusalProgram) := by
  have inst := (Image.check_sound refusal_program).2.2 (tail_loaded refusal_le (by decide))
  have hm := tail_agree (v₀ := v₀) (file := refusalProgram) (stop := 0xcb) (size := 11) (by decide)
  have here : 0 + refusalReport.addr = 0x4000c0 := rfl
  rw [here] at inst
  have text := Installed.text_of_installed inst hm fun i hi => .inl ⟨Nat.le_add_right 0x4000c0 i, by rw [size_bytesOf] at hi; exact Nat.add_lt_add_left hi 0x4000c0⟩
  rw [show bits (bytesOf 11 refusalNumber) = refuse.flatMap (·.bytes) by decide +kernel] at text
  obtain ⟨w, branch, goes⟩ := Installed.branch_bytes (inst.calls 0x4000b0 (.head _)) hm fun i hi => .inr ⟨by omega, by omega⟩
  rw [refusal_jmp] at branch
  refine Installed.reach_branch (call := false) rfl branch (by decide) (by decide) goes (by decide) (by decide) nofun ?_
  let C : Ctx := {
    h := host, f := footprint, v := view v₀, base := 0x4000c0, code := refuse.flatMap (·.bytes), m0 := tailMemory refusalProgram
    rd := fun _ => False
    wr := fun _ => False
    Fin := fun b _ => b.int.rip = 0x5000#64 ∧ b.int.gpr.get .rdx = 0#64
    text := text
    low := by decide
    textClear := nofun
    once := nofun
    user := fun _ h => h.elim False.elim False.elim
    read := fun _ h => h.elim False.elim False.elim
    write := nofun }
  let a := Installed.enter false 0x4000c0 tailStart
  let s : St := ⟨a.int.gpr, a.int.flags, a.vec, a.mask, tailMemory refusalProgram⟩
  have rsp : s.gpr.get .rsp = 0x3008#64 := by decide
  have ends : Ends C refuse s := by
    refine .of_do (movI_sets 0) (able_plain need_movI) fun t ⟨kt, _, _⟩ => .of_do (movI_sets 0) (able_plain need_movI) fun u ⟨ku, _, hu⟩ => ?_
    intro off lies g
    have hsp : u.gpr.get .rsp = 0x3008#64 := ((ku.gpr _ (by simp)).trans (kt.gpr _ (by simp))).trans rsp
    refine reach_ret (w := 0x5000) (lies.at (able_plain (by simp [retItem, plain, enc]))) g ?_ (by rw [hsp]; decide) (by rw [hsp]; decide)
      (by decide) ⟨rfl, ?_⟩
    · rw [hsp]
      exact ((tail_call (v₀ := v₀)).tail rfl).2.congr fun _ x _ _ _ => g x nofun
    · exact (by simp [Table.get_set'] : (u.gpr.set .rsp (u.gpr.get .rsp + 8#64)).get .rdx = u.gpr.get .rdx).trans hu
  exact ends 0 ⟨⟨[], (List.append_nil _).symm⟩, by decide⟩ fun _ _ => rfl

/-- **Code that answers 0 to every call computes no function, whatever the mask.** -/
theorem refusal_computes_nothing (mask : Nat) (f : Array UInt32 → Array UInt32) : ¬ ComputesArray 11 refusalNumber mask f := by
  intro c
  obtain ⟨_, _, h1, h2⟩ := reaches_meet (tail_run (v₀ := someView) c (by decide) refusal_jmp refusal_program refusal_le (by decide))
    refusal_answers (fun _ _ => tail_stuck) fun _ _ h => tail_away h.1
  exact absurd (h1.status.symm.trans h2.2) (by decide)

/-! ## (c) The premises together -/

/-- **Every premise of `ComputesArray 518 filterNumber` holds together**: an accepted file, a load of it, a checked call, a machine that the
CPU model calls valid, memory that agrees, and the caller's part. With the mask 3 the code has to give the array. -/
theorem premises_met : Image.check filterProgram tailName (bytesOf 518 filterNumber) [passName] [passObject] = .ok filterReport ∧
    filterReport.view.machine = .x86_64 ∧ Image.Loaded 4096 filterProgram filterReport.view 0 (memoryOf filterProgram) ∧
    0x4000b0 ∈ filterReport.sites ∧ host.Valid .manual ∧ footprint.Valid ∧
    Agree (Used (0 + filterReport.addr) 518 (0 + 0x4000b0)) (memoryOf filterProgram) footprint (view v₀) (tailMemory filterProgram) ∧
    tailStart.int.rip = Bits.ofNat 64 (0 + 0x4000b0) ∧
    ObjectCall host footprint (view v₀) (isCall (memoryOf filterProgram) (0 + 0x4000b0)) 0x5000 five tailStart (tailMemory filterProgram) ∧
    Takes 3 five tailStart :=
  ⟨filter_program, rfl, tail_loaded filter_le (by decide), .head _, machines_valid.1, footprint_valid, tail_agree (by decide), rfl,
    by rw [show isCall (memoryOf filterProgram) (0 + 0x4000b0) = false by decide +kernel]; exact tail_call, tail_takes⟩

/-! ## (d) Another function -/

theorem ArrayAt.unique {m : LeanNative.Loop.Mach.FlatMem} {p : BitVec 64} {cap : Nat} {xs ys : Array UInt32} (hx : ArrayAt m p cap xs)
    (hy : ArrayAt m p cap ys) : xs = ys :=
  Array.ext (hx.size.symm.trans hy.size) fun i h1 h2 => UInt32.toNat_inj.1 (by have := (hx.slots i h1).symm.trans (hy.slots i h2); omega)

/-- **Whatever function the entry of `filterPlan` is said to compute, with whatever mask, it keeps 3, 6 and 9 of 3, 5, 6, 7, 9.** -/
theorem filter_unique {mask : Nat} {f : Array UInt32 → Array UInt32} (c : ComputesArray 518 filterNumber mask f) : f five = #[3, 6, 9] := by
  have jmp : isCall (memoryOf filterProgram) (0 + 0x4000b0) = false := by decide +kernel
  have p := tail_run (v₀ := someView) c (by decide) jmp filter_program filter_le (by decide)
  have q := tail_run (v₀ := someView) filter_computes (by decide) jmp filter_program filter_le (by decide)
  obtain ⟨_, _, h1, h2⟩ := reaches_meet p q (fun _ _ => tail_stuck) fun _ _ => tail_stuck
  exact ((h1.result trivial).unique (h2.result trivial)).trans kept_five

/-- So these bytes do not compute the identity. -/
theorem filter_not (mask : Nat) : ¬ ComputesArray 518 filterNumber mask id := fun c => absurd (filter_unique c) (by decide +kernel)

end Entry
