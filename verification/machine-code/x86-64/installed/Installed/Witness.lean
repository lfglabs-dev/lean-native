import Image.Bytes
import Installed.Call
import X86Lower.Witness

/-!
# The hypotheses can be met, together, for a whole file

`program` is an executable of a few hundred bytes with the compiled bytes of `scaleK` (`3 * x + c` for u32 words, into a
buffer) and two callers: one with `call`, one with a tail `jmp`. The kernel of Lean runs the checker on it (`accepted`).
The data page is mapped at two addresses, and the input is read through the second one, so `Apart` does not hold here
(`not_apart`), but every hypothesis of `call_correct` does.
-/

namespace Installed.Witness

open X86 X86.User X86.User.Linux Kernels X86Lower Programs LeanNative.Loop.Mach
open LeanNative.Loop hiding St zeros
open Image.Object (le cat zeros)

/-! ## The files -/

def name : ByteArray := "kernel".toUTF8

def codeBytes : ByteArray := ⟨(scaleCode.map UInt8.ofBitVec).toArray⟩

theorem code_bits : bits codeBytes = scaleCode := by decide +kernel

/-- `sub rsp, 8; call kernel; add rsp, 8; ret`, then `jmp kernel`, with these distances. -/
def callers (d e : Nat) : ByteArray :=
  cat [⟨#[0x48, 0x83, 0xec, 8, 0xe8]⟩, le 4 d, ⟨#[0x48, 0x83, 0xc4, 8, 0xc3, 0xe9]⟩, le 4 e]

def symbol (name info sec value size : Nat) : ByteArray := cat [le 4 name, le 1 info, le 1 0, le 2 sec, le 8 value, le 8 size]

/-- Names at 1, 8, 13. -/
def names : ByteArray := cat [zeros 1, name, zeros 1, "user".toUTF8, zeros 1, "tail".toUTF8, zeros 1]

/-- What a compiler writes for the callers: distances 0 and two relocations `R_X86_64_PLT32`. -/
def object : ByteArray := Image.Object.file .x86_64
  [{ name := ".text", type := 1, flags := 6, data := callers 0 0 },
   { name := ".rela.text", type := 4, link := 3, info := 1, align := 8, entry := 24,
     data := cat [le 8 5, le 4 4, le 4 1, le 8 (2 ^ 64 - 4), le 8 15, le 4 4, le 4 1, le 8 (2 ^ 64 - 4)] },
   { name := ".symtab", type := 2, link := 4, info := 1, align := 8, entry := 24,
     data := cat [zeros 24, symbol 1 0x10 0 0 0, symbol 8 0x12 1 0 14, symbol 13 0x12 1 14 5] },
   { name := ".strtab", type := 3, data := names },
   { name := ".note.GNU-stack", type := 1 }]

def sectionHead (type flags addr off size link info entry : Nat) : ByteArray :=
  cat [le 4 0, le 4 type, le 8 flags, le 8 addr, le 8 off, le 8 size, le 4 link, le 4 info, le 8 1, le 8 entry]

/-- The end of the code in the file; the kernel is at 208 and the callers are at 176. -/
def textEnd : Nat := 208 + codeBytes.size

/-- The linked program: one segment, from the start of the file to the end of the code, at 0x1000. -/
def program : ByteArray :=
  cat [⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0]⟩, zeros 8, le 2 2, le 2 62, le 4 1, le 8 (4096 + 176), le 8 64,
    le 8 (textEnd + 96 + 18), le 4 0, le 2 64, le 2 56, le 2 2, le 2 64, le 2 4, le 2 0,
    le 4 1, le 4 5, le 8 0, le 8 4096, le 8 4096, le 8 textEnd, le 8 textEnd, le 8 4096,
    le 4 0x6474e551, le 4 6, zeros 48,
    callers (208 - (176 + 9)) (208 - (176 + 19)), zeros 13, codeBytes,
    zeros 24, symbol 1 0x12 1 (4096 + 208) codeBytes.size, symbol 8 0x12 1 (4096 + 176) 14, symbol 13 0x12 1 (4096 + 190) 5,
    names,
    zeros 64, sectionHead 1 6 (4096 + 176) 176 (textEnd - 176) 0 0 0, sectionHead 2 0 0 textEnd 96 3 1 24,
    sectionHead 3 0 0 (textEnd + 96) 18 0 0 0]

def segment : Image.Seg := ⟨1, 5, 0, 4096, textEnd, textEnd, 4096⟩

/-- Kernel at 0x10d0, `call` at 0x10b4, `jmp` at 0x10be. -/
def report : Image.Report := ⟨⟨.x86_64, true, [segment], [], []⟩, 4304, [⟨4276, "user".toUTF8⟩, ⟨4286, "tail".toUTF8⟩]⟩

/-- The checker accepts, evaluated by the kernel of Lean. -/
theorem accepted : Image.check program name codeBytes ["user".toUTF8, "tail".toUTF8] [object] = .ok report := by
  shift_bytes
  kernel_rfl

/-- The checker finds a `call` and a `jmp` in the object. -/
theorem object_branches : (Image.uses .x86_64 name object).map (·.map (ObjectCall object)) = .ok [true, false] := by
  shift_bytes
  kernel_rfl

/-! ## The machine -/

/-- The physical byte at an address: page 4 shows page 2 again. -/
def place (a : Nat) : Nat := if a / 4096 = 4 then a - 8192 else a

/-- Code in page 1, data in pages 2 and 4 (one frame), the stack in page 3. -/
def pageMap : PageMap := .ofFn fun n =>
  if n = 1 then some ⟨1, true, false, true, .normal⟩
  else if n = 2 ∨ n = 3 then some ⟨n, true, true, false, .normal⟩
  else if n = 4 then some ⟨2, true, true, false, .normal⟩ else none

/-- Memory that nobody else changes, writable data and stack, and the code. -/
def footprint : Footprint := ⟨fun _ => True, fun a => a / 4096 = 2 ∨ a / 4096 = 3, fun a => a / 4096 = 1⟩

theorem footprint_valid : footprint.Valid := fun _ e =>
  ⟨trivial, fun e' => by have h : _ = 1 := e; have h' : _ = 2 ∨ _ = 3 := e'; omega⟩

/-- `v₀` is any state of the kernel; only its page table is replaced. -/
abbrev view (v₀ : View) : View := { v₀ with kernel.pages := pageMap }

/-- Which pages allow this access. -/
def Allowed : AccessKind → Nat → Prop
  | .execute, n => n = 1
  | .write, n => n = 2 ∨ n = 3 ∨ n = 4
  | .read, n => n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4
  | _, _ => False

theorem lookup_eq {kind : AccessKind} {a c : Nat} :
    pageMap.space.lookup kind a = some c ↔ Allowed kind (a / 4096) ∧ c = place a := by
  unfold AddressSpace.lookup place
  by_cases outside : a / 4096 = 0 ∨ 4 < a / 4096
  · have g : pageMap.space.get (a / pageBytes) = none := by
      simp only [PageMap.space, pageMap, Table.get_ofFn, show a / pageBytes = a / 4096 from rfl,
        show ¬ a / 4096 = 1 by omega, show ¬ (a / 4096 = 2 ∨ a / 4096 = 3) by omega, show ¬ a / 4096 = 4 by omega, ite_false]
      rfl
    rw [g]
    refine ⟨(nomatch ·), fun h => ?_⟩
    have := h.1
    cases kind <;> simp only [Allowed] at this <;> omega
  obtain ⟨n, e, hn⟩ : ∃ n, a / 4096 = n ∧ (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) := ⟨_, rfl, by omega⟩
  have g : pageMap.space.get (a / pageBytes) = pageMap.space.get n := congrArg _ e
  rw [g, e, show a % pageBytes = a % 4096 from rfl]
  have yes : ∀ (f : Nat) (P : Prop), P → f * 4096 + a % 4096 = (if n = 4 then a - 8192 else a) →
      (some (f * 4096 + a % 4096) = some c ↔ P ∧ c = if n = 4 then a - 8192 else a) := fun f P hp h =>
    ⟨fun x => ⟨hp, (Option.some.inj x).symm.trans h⟩, fun x => congrArg some (h.trans x.2.symm)⟩
  have no : ∀ P Q : Prop, ¬ P → ((none : Option Nat) = some c ↔ P ∧ Q) := fun P Q h =>
    ⟨(nomatch ·), fun x => absurd x.1 h⟩
  rcases hn with rfl | rfl | rfl | rfl <;> cases kind
  all_goals first
    | exact no _ _ (by simp [Allowed])
    | exact yes 1 _ (by simp [Allowed]) (by simp only [Nat.reduceEqDiff, ite_false]; omega)
    | exact yes 2 _ (by simp [Allowed]) (by simp only [Nat.reduceEqDiff, ite_true, ite_false]; omega)
    | exact yes 3 _ (by simp [Allowed]) (by simp only [Nat.reduceEqDiff, ite_false]; omega)

/-- The old hypothesis of the theorems, no physical byte at two addresses, does not hold here. -/
theorem not_apart : ¬ pageMap.space.Apart := fun h =>
  absurd (h .read .read 0x2000 0x4000 0x2000 (lookup_eq.2 ⟨.inr (.inl rfl), rfl⟩) (lookup_eq.2 ⟨.inr (.inr (.inr rfl)), rfl⟩))
    (by decide)

/-- The memory that the loader makes, with data and stack of the running program. -/
def memoryOf (f : ByteArray) : Image.Memory where
  byte a := if a / 4096 = 1 then (Image.byteAt f (a - 4096)).getD 0 else 0
  r a := decide (1 ≤ a / 4096 ∧ a / 4096 ≤ 4)
  w a := decide (2 ≤ a / 4096 ∧ a / 4096 ≤ 4)
  x a := decide (a / 4096 = 1)
  phys := place

def loaded : Image.Memory := memoryOf program

theorem code_size : codeBytes.size = 71 := by decide +kernel

theorem load_size {f : ByteArray} {v : Image.View} (h : Image.view f = .ok v) {s : Image.Seg} (hs : s ∈ v.loads) :
    s.off + s.filesz ≤ f.size := by
  have h := Image.view_loads h s hs
  simp only [Image.goodLoad, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

theorem segment_end : segment.off + segment.filesz = 279 := by
  have := code_size
  simp only [segment, textEnd]
  omega

theorem size_of {f : ByteArray} (h : Image.view f = .ok report.view) : 279 ≤ f.size := by
  have h := load_size h (s := segment) (List.mem_singleton.2 rfl)
  rwa [segment_end] at h

theorem program_size : 279 ≤ program.size := size_of (Image.check_sound accepted).1

theorem loaded_of {f : ByteArray} (size : 279 ≤ f.size) : Image.Loaded 4096 f report.view 0 (memoryOf f) := by
  have only : ∀ {i s a}, Image.Quiet 4096 report.view i s a → s = segment ∧ 4096 ≤ a ∧ a < 4096 + 279 := by
    intro i s a q
    have hs : s = segment := by
      have := List.mem_of_getElem? q.seg
      simpa [report] using this
    subst hs
    have h := q.inside
    simp only [segment, textEnd, code_size] at h
    exact ⟨rfl, h⟩
  refine ⟨⟨12, by decide, rfl⟩, fun s hs => ?_, ⟨0, rfl⟩, fun _ => rfl, fun s hs => ?_, ?_, ?_, ?_⟩
  · obtain rfl : s = segment := by simpa [report, Image.Report.sites] using hs
    exact ⟨1, rfl⟩
  · obtain rfl : s = segment := by simpa [report, Image.Report.sites] using hs
    simp only [segment, textEnd, code_size]; decide
  · intro i s a q
    obtain ⟨rfl, h1, h2⟩ := only q
    have e : (0 + a) / 4096 = 1 := by omega
    have lt : a - 4096 < f.size := by omega
    simp only [segment, memoryOf, Nat.zero_add] at e ⊢
    simp [Image.byteAt, e, lt]
  · intro i s a q
    obtain ⟨rfl, h1, h2⟩ := only q
    have e : (0 + a) / 4096 = 1 := by omega
    simp only [memoryOf, e]; exact ⟨by decide, by decide, by decide⟩
  · intro i s a c q h
    obtain ⟨rfl, h1, h2⟩ := only q
    left
    simp only [memoryOf, place] at h
    split at h <;> split at h <;> omega

theorem is_loaded : Image.Loaded 4096 program report.view 0 loaded := loaded_of program_size

/-- The physical memory: the file, `data` in frame 2, `back` at 0x3000. -/
def memory (data : List Byte) (back : U64) : Contents := .ofFn fun c =>
  if c / 4096 = 1 then (loaded.byte c).toBitVec
  else if c / 4096 = 2 then data.getD (c - 8192) 0#8 else back.toBytes.getD (c - 12288) 0#8

variable {v₀ : View} {data : List Byte} {back : U64} {a : Vec.Registers} {call : Bool}

theorem agree {site : Nat} (hs : site ∈ report.sites) :
    Agree (Used (0 + report.addr) codeBytes.size (0 + site)) loaded footprint (view v₀) (memory data back) := by
  have used : ∀ a, Used (0 + report.addr) codeBytes.size (0 + site) a → a / 4096 = 1 := by
    intro a h
    rw [code_size] at h
    have e : site = 4276 ∨ site = 4286 := by simpa [report, Image.Report.sites] using hs
    simp only [Used, report] at h
    omega
  refine ⟨fun a h => by have := used a h; omega, fun a h _ _ => ?_, fun a c h => ?_, fun a a' c h h' => ?_⟩
  · have e := used a h
    have p : place a = a := ite_eq_right (by omega)
    refine ⟨a, lookup_eq.2 ⟨e, p.symm⟩, ?_, e⟩
    simp only [memory, Table.get_ofFn, e, ite_true]
  · have := (lookup_eq.1 h).1
    simp only [Allowed] at this
    exact decide_eq_true (by omega)
  · exact (lookup_eq.1 h).2.symm.trans (lookup_eq.1 h').2

/-! ## The call -/

/-- The input through page 4, the byte 5 with open upper bits, the buffer in page 2; RSP so that the return address is at
0x3000. -/
def regs (call : Bool) : Table Gpr U64 := .ofFn fun g =>
  match g with
  | .rsp => if call then 0x3008#64 else 0x3000#64
  | .rdi => 0x4000#64 | .rsi => 12#64 | .rdx => 0xabcd05#64 | .rcx => 0x2040#64 | .r8 => 12#64
  | _ => 7#64

theorem buffer_at {p : BitVec 64} (h : X86Lower.Buffer scaleK scaleArgs (regs call) p) : ∃ i, i < 12 ∧ p.toNat = 0x2040 + i := by
  obtain ⟨i, hi, rfl⟩ := h
  have hi : i < 12 := scale_size ▸ hi
  refine ⟨i, hi, ?_⟩
  show (0x2040#64 + BitVec.ofNat 64 i).toNat = _
  simp; omega

theorem slot_at (h : a.int.gpr = regs call) : (slot call a).toNat = 0x3000 := by
  unfold slot; rw [h]; cases call <;> decide

theorem readable {p : BitVec 64} (h : 1 ≤ p.toNat / 4096 ∧ p.toNat / 4096 ≤ 4) : Readable footprint (view v₀) p :=
  ⟨by omega, _, lookup_eq.2 ⟨by simp only [Allowed]; omega, rfl⟩, trivial⟩

theorem writable {p : BitVec 64} (h : p.toNat / 4096 = 2 ∨ p.toNat / 4096 = 3) : Writable footprint (view v₀) p :=
  ⟨readable (by omega), _, lookup_eq.2 ⟨by simp only [Allowed]; omega, rfl⟩, trivial, by
    show place _ / 4096 = 2 ∨ place _ / 4096 = 3
    rw [place, ite_eq_right (by omega)]; exact h⟩

theorem ready (gpr : a.int.gpr = regs call) (low : back.toNat < 2 ^ 47) :
    Ready scaleK (features scaleK) scaleArgs host footprint (view v₀) call back a (memory scaleData back) := by
  have at_ : ∀ i, i < 12 → (0x4000#64 + BitVec.ofNat 64 i).toNat = 0x4000 + i := fun i hi => by simp; omega
  have stack := slot_at gpr
  refine ⟨?_, fun p hp => ?_, fun p q c hp hc hq hc' => ?_, fun i hi p c hp hc hc' => ?_, by omega, by omega, fun _ i hi => ?_,
    fun e => ⟨low, ⟨fun i b hi => ?_⟩⟩, fun _ => by rw [scale_features]; rfl, fun _ => host_avx⟩
  · rw [gpr]
    refine .bytes rfl (fun i hi => ?_) (fun i hi => ⟨⟨⟨?_, fun p c hp hc hc' => ?_⟩, fun _ j c hj hc hc' => ?_⟩, fun hp => ?_⟩)
      (.word (by show (0xabcd05#64).setWidth 8 = 5#8; decide) .nil)
    all_goals have hi : i < 12 := hi
    · show shown pageMap.space _ (0x4000#64 + BitVec.ofNat 64 i) = _
      have e := at_ i hi
      have found : pageMap.space.lookup .read (0x4000#64 + BitVec.ofNat 64 i).toNat = some (0x2000 + i) :=
        lookup_eq.2 ⟨by simp only [Allowed]; omega, by rw [e, place, ite_eq_left (by omega)]; omega⟩
      simp only [shown, found, memory, Table.get_ofFn, show (0x2000 + i) / 4096 = 2 by omega]
      rw [show 0x2000 + i - 8192 = i by omega]
      have all : ∀ i < 12, scaleData.getD i 0#8 = (getB threeSmall i).toBitVec := by decide +kernel
      exact all i hi
    all_goals have e := at_ i hi
    · exact readable (p := 0x4000#64 + BitVec.ofNat 64 i) (by omega)
    · obtain ⟨j, hj, e'⟩ := buffer_at hp
      have h1 := (lookup_eq.1 hc).2
      have h2 := (lookup_eq.1 hc').2
      replace h2 : @Eq Nat c (0x2000 + i) := h2.trans (by
        show place (0x4000#64 + BitVec.ofNat 64 i).toNat = _
        rw [e, place, ite_eq_left (by omega)]; omega)
      rw [e', place, ite_eq_right (by omega)] at h1
      omega
    · have h1 := (lookup_eq.1 hc).2
      have h2 := (lookup_eq.1 hc').2
      replace h2 : @Eq Nat c (0x2000 + i) := h2.trans (by
        show place (0x4000#64 + BitVec.ofNat 64 i).toNat = _
        rw [e, place, ite_eq_left (by omega)]; omega)
      rw [stack, place, ite_eq_right (by omega)] at h1
      omega
    · obtain ⟨j, hj, e'⟩ := buffer_at hp
      have := e.symm.trans e'
      omega
  · rw [gpr] at hp
    obtain ⟨j, hj, e⟩ := buffer_at hp
    exact writable (by omega)
  · rw [gpr] at hp hq
    obtain ⟨i, hi, e⟩ := buffer_at hp
    obtain ⟨j, hj, e'⟩ := buffer_at hq
    have h1 := (lookup_eq.1 hc).2
    have h2 := (lookup_eq.1 hc').2
    rw [e, place, ite_eq_right (by omega)] at h1
    rw [e', place, ite_eq_right (by omega)] at h2
    exact BitVec.eq_of_toNat_eq (by omega)
  · rw [gpr] at hp
    obtain ⟨j, hj, e⟩ := buffer_at hp
    have h1 := (lookup_eq.1 hc).2
    have h2 := (lookup_eq.1 hc').2
    rw [e, place, ite_eq_right (by omega)] at h1
    rw [stack, place, ite_eq_right (by omega)] at h2
    omega
  · have := plus_toNat (p := slot call a) (by omega) hi
    exact writable (by omega)
  · have lt : i < 8 := by have := (List.getElem?_eq_some_iff.1 hi).1; rwa [size_toBytes] at this
    subst e
    rw [show (a.int.gpr.get .rsp).toNat = 0x3000 from stack]
    refine ⟨0x3000 + i, lookup_eq.2 ⟨by simp only [Allowed]; omega, by rw [place, ite_eq_right (by omega)]⟩, ?_, trivial⟩
    simp only [memory, Table.get_ofFn, show ¬ (0x3000 + i) / 4096 = 1 by omega, show ¬ (0x3000 + i) / 4096 = 2 by omega,
      ite_false]
    rw [show 0x3000 + i - 12288 = i by omega, List.getD, hi]; rfl

/-- What both runs end with: 20, 8 and 2 in the buffer, whose address is in RAX. -/
def Good (v : View) (rip rsp : U64) (b : Vec.Registers) (mem : Contents) : Prop :=
  b.int.rip = rip ∧ b.int.gpr.get .rsp = rsp ∧ b.int.gpr.get .rax = 0x2040#64 ∧
    LeanNative.Loop.Mach.Holds (flat v mem) 0x2040#64 scaled

theorem good_of_done {site : Nat} {b : Vec.Registers} {m m' : Contents} (gpr : a.int.gpr = regs call)
    (h : Done scaleK scaleArgs (view v₀) call site back a m b m') :
    Good (view v₀) (returnsTo call site back) 0x3008#64 b m' := by
  have r := h.result
  rw [show scaleK.denote scaleArgs = .buf scaled by decide +kernel, gpr] at r
  refine ⟨h.rip, ?_, r⟩
  rw [h.rsp, gpr]; cases call <;> decide

/-- Every run from the `call` comes back to the instruction after it, with RSP as before. -/
theorem call_witness (gpr : a.int.gpr = regs true) (rip : a.int.rip = 4276#64) (low : back.toNat < 2 ^ 47) :
    Vec.Reaches host footprint (view v₀) (Good (view v₀) 4281#64 0x3008#64) a (memory scaleData back) := by
  have kind : isCall loaded (0 + 4276) = true := by decide +kernel
  have h := call_correct (xs := scaleArgs) (cfg := host) (fp := footprint) (v := view v₀) (back := back) (a := a)
    (by rw [code_bits]; exact scale_code) accepted rfl is_loaded (by decide +kernel) (site := 4276) (by decide) (agree (by decide))
    rip (by rw [kind]; exact ready gpr low)
  rw [kind] at h
  exact h.trans fun _ _ q => .done (good_of_done gpr q)

/-- Every run from the tail `jmp` comes back to the address on the stack, with RSP 8 higher. -/
theorem jmp_witness (gpr : a.int.gpr = regs false) (rip : a.int.rip = 4286#64) (low : back.toNat < 2 ^ 47) :
    Vec.Reaches host footprint (view v₀) (Good (view v₀) back 0x3008#64) a (memory scaleData back) := by
  have kind : isCall loaded (0 + 4286) = false := by decide +kernel
  have h := call_correct (xs := scaleArgs) (cfg := host) (fp := footprint) (v := view v₀) (back := back) (a := a)
    (by rw [code_bits]; exact scale_code) accepted rfl is_loaded (by decide +kernel) (site := 4286) (by decide) (agree (by decide))
    rip (by rw [kind]; exact ready gpr low)
  rw [kind] at h
  exact h.trans fun _ _ q => .done (good_of_done gpr q)

/-- The CPU model calls the machine valid. -/
theorem machine_valid : host.Valid .manual ∧ footprint.Valid := ⟨wide_valid (by decide), footprint_valid⟩

end Installed.Witness
