import Entry.Example
import Entry.Feature
import X86Lower.Witness

/-!
# The hypotheses can be met

`multiplesOf3_correct` is used on concrete calls: the program of `Example.lean`, loaded at its address, with the CPU at the call
instruction in `kept`. Every hypothesis is proved, for a machine with AVX-512, for one without it, and for an array that the guard
refuses. The feature word is the one of `wordOf`, from what CPUID and XGETBV answer on these machines.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower
open LeanNative.Loop hiding St zeros
open LeanNative.Loop.Mach (rdN)
open Installed (Agree Used Unpushed isCall slot)

/-! ## The file in memory -/

/-- Code in page 1024, data in page 2, the stack in page 3; each address has its own physical byte. -/
def pageMap : PageMap := .ofFn fun n =>
  if n = 1024 then some ⟨1024, true, false, true, .normal⟩
  else if n = 2 ∨ n = 3 then some ⟨n, true, true, false, .normal⟩ else none

/-- Memory that nobody else changes, writable data and stack, and the code. -/
def footprint : Footprint := ⟨fun _ => True, fun a => a / 4096 = 2 ∨ a / 4096 = 3, fun a => a / 4096 = 1024⟩

theorem footprint_valid : footprint.Valid := fun _ e =>
  ⟨trivial, fun e' => by have h : _ = 1024 := e; have h' : _ = 2 ∨ _ = 3 := e'; omega⟩

/-- `v₀` is any state of the kernel; only its page table is replaced. -/
abbrev view (v₀ : View) : View := { v₀ with kernel.pages := pageMap }

/-- Which pages allow this access. -/
def Allowed : AccessKind → Nat → Prop
  | .execute, n => n = 1024
  | .write, n => n = 2 ∨ n = 3
  | .read, n => n = 1024 ∨ n = 2 ∨ n = 3
  | _, _ => False

theorem lookup_eq {kind : AccessKind} {a c : Nat} :
    pageMap.space.lookup kind a = some c ↔ Allowed kind (a / 4096) ∧ c = a := by
  unfold AddressSpace.lookup
  by_cases outside : ¬ (a / 4096 = 1024 ∨ a / 4096 = 2 ∨ a / 4096 = 3)
  · have g : pageMap.space.get (a / pageBytes) = none := by
      simp only [PageMap.space, pageMap, Table.get_ofFn, show a / pageBytes = a / 4096 from rfl,
        show ¬ a / 4096 = 1024 by omega, show ¬ (a / 4096 = 2 ∨ a / 4096 = 3) by omega, ite_false]
      rfl
    rw [g]
    refine ⟨(nomatch ·), fun h => ?_⟩
    have := h.1
    cases kind <;> simp only [Allowed] at this <;> omega
  obtain ⟨n, e, hn⟩ : ∃ n, a / 4096 = n ∧ (n = 1024 ∨ n = 2 ∨ n = 3) := ⟨_, rfl, Decidable.not_not.1 outside⟩
  have g : pageMap.space.get (a / pageBytes) = pageMap.space.get n := congrArg _ e
  rw [g, e, show a % pageBytes = a % 4096 from rfl]
  have yes : ∀ (f : Nat) (P : Prop), P → f * 4096 + a % 4096 = a →
      (some (f * 4096 + a % 4096) = some c ↔ P ∧ c = a) := fun f P hp h =>
    ⟨fun x => ⟨hp, (Option.some.inj x).symm.trans h⟩, fun x => congrArg some (h.trans x.2.symm)⟩
  have no : ∀ P Q : Prop, ¬ P → ((none : Option Nat) = some c ↔ P ∧ Q) := fun P Q h =>
    ⟨(nomatch ·), fun x => absurd x.1 h⟩
  rcases hn with rfl | rfl | rfl <;> cases kind
  all_goals first
    | exact no _ _ (by simp [Allowed])
    | exact yes 1024 _ (by simp [Allowed]) (by omega)
    | exact yes 2 _ (by simp [Allowed]) (by omega)
    | exact yes 3 _ (by simp [Allowed]) (by omega)

/-- The memory that the loader makes, with data and stack of the running program. -/
def memoryOf (f : ByteArray) : Image.Memory where
  byte a := if a / 4096 = 1024 then (Image.byteAt f (a - 0x400000)).getD 0 else 0
  r a := decide (a / 4096 = 1024 ∨ a / 4096 = 2 ∨ a / 4096 = 3)
  w a := decide (a / 4096 = 2 ∨ a / 4096 = 3)
  x a := decide (a / 4096 = 1024)
  phys a := a

def loaded : Image.Memory := memoryOf program

theorem size_program : program.size = 1400 := by
  rw [← ByteArray.size_data, ← Array.length_toList]; decide +kernel

theorem loaded_of {f : ByteArray} (size : 0x397 ≤ f.size) : Image.Loaded 4096 f report.view 0 (memoryOf f) := by
  have key : ∀ i s a, Image.Quiet 4096 report.view i s a →
      s = ⟨1, 5, 0, 0x400000, 0x397, 0x397, 0x1000⟩ ∧ 0x400000 ≤ a ∧ a < 0x400000 + 0x397 := by
    intro i s a q
    have hs : s = ⟨1, 5, 0, 0x400000, 0x397, 0x397, 0x1000⟩ := by
      have := List.mem_of_getElem? q.seg
      simpa [report] using this
    subst hs
    exact ⟨rfl, q.inside⟩
  refine ⟨⟨12, by decide, by decide⟩, by decide, ⟨0, rfl⟩, fun _ => rfl, by decide, ?_, ?_, fun _ _ _ _ _ h => .inl h⟩
  · intro i s a q
    obtain ⟨rfl, h1, h2⟩ := key i s a q
    have lt : a - 0x400000 < f.size := by omega
    have e : a / 4096 = 1024 := by omega
    simp only [memoryOf, Nat.zero_add]
    rw [ite_eq_left e, Image.byteAt, dite_eq_left lt]
    rfl
  · intro i s a q
    obtain ⟨rfl, h1, h2⟩ := key i s a q
    have e : (0 + a) / 4096 = 1024 := by omega
    simp only [memoryOf, e]; exact ⟨by decide, by decide, by decide⟩

/-- The program is loaded as `Image.Loaded` says. -/
theorem is_loaded : Image.Loaded 4096 program report.view 0 loaded := loaded_of (by rw [size_program]; decide)

/-- The physical memory: the file, `data` at 0x2000, and any stack. -/
def memory (data : List Byte) (stack : Nat → Byte) : Contents := .ofFn fun c =>
  if c / 4096 = 1024 then (loaded.byte c).toBitVec else if c / 4096 = 2 then data.getD (c - 0x2000) 0#8 else stack c

variable {v₀ : View} {data : List Byte} {stack : Nat → Byte} {a : Vec.Registers} {back : U64}

theorem size_code : entryCode.size = 711 := by
  rw [← ByteArray.size_data, ← Array.length_toList]; decide +kernel

theorem agree : Agree (Used (0 + report.addr) entryCode.size (0 + 0x4000b8)) loaded footprint (view v₀) (memory data stack) := by
  have used : ∀ a, Used (0 + report.addr) entryCode.size (0 + 0x4000b8) a → a / 4096 = 1024 := by
    intro a h
    rw [size_code] at h
    simp only [Used, report] at h
    omega
  refine ⟨fun a h => by have := used a h; omega, fun a h _ _ => ?_, fun a c h => ?_, fun _ _ a a' c h h' => ?_⟩
  · have e := used a h
    exact ⟨a, lookup_eq.2 ⟨e, rfl⟩, by simp only [memory, Table.get_ofFn, e, ite_true], e⟩
  · exact decide_eq_true (lookup_eq.1 h).1
  · exact (lookup_eq.1 h).2.symm.trans (lookup_eq.1 h').2

/-! ## The call -/

/-- RDI, RSI, RDX, RCX, R8 as given, the return address goes to 0x3000. -/
def regs (rdi rsi rdx rcx r8 : U64) : Table Gpr U64 := .ofFn fun g =>
  match g with
  | .rsp => 0x3008#64 | .rdi => rdi | .rsi => rsi | .rdx => rdx | .rcx => rcx | .r8 => r8 | _ => 7#64

theorem writable {p : BitVec 64} (h : p.toNat / 4096 = 2 ∨ p.toNat / 4096 = 3) : Writable footprint (view v₀) p :=
  ⟨⟨by omega, _, lookup_eq.2 ⟨.inr h, rfl⟩, trivial⟩, _, lookup_eq.2 ⟨h, rfl⟩, trivial, h⟩

theorem is_call : isCall loaded (0 + 0x4000b8) = true := by decide +kernel

/-- The theorem for this program: only the array and the registers are left to say. -/
theorem from_call {h : UserConfig} {xs : Array UInt32} (rip : a.int.rip = 0x4000b8)
    (s : ArrayCall h footprint (view v₀) true back xs a (memory data stack)) :
    Vec.Reaches h footprint (view v₀) (fun b mem' => Answer (view v₀) true xs a (memory data stack) b mem' ∧
      b.int.rip = 0x4000bd ∧ b.int.gpr.get .rsp = a.int.gpr.get .rsp) a (memory data stack) := by
  have r := multiplesOf3_correct entry_accepted program_accepted rfl is_loaded (site := 0x4000b8) (.head _) agree rip
    (by rw [is_call]; exact s)
  rw [is_call] at r
  exact r.trans fun _ _ q => .done ⟨q.1, q.2.rip, q.2.rsp⟩

/-! ## The array 3, 5, 6, 7, 9 -/

def five : Array UInt32 := #[3, 5, 6, 7, 9]

theorem kept_five : multiplesOf3 five = #[3, 6, 9] := by decide +kernel

/-- The elements at 0x2000, and a buffer of 28 bytes at 0x2040 with other contents. -/
def fiveData : List Byte := (flat five).data.toList.map (·.toBitVec) ++ List.replicate 100 0xcc#8

theorem space_five {word : U64} (gpr : a.int.gpr = regs 0x2000 20 0x2040 28 word) {q : U64} (hq : Space five a q) :
    ∃ i, i < 28 ∧ BitVec.toNat q = 0x2040 + i := by
  obtain ⟨i, hi, e⟩ := hq
  have hi : i < 28 := hi
  refine ⟨i, hi, ?_⟩
  rw [e, gpr]
  show (0x2040#64 + BitVec.ofNat 64 i).toNat = _
  simp; omega

theorem rdN_eq {m m' : LeanNative.Loop.Mach.FlatMem} (n : Nat) : ∀ p : U64,
    (∀ i, i < n → m (p + BitVec.ofNat 64 i) = m' (p + BitVec.ofNat 64 i)) → rdN m p n = rdN m' p n := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro p h
    have h0 := h 0 (by omega)
    rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at h0
    rw [rdN, rdN, h0, ih (p + 1) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Nat.add_comm i 1, ← LeanNative.Loop.Mach.add_ofNat] at this]

theorem five_before {h : UserConfig} {word : U64} (gpr : a.int.gpr = regs 0x2000 20 0x2040 28 word)
    (feature : FeatureWordTrue h word) :
    ArrayCall h footprint (view v₀) true back five a (memory fiveData stack) := by
  have at_ : ∀ i, i < 20 → (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i := fun i hi => by simp; omega
  have slot_at : slot true a = 0x3000#64 := by
    rw [slot, gpr]; show 0x3008#64 - 8#64 = 0x3000#64; decide
  refine ⟨by rw [gpr]; rfl, by rw [gpr]; exact feature, fun _ i hi => ?_, fun _ i hi => ?_, fun _ q hq => ?_,
    fun _ q q' c _ l _ l' => ?_, fun _ i hi q c hq l l' => ?_, by rw [slot_at]; decide, by rw [slot_at]; decide,
    fun _ i hi => ?_, fun e => nomatch e⟩
  · have hi : i < 5 := hi
    rw [show a.int.gpr.get .rdi = 0x2000#64 by rw [gpr]; rfl,
      rdN_eq (m' := fun q => fiveData.getD (q.toNat - 0x2000) 0#8) 4 _ fun j hj => ?_]
    · have all : ∀ i (h : i < five.size), rdN (fun q => fiveData.getD (q.toNat - 0x2000) 0#8)
          (0x2000#64 + BitVec.ofNat 64 (4 * i)) 4 = five[i].toNat := by decide +kernel
      exact all i hi
    · rw [LeanNative.Loop.Mach.add_ofNat]
      have e := at_ (4 * i + j) (by omega)
      have found : pageMap.space.lookup .read (0x2000#64 + BitVec.ofNat 64 (4 * i + j)).toNat = some _ :=
        lookup_eq.2 ⟨.inr (.inl (by omega)), rfl⟩
      show shown pageMap.space _ (0x2000#64 + BitVec.ofNat 64 (4 * i + j)) = _
      simp only [shown, found, memory, Table.get_ofFn,
        show (0x2000#64 + BitVec.ofNat 64 (4 * i + j)).toNat / 4096 = 2 by omega, ite_true]
      rfl
  · have hi : i < 20 := hi
    have e := at_ i hi
    rw [show a.int.gpr.get .rdi = 0x2000#64 by rw [gpr]; rfl]
    refine ⟨⟨by omega, _, lookup_eq.2 ⟨.inr (.inl (by omega)), rfl⟩, trivial⟩, fun hq => ?_, fun _ j c hj l l' => ?_,
      fun q c hq l l' => ?_⟩
    · obtain ⟨j, hj, e'⟩ := space_five gpr hq
      have := e.symm.trans e'
      omega
    · replace l : pageMap.space.lookup .write ((0x3000#64).toNat + j) = some c := slot_at ▸ l
      have h1 : @Eq Nat c (0x3000 + j) := (lookup_eq.1 l).2
      have h2 : @Eq Nat c _ := (lookup_eq.1 l').2.trans e
      omega
    · obtain ⟨j, hj, e'⟩ := space_five gpr hq
      have h1 : @Eq Nat c _ := (lookup_eq.1 l).2.trans e'
      have h2 : @Eq Nat c _ := (lookup_eq.1 l').2.trans e
      omega
  · obtain ⟨j, hj, e⟩ := space_five gpr hq
    exact writable (by omega)
  · exact BitVec.eq_of_toNat_eq ((lookup_eq.1 l').2.symm.trans (lookup_eq.1 l).2)
  · obtain ⟨j, hj, e⟩ := space_five gpr hq
    replace l' : pageMap.space.lookup .read ((0x3000#64).toNat + i) = some c := slot_at ▸ l'
    have h1 : @Eq Nat c _ := (lookup_eq.1 l).2.trans e
    have h2 : @Eq Nat c (0x3000 + i) := (lookup_eq.1 l').2
    omega
  · rw [slot_at]
    refine writable (.inr ?_)
    show (0x3000#64 + BitVec.ofNat 64 i).toNat / 4096 = 3
    simp; omega

/-- Back after the call, 3, 6 and 9 are in the buffer, the count 3 is after the place for five elements, and the status is 1. -/
def Good (v : View) (b : Vec.Registers) (mem : Contents) : Prop :=
  b.int.rip = 0x4000bd ∧ b.int.gpr.get .rdx = 1 ∧ b.int.gpr.get .rax = 0x2040 ∧ rdN (X86Lower.flat v mem) 0x2040 4 = 3 ∧
    rdN (X86Lower.flat v mem) 0x2044 4 = 6 ∧ rdN (X86Lower.flat v mem) 0x2048 4 = 9 ∧
    rdN (X86Lower.flat v mem) 0x2054 8 = 3

theorem five_good {h : UserConfig} {word : U64} (gpr : a.int.gpr = regs 0x2000 20 0x2040 28 word)
    (rip : a.int.rip = 0x4000b8) (feature : FeatureWordTrue h word) (needs : word &&& 3#64 = 3#64) :
    Vec.Reaches h footprint (view v₀) (Good (view v₀)) a (memory fiveData stack) := by
  refine (from_call (back := 0) rip (five_before gpr feature)).trans fun b mem ⟨s, r, _⟩ => .done ?_
  have run : Runs five a := ⟨by decide, by rw [gpr]; exact needs⟩
  have elements := s.elements run
  have rdx : a.int.gpr.get .rdx = 0x2040 := by rw [gpr]; rfl
  simp only [rdx, kept_five] at elements
  refine ⟨r, by rw [s.status, ite_eq_left run], by rw [s.pointer, ite_eq_left run, rdx], elements 0 (by decide),
    elements 1 (by decide), elements 2 (by decide), ?_⟩
  have n := s.count run
  rwa [rdx, kept_five] at n

/-- The feature word of a machine whose processors and operating system have AVX-512. -/
def wideWord : U64 := wordOf (host.cfg.cpu 0).reports host.osxsave host.xcr0.toBits

/-- The same rule on a machine with AVX2 only. -/
def plainWord : U64 := wordOf ((plainHost 0 .manual).config.cfg.cpu 0).reports true (plainHost 0 .manual).config.xcr0.toBits

/-- The first word asks for the AVX-512 version, the second one does not. -/
theorem words_differ : covers wideWord [.sse2, .cmov, .avx512f, .avx512dq] = true ∧
    covers plainWord [.sse2, .cmov, .avx512f, .avx512dq] = false := by decide +kernel

/-- With AVX-512 in the machine and in the feature word: the AVX-512 version. -/
theorem five_wide (gpr : a.int.gpr = regs 0x2000 20 0x2040 28 wideWord) (rip : a.int.rip = 0x4000b8) :
    Vec.Reaches host footprint (view v₀) (Good (view v₀)) a (memory fiveData stack) :=
  five_good gpr rip (feature_word_true (wide_valid (by decide)) 0 fun _ => rfl) (by decide +kernel)

/-- On a machine without AVX-512: the base version. -/
theorem five_base (gpr : a.int.gpr = regs 0x2000 20 0x2040 28 plainWord) (rip : a.int.rip = 0x4000b8) :
    Vec.Reaches (plainHost 0 .manual).config footprint (view v₀) (Good (view v₀)) a (memory fiveData stack) :=
  five_good gpr rip (feature_word_true (plain_config (by decide)) 0 fun _ => rfl) (by decide +kernel)

/-- The CPU model calls both machines valid. -/
theorem machines_valid : host.Valid .manual ∧ (plainHost 0 .manual).config.Valid .manual ∧ footprint.Valid :=
  ⟨wide_valid (by decide), plain_config (by decide), footprint_valid⟩

/-! ## An array that is too large -/

/-- 2^60 zeros, with pointers to nothing and an empty feature word: the answer is status 0, and memory is as before but for the
return address that the call pushes. -/
theorem large_refused {h : UserConfig} (gpr : a.int.gpr = regs 0 0x4000000000000000 0 0 0) (rip : a.int.rip = 0x4000b8) :
    Vec.Reaches h footprint (view v₀) (fun b mem => b.int.rip = 0x4000bd ∧ b.int.gpr.get .rdx = 0 ∧ b.int.gpr.get .rax = 0 ∧
      ∀ c : Nat, ¬ (0x3000 ≤ c ∧ c < 0x3008) → mem.get c = (memory data stack).get c) a (memory data stack) := by
  have size : (Array.replicate (2 ^ 60) (0 : UInt32)).size = 2 ^ 60 := Array.size_replicate
  have big : ¬ Runs (Array.replicate (2 ^ 60) 0) a := fun r => by have := r.1; omega
  have slot_at : slot true a = 0x3000#64 := by
    rw [slot, gpr]; show 0x3008#64 - 8#64 = 0x3000#64; decide
  refine (from_call (back := 0) (xs := Array.replicate (2 ^ 60) 0) rip ⟨?_, ?_, fun r => absurd r big, fun r => absurd r big,
    fun r => absurd r big, fun r => absurd r big, fun r => absurd r big, by rw [slot_at]; decide, by rw [slot_at]; decide,
    fun _ i hi => ?_, fun e => nomatch e⟩).trans fun b mem ⟨s, r, _⟩ => .done ⟨r, ?_, ?_, fun c hc => ?_⟩
  · rw [size, gpr]; rfl
  · rw [gpr]; exact ⟨fun f w => absurd BitVec.zero_and w, fun w => absurd BitVec.zero_and w⟩
  · rw [slot_at]
    refine writable (.inr ?_)
    show (0x3000#64 + BitVec.ofNat 64 i).toNat / 4096 = 3
    simp; omega
  · rw [s.status, ite_eq_right big]
  · rw [s.pointer, ite_eq_right big]
  · refine s.memory c (fun r => absurd r big) fun _ i hi l => hc ?_
    replace l : pageMap.space.lookup .write ((0x3000#64).toNat + i) = some c := slot_at ▸ l
    have : @Eq Nat c (0x3000 + i) := (lookup_eq.1 l).2
    omega

end Entry
