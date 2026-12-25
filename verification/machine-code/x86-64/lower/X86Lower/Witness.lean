import X86Lower.Instances
import Kernels.VecExample

/-!
# The hypotheses can be met, and a changed byte is refused

A concrete machine: code in page 1, input and output in page 2, the stack in page 3, no reliance on any
state of the kernel but the page table. The CPU model calls it valid.
-/

namespace X86Lower

open X86 X86.User X86.User.Linux Kernels Programs LeanNative.Loop.Mach
open LeanNative.Loop hiding St
open Kernels.AddConst (pageMap apart on_page footprint_valid)

abbrev fp : Footprint := AddConst.footprint
abbrev host : UserConfig := (wideHost 0).config

/-- Any state of the kernel, with these pages. -/
abbrev view (v₀ : View) : View := { v₀ with kernel.pages := pageMap }

/-- Memory with `code`, `data` and the return address. -/
def contents (code data : List Byte) (ret : U64) : Contents := .ofFn fun a =>
  if a / 4096 = 1 then code.getD (a - 4096) 0#8
  else if a / 4096 = 2 then data.getD (a - 8192) 0#8 else ret.toBytes.getD (a - 12288) 0#8

/-- The registers of a call with `args`. Open registers hold 7. -/
def regs (args : List Nat) : Table Gpr U64 := .ofFn fun g =>
  match g with
  | .rsp => 12288#64
  | .rdi => .ofNat 64 (args.getD 0 7) | .rsi => .ofNat 64 (args.getD 1 7) | .rdx => .ofNat 64 (args.getD 2 7)
  | .rcx => .ofNat 64 (args.getD 3 7) | .r8 => .ofNat 64 (args.getD 4 7) | .r9 => .ofNat 64 (args.getD 5 7)
  | _ => 7#64

variable {k : K} {xs : List LeanNative.Loop.Arg} {code data : List Byte} {ret : U64} {v₀ : View} {a : Vec.Registers} {args : List Nat}

theorem readable {p : BitVec 64} (h : p.toNat / 4096 = 2) : Readable fp (view v₀) p :=
  ⟨by omega, (((on_page (n := 2) (kind := .read) (m := .ofFn fun _ => 0#8) (offset := p.toNat - 8192) (bytes := [0#8]) (by decide)
    (by simp; omega) (by simp)).byte 0 0#8 rfl).elim fun x h' =>
      ⟨x, by rw [show 2 * 4096 + (p.toNat - 8192) + 0 = p.toNat by omega] at h'; exact h'.1, trivial⟩)⟩

theorem writable {p : BitVec 64} (h : p.toNat / 4096 = 2) : Writable fp (view v₀) p :=
  ⟨readable h, (((on_page (n := 2) (kind := .write) (m := .ofFn fun _ => 0#8) (offset := p.toNat - 8192) (bytes := [0#8])
    (by decide) (by simp; omega) (by simp)).byte 0 0#8 rfl).elim fun x h' =>
      ⟨x, by rw [show 2 * 4096 + (p.toNat - 8192) + 0 = p.toNat by omega] at h'; exact ⟨h'.1, trivial, h'.2.2.2⟩⟩)⟩

theorem flat_data {p : BitVec 64} (h : p.toNat / 4096 = 2) :
    flat (view v₀) (contents code data ret) p = data.getD (p.toNat - 8192) 0#8 := by
  have ⟨x, h1, _⟩ := (readable (v₀ := v₀) h).2
  rw [flat, h1]
  have e : x = p.toNat := AddConst.lookup_same h1
  subst e
  simp [contents, h]

/-- What is left to show for a call of small code. -/
theorem call_ok {features : List Feature} (gpr : a.int.gpr = regs args) (rip : a.int.rip = 4096#64)
    (small : code.length ≤ 4096) (low : ret.toNat < 2 ^ 47)
    (hargs : Args (Readable fp (view v₀)) (Buffer k xs (regs args)) (argOf (regs args))
      (flat (view v₀) (contents code data ret)) 0 k.params xs)
    (hbuf : ∀ p, Buffer k xs (regs args) p → p.toNat / 4096 = 2)
    (cpu : ∀ j, features.all (host.cfg.cpu j).has = true) :
    Before k features xs code host fp (view v₀) 4096 ret a (contents code data ret) where
  text := on_page (n := 1) (offset := 0) (by decide) (by omega) fun k lt => by
    have e : (1 * 4096 + 0 + k) / 4096 = 1 := by omega
    simp only [contents, Table.get_ofFn, e]
    rw [show 1 * 4096 + 0 + k - 4096 = k by omega]; rfl
  textLow := by omega
  rip := rip
  args := gpr ▸ hargs
  buffer p hp := by
    rw [gpr] at hp ⊢
    have h := hbuf p hp
    refine ⟨writable h, .inr (by omega), .inl ?_⟩
    show _ < (12288#64 : U64).toNat
    simp; omega
  slot := by
    rw [gpr]
    refine on_page (n := 3) (offset := 0) (by decide) (by rw [size_toBytes]; decide) fun k lt => ?_
    rw [size_toBytes] at lt
    have e : (3 * 4096 + 0 + k) / 4096 = 3 := by omega
    simp only [contents, Table.get_ofFn, e]
    rw [show 3 * 4096 + 0 + k - 12288 = k by omega]; rfl
  slotLow := by rw [gpr]; exact (by decide : (12288#64 : U64).toNat < 2 ^ 47)
  slotAligned := by rw [gpr]; exact (by decide : (12288#64 : U64).toNat % 8 = 0)
  retLow := low
  apart := AddConst.apart
  cpu := cpu

theorem machine_valid : host.Valid .manual ∧ fp.Valid := ⟨wide_valid (by decide), footprint_valid⟩

/-! ## The array 5, 7, 11 -/

def threeWords : ByteArray := ⟨#[5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]⟩

def bytes (b : ByteArray) : List Byte := b.data.toList.map (·.toBitVec)

theorem sum_before (gpr : a.int.gpr = regs [0x2000, 24]) (rip : a.int.rip = 4096#64) (low : ret.toNat < 2 ^ 47) :
    Before sumK (features sumK) [.bytes threeWords] sumCode host fp (view v₀) 4096 ret a
      (contents sumCode (bytes threeWords) ret) := by
  have none : ∀ p, ¬ Buffer sumK [.bytes threeWords] (regs [0x2000, 24]) p := fun _ ⟨_, hj, _⟩ =>
    absurd hj (by simp [K.outSize, sumK])
  have at_ : ∀ i, i < 24 → (0x2000#64 + BitVec.ofNat 64 i).toNat = 8192 + i := fun i hi => by simp; omega
  refine call_ok (features := features sumK) gpr rip (by decide +kernel : sumCode.length ≤ 4096) low (.bytes rfl (fun i hi => ?_) (fun i hi => ⟨?_, none _⟩) .nil)
    (fun p hp => absurd hp (none p)) fun _ => by rw [sum_features]; rfl
  · have hi : i < 24 := hi
    refine (flat_data (p := 0x2000#64 + BitVec.ofNat 64 i) (by rw [at_ i hi]; omega)).trans ?_
    rw [at_ i hi, Nat.add_sub_cancel_left]
    revert i; decide +kernel
  · have hi : i < 24 := hi
    exact readable (p := 0x2000#64 + BitVec.ofNat 64 i) (by rw [at_ i hi]; omega)

/-- Every execution from the call returns to `ret` with 23 in RAX. -/
theorem sum_witness (gpr : a.int.gpr = regs [0x2000, 24]) (rip : a.int.rip = 4096#64) (low : ret.toNat < 2 ^ 47) :
    Vec.Reaches host fp (view v₀) (fun b _ => b.int.rip = ret ∧ b.int.gpr.get .rax = 23#64) a
      (contents sumCode (bytes threeWords) ret) :=
  (sum_correct (by decide +kernel) (sum_before gpr rip low)).trans fun b m h => .done ⟨h.rip, by
    have := h.result
    rwa [show sumK.denote [.bytes threeWords] = .word .i64 23#64 by decide +kernel] at this⟩

/-! ## `3 * x + 5` for the u32 words 5, 1, 2^32-1, into a buffer of 12 bytes

The code saves RBX and RBP. The buffer at 0x2040 has other contents before the call. -/

def threeSmall : ByteArray := ⟨#[5, 0, 0, 0, 1, 0, 0, 0, 255, 255, 255, 255]⟩

/-- 20, 8 and 2. -/
def scaled : ByteArray := ⟨#[20, 0, 0, 0, 8, 0, 0, 0, 2, 0, 0, 0]⟩

def scaleArgs : List LeanNative.Loop.Arg := [.bytes threeSmall, .word .i8 5#8]

/-- The byte argument has open upper bits. -/
def scaleRegs : List Nat := [0x2000, 12, 0xabcd05, 0x2040, 12]

def scaleData : List Byte := bytes threeSmall ++ List.replicate 100 0xcc#8

theorem scale_size : (scaleK.outSize scaleArgs).toNat = 12 := by decide +kernel

theorem scale_buffer {p : BitVec 64} (h : Buffer scaleK scaleArgs (regs scaleRegs) p) :
    ∃ i, i < 12 ∧ p = 0x2040#64 + BitVec.ofNat 64 i := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, scale_size ▸ hi, rfl⟩

theorem scale_before (gpr : a.int.gpr = regs scaleRegs) (rip : a.int.rip = 4096#64) (low : ret.toNat < 2 ^ 47) :
    Before scaleK (features scaleK) scaleArgs scaleCode host fp (view v₀) 4096 ret a
      (contents scaleCode scaleData ret) := by
  have at_ : ∀ i, i < 12 → (0x2000#64 + BitVec.ofNat 64 i).toNat = 8192 + i := fun i hi => by simp; omega
  have out_ : ∀ i, i < 12 → (0x2040#64 + BitVec.ofNat 64 i).toNat = 8256 + i := fun i hi => by simp; omega
  refine call_ok (features := features scaleK) gpr rip (by decide +kernel : scaleCode.length ≤ 4096) low
    (.bytes rfl (fun i hi => ?_) (fun i hi => ⟨?_, fun hp => ?_⟩) (.word (by show (0xabcd05#64).setWidth 8 = 5#8; decide) .nil))
    (fun p hp => ?_) fun _ => by rw [scale_features]; kernel_rfl
  · have hi : i < 12 := hi
    refine (flat_data (p := 0x2000#64 + BitVec.ofNat 64 i) (by rw [at_ i hi]; omega)).trans ?_
    rw [at_ i hi, Nat.add_sub_cancel_left]
    revert i; decide +kernel
  · have hi : i < 12 := hi
    exact readable (p := 0x2000#64 + BitVec.ofNat 64 i) (by rw [at_ i hi]; omega)
  · have hi : i < 12 := hi
    obtain ⟨j, hj, e⟩ := scale_buffer hp
    have := (at_ i hi).symm.trans ((congrArg BitVec.toNat e).trans (out_ j hj))
    omega
  · obtain ⟨j, hj, rfl⟩ := scale_buffer hp
    rw [out_ j hj]; omega

/-- Every execution from the call returns to `ret` with 20, 8 and 2 in the buffer, whose address is in RAX. -/
theorem scale_witness (gpr : a.int.gpr = regs scaleRegs) (rip : a.int.rip = 4096#64) (low : ret.toNat < 2 ^ 47) :
    Vec.Reaches host fp (view v₀) (fun b m => b.int.rip = ret ∧ b.int.gpr.get .rax = 0x2040#64 ∧
      Mach.Holds (flat (view v₀) m) 0x2040#64 scaled) a (contents scaleCode scaleData ret) :=
  (scale_correct (by decide +kernel) (scale_before gpr rip low)).trans fun b m h => .done ⟨h.rip, by
    have := h.result
    rw [show scaleK.denote scaleArgs = .buf scaled by decide +kernel, gpr] at this
    exact this⟩

/-! ## Changed bytes -/

/-- One changed bit, in any byte of the array sum. `test/Tamper.lean` changes the bytes of all examples. -/
theorem mutants_refused : (List.range sumCode.length).all (fun i => (List.range 8).all fun j =>
    !check sumK (search sumK) (sumCode.set i (sumCode.getD i 0 ^^^ (1#8 <<< j)))) = true := by decide +kernel

end X86Lower
