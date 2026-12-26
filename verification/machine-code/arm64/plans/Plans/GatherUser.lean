import Entry.User
import Plans.GatherPlan
import Plans.Moved
import Plans.EmitUser

/-!
# The machine code computes the user's function, for every loop with a number as its result

`mixed_correct` is `emit_correct` of `EmitUser.lean` for functions that equal `total g i` or `joined op g i`. The elements are read where Lean
has them: each is a word of 8 bytes that holds `2 * v + 1`. That is so for `UInt8`, `UInt16` and `UInt32`, not for `UInt64`.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result)

variable {α β : Type} {n m : Nat} [Word α n] [Word β m]

theorem holds_boxed (h : n ≤ 32) {f : LeanNative.Loop.Mach.FlatMem} {p : BitVec 64} {xs : Array α}
    (hf : ∀ i (hi : i < xs.size), rdN f (p + BitVec.ofNat 64 (8 * i)) 8 = tagged xs[i]) : LeanNative.Loop.Mach.Holds f p (boxed xs) := by
  intro j hj
  rw [size_boxed] at hj
  have hi : j / 8 < xs.size := by omega
  have := holds_of_read 8 _ _ ((hf _ hi).trans (read_boxed h xs hi).symm) (j % 8) (by omega)
  rwa [LeanNative.Loop.Mach.add_ofNat, show 8 * (j / 8) + j % 8 = j by omega] at this

/-! ## The call -/

/-- What the caller must do: x0 is the address of the array object, x1 the size of its slots in bytes, x2 the feature word. -/
structure WordCall (cpu : Cpu) (xs : Array α) (s : St) : Prop where
  running : s.status = .Running
  size : (s.regs.regs 1#5).toNat = 8 * xs.size
  feature : FeatureWordTrue cpu (s.regs.regs 2#5)
  slots : ∀ i (h : i < xs.size), rdN s.mem.read8 (s.regs.regs 0#5 + BitVec.ofNat 64 (24 + 8 * i)) 8 = tagged xs[i]
  readable : ∀ i, i < 8 * xs.size → (s.mem.perm (s.regs.regs 0#5 + BitVec.ofNat 64 (24 + i))).r = true

/-- From the object to its slots. -/
def wordMoves : Moves := [(0, 24)]

/-- After the return to `ret`: status 1 and `r` in the low `m` bits of x0. For `m < 64` nothing is said about the bits above them, which need not
be zero: the caller must take the low `m` bits only. The entry has run in every case. Memory is as before, and the registers
are as the procedure call standard says. -/
structure WordAnswer (r : β) (s : St) (ret : BitVec 64) (u : St) : Prop where
  running : u.status = .Running
  pc : u.pc = ret
  status : u.regs.regs 1#5 = 1
  result : (u.regs.regs 0#5).setWidth m = Word.bits r
  memory : ∀ a, u.mem.perm a = s.mem.perm a ∧ u.mem.cells a = s.mem.cells a
  sp : u.sp = s.sp
  saved : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 29 → u.regs.regs r = s.regs.regs r
  savedD : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat ≤ 15 →
    (u.vregs.regs r).setWidth 64 = (s.vregs.regs r).setWidth 64

variable {name : String} {op : Mix} {g : Term m .word} {i : Nat} {way : Shape ⊕ Words} {sve : Option Shape} {cpu : Cpu} {xs : Array α} {s u : St} {p : Plan}

theorem word_reg (s : St) : (moved wordMoves s).regs.regs 0#5 = s.regs.regs 0#5 + BitVec.ofNat 64 24 ∧
    (moved wordMoves s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (moved wordMoves s).regs.regs 2#5 = s.regs.regs 2#5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [wordMoves, moved, x, CpuState.writeReg64, CpuState.readReg64, CpuState.advancePC, RegFile.write, RegFile.read]

theorem WordCall.called (hn : n ≤ 32) (h : WordCall cpu xs s) :
    Called cpu (mixTask n op g i) [.bytes (boxed xs)] (moved wordMoves s) := by
  have h64 : 8 * xs.size < 2 ^ 64 := h.size ▸ (s.regs.regs 1#5).isLt
  obtain ⟨r0, r1, r2⟩ := word_reg s
  obtain ⟨fm, fr, -⟩ := moved_facts wordMoves s
  have no : ∀ a, ¬ Buffer (mixTask n op g i) [.bytes (boxed xs)] (moved wordMoves s) a := fun a ⟨j, hj, _⟩ => Nat.not_lt_zero j hj
  refine ⟨fr.trans h.running, ?_, ?_, fun _ => ?_, fun _ a ha => absurd ha (no a)⟩
  · exact .bytes ((congrArg BitVec.toNat r1).trans (h.size.trans (size_boxed xs).symm)) .nil
  · show FeatureWordTrue cpu ((moved wordMoves s).regs.regs 2#5); rw [r2]; exact h.feature
  · have e0 : ArmLower.rg (moved wordMoves s) 0 = s.regs.regs 0#5 + BitVec.ofNat 64 24 := r0
    rw [fm]
    refine .bytes ?_ (holds_boxed hn fun i hi => ?_) (fun i hi => ?_) .nil
    · apply BitVec.eq_of_toNat_eq
      rw [size_boxed, small h64]; exact (congrArg BitVec.toNat r1).trans h.size
    · rw [e0, LeanNative.Loop.Mach.add_ofNat]; exact h.slots i hi
    · refine ⟨?_, no _⟩
      rw [e0, LeanNative.Loop.Mach.add_ofNat]
      exact h.readable i (size_boxed xs ▸ hi)

theorem word_answer (hz : n ≤ 32 ∧ n ≤ m ∧ m ≤ 64 ∧ 0 < m) {ret : BitVec 64}
    (hu : Returned (mixTask n op g i) [.bytes (boxed xs)] (moved wordMoves s) ret u) :
    WordAnswer (mixed op g i xs : β) s ret u := by
  obtain ⟨hn, nm, hm, h0⟩ := hz
  have no : ∀ a, ¬ Buffer (mixTask n op g i) [.bytes (boxed xs)] (moved wordMoves s) a := fun a ⟨j, hj, _⟩ => Nat.not_lt_zero j hj
  obtain ⟨fm, -, fsp, fv, -⟩ := moved_facts wordMoves s
  obtain ⟨_, ⟨v, rfl⟩, hr⟩ := hu.run rfl (boxed xs) rfl (slots_boxed hn xs)
  rw [size_boxed, Nat.mul_div_cancel_left _ (by decide)] at hr
  refine ⟨hu.running, hu.pc, hu.status, ?_, fun a => ?_, hu.sp.trans fsp,
    fun r h1 h2 => (hu.saved r h1 h2).trans (moved_other (by omega) _ s (by decide)), by rw [← fv]; exact hu.savedD⟩
  · rw [hr]; exact gathered_mixed op hn nm hm h0 g i v xs
  · rw [← fm]; exact ⟨(hu.memory a).1, (hu.memory a).2 fun hb => no a hb.2⟩

/-- **From the final file to the user's function**, for any sum, minimum, maximum and fold of bits with any body, as `emit_correct`: every
execution from a call site returns to the caller with the number `prog xs`. The theorem needs `n ≤ 32`, `n ≤ m` and `0 < m ≤ 64` for elements of
`n` bits and a result of `m` bits; `mixPlan` gives a plan only then (`mixPlan_sizes`). -/
theorem mixed_correct {prog : Array α → β} (e : ∀ xs, prog xs = mixed op g i xs)
    (hp : mixPlan name n op g i way sve = some p) {f k : Found} {file fn code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : checkMoved wordMoves (Keep.check p f k) (Installed.bits code) = true)
    (hk : Image.check file fn code callers = .ok rep) (hv : rep.view.machine = .aarch64) {P b : Nat} {l : Image.Memory}
    (hl : Image.Loaded P file rep.view b l) (cpuProg : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites)
    (hpc : s.pc = BitVec.ofNat 64 (b + site)) (ha : Installed.Agree l s.mem) (hs : WordCall cpu xs s) :
    ∃ call : Bool, Reaches cpu cpuProg
      (WordAnswer (prog xs) s (if call then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  obtain ⟨call, h⟩ := moved_call_correct (fun _ => mix_fits hp) hc hk hv hl cpuProg hsite hpc ha (hs.called (mixPlan_sizes hp).1)
  exact ⟨call, h.mono fun _ hu => e xs ▸ word_answer (mixPlan_sizes hp) hu⟩

end Entry
