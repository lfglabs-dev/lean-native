import Entry.Call
import Entry.Rule
import Entry.FilterProof

/-!
# The machine code computes the user's function

The function is `multiplesOf3` below, an ordinary Lean function on `Array UInt32`. `multiplesOf3_correct` speaks about
the bytes of the final file, the registers and the memory at the call, and `multiplesOf3 xs`; no kernel, no `K.denote`
and no `inBounds` is left in it.

**Where the proof stops.** The theorem begins at the call instruction and ends at the instruction after it. Outside it, and
so for the runtime or a caller to guarantee:

* `ArrayCall`: that the elements lie in memory as 32-bit little-endian words, one after the other. A Lean `Array UInt32`
  is an array of boxed values, so somebody has to unpack it, or the program has to use a flat array.
* The allocation of the output buffer, 8 bytes longer than the input, its release, and the object header of the result.
  A failed allocation has to be dealt with before the call.
* Reference counts: that nobody writes to the input or frees it during the call.
* The feature word: it must come from the kernel (`AT_HWCAP` of the auxiliary vector), so that `FeatureWordTrue` is true.
* What to do with status 0: the caller has to call the ordinary compiled function.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result Span)

/-- **The user's function.** -/
def multiplesOf3 (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 3 == 0)

/-! ## The array as bytes -/

def flat (xs : Array UInt32) : ByteArray := packed (4 * xs.size) (xs.toList.map (·.toBitVec))

theorem size_flat (xs : Array UInt32) : (flat xs).size = 4 * xs.size := size_packed _ _

theorem wordAt_flat (xs : Array UInt32) {i : Nat} (h : i < xs.size) : wordAt (flat xs) i = xs[i].toBitVec := by
  rw [flat, wordAt_packed (by simp) (by simpa using h)]
  simp

theorem test3_user (x : UInt32) : test3 x.toBitVec = (x % 3 == 0) := by
  rw [test3_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt32.toNat_inj, UInt32.toNat_mod, UInt32.toNat_toBitVec,
    UInt32.toNat_ofNat, UInt32.toNat_ofNat]

theorem wordsOf_flat (xs : Array UInt32) : wordsOf (flat xs) xs.size = xs.toList.map (·.toBitVec) := by
  apply List.ext_getElem
  · simp [wordsOf]
  · intro i h1 h2
    simp only [wordsOf, List.getElem_map, List.getElem_range]
    exact wordAt_flat xs (by simpa using h2)

theorem filter_words {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool) (h : ∀ x, p (f x) = q x) (l : List α) :
    (l.map f).filter p = (l.filter q).map f := by
  rw [List.filter_map, show p ∘ f = q from funext h]

theorem kept_flat (xs : Array UInt32) : kept (flat xs) xs.size = (multiplesOf3 xs).toList.map (·.toBitVec) := by
  rw [multiplesOf3, Array.toList_filter]
  exact (congrArg (List.filter test3) (wordsOf_flat xs)).trans (filter_words _ _ _ test3_user _)

/-! ## Bytes and words -/

theorem holds_of_read {m : LeanNative.Loop.Mach.FlatMem} {b : ByteArray} (n : Nat) : ∀ (p : BitVec 64) (o : Nat),
    rdN m p n = readLE b o n → ∀ k, k < n → m (p + BitVec.ofNat 64 k) = (getB b (o + k)).toBitVec := by
  induction n with
  | zero => intro _ _ _ k hk; omega
  | succ n ih =>
    intro p o h k hk
    rw [rdN, readLE] at h
    have h1 := (m p).isLt
    have h2 : (getB b o).toNat < 256 := (getB b o).toNat_lt
    match k with
    | 0 =>
      rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p]
      apply BitVec.eq_of_toNat_eq
      show (m p).toNat = (getB b o).toNat
      omega
    | k + 1 =>
      have := ih (p + 1) (o + 1) (by omega) k (by omega)
      rw [show o + (k + 1) = o + 1 + k by omega, ← this, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        LeanNative.Loop.Mach.add_ofNat, Nat.add_comm]

theorem holds_flat {m : LeanNative.Loop.Mach.FlatMem} {p : BitVec 64} {xs : Array UInt32}
    (h : ∀ i (hi : i < xs.size), rdN m (p + BitVec.ofNat 64 (4 * i)) 4 = xs[i].toNat) :
    LeanNative.Loop.Mach.Holds m p (flat xs) := by
  intro j hj
  rw [size_flat] at hj
  have hi : j / 4 < xs.size := by omega
  have r : readLE (flat xs) (4 * (j / 4)) 4 = xs[j / 4].toNat := by
    have := congrArg BitVec.toNat (wordAt_flat xs hi)
    rw [wordAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LeanNative.Loop.Mach.readLE_lt _ 4 _)] at this
    exact this
  have := holds_of_read 4 _ _ ((h _ hi).trans r.symm) (j % 4) (by omega)
  rwa [LeanNative.Loop.Mach.add_ofNat, show 4 * (j / 4) + j % 4 = j by omega] at this

/-! ## The call -/

/-- The buffer: 4 bytes for each element of the input, and 8 for the count. -/
def Space (xs : Array UInt32) (s : St) (a : BitVec 64) : Prop :=
  ∃ i, i < 4 * xs.size + 8 ∧ a = s.regs.regs 2#5 + BitVec.ofNat 64 i

/-- What the caller must do, in terms of registers and memory only: x0 is the address of the elements, x1 their size in
bytes, x2 the address of the buffer, x4 the feature word. (x3, the size of the buffer, is not read.) Memory matters only
for arrays that the guard lets through. -/
structure ArrayCall (cpu : Cpu) (xs : Array UInt32) (s : St) : Prop where
  running : s.status = .Running
  size : (s.regs.regs 1#5).toNat = 4 * xs.size
  feature : FeatureWordTrue cpu (s.regs.regs 4#5)
  elements : xs.size < 2 ^ 60 → ∀ i (h : i < xs.size), rdN s.mem.read8 (s.regs.regs 0#5 + BitVec.ofNat 64 (4 * i)) 4 = xs[i].toNat
  readable : xs.size < 2 ^ 60 → ∀ i, i < 4 * xs.size →
    (s.mem.perm (s.regs.regs 0#5 + BitVec.ofNat 64 i)).r = true ∧ ¬ Space xs s (s.regs.regs 0#5 + BitVec.ofNat 64 i)
  buffer : xs.size < 2 ^ 60 → ∀ a, Space xs s a →
    (s.mem.perm a).r = true ∧ (s.mem.perm a).w = true ∧ (s.mem.perm a).x = false

theorem guard_flat {xs : Array UInt32} (h : 4 * xs.size < 2 ^ 64) :
    filterPlan.task.guard.holds [.bytes (flat xs)] = decide (xs.size < 2 ^ 60) := by
  show ((BitVec.ofNat 64 (flat xs).size).ult 0x4000000000000000#64 && true) = _
  rw [Bool.and_true, BitVec.ult, size_flat, small h, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  show 4 * xs.size < 4611686018427387904 ↔ _
  omega

theorem outSize_flat {xs : Array UInt32} (h : xs.size < 2 ^ 60) :
    (filterBase.outSize [.bytes (flat xs)]).toNat = 4 * xs.size + 8 := by
  show ((BitVec.ofNat 64 (flat xs).size >>> 2) <<< 2 + 8#64).toNat = _
  rw [size_flat, show (BitVec.ofNat 64 (4 * xs.size) >>> 2) <<< 2 = BitVec.ofNat 64 (4 * xs.size) from by
    have := size_words (b := flat xs) (by rw [size_flat]; omega)
    rwa [size_flat, Nat.mul_div_cancel_left _ (by decide)] at this, ← BitVec.ofNat_add, small (by omega)]

theorem ArrayCall.called {cpu : Cpu} {xs : Array UInt32} {s : St} (h : ArrayCall cpu xs s) :
    Called cpu filterPlan.task [.bytes (flat xs)] s := by
  have h64 : 4 * xs.size < 2 ^ 64 := h.size ▸ (s.regs.regs 1#5).isLt
  have hs : filterPlan.task.guard.holds [.bytes (flat xs)] = true → xs.size < 2 ^ 60 := fun g => by
    rw [guard_flat h64] at g; exact of_decide_eq_true g
  have space : xs.size < 2 ^ 60 → ∀ a, Buffer filterPlan.task [.bytes (flat xs)] s a → Space xs s a := by
    rintro h1 a ⟨i, hi, e⟩
    exact ⟨i, outSize_flat h1 ▸ hi, e⟩
  refine ⟨h.running, .bytes (h.size.trans (size_flat xs).symm) .nil, h.feature, fun g => ?_, fun g a ha =>
    h.buffer (hs g) a (space (hs g) a ha)⟩
  refine .bytes ?_ (holds_flat (h.elements (hs g))) (fun i hi => ?_) .nil
  · apply BitVec.eq_of_toNat_eq
    rw [size_flat, small h64]; exact h.size
  · have := h.readable (hs g) i (size_flat xs ▸ hi)
    exact ⟨this.1, fun hb => this.2 (space (hs g) _ hb)⟩

/-! ## The answer -/

/-- After the call: either status 1 and the elements and the size of `multiplesOf3 xs` are in the buffer, or status 0 and
no byte of memory has changed. -/
def Answer (xs : Array UInt32) (s u : St) : Prop :=
  if xs.size < 2 ^ 60 then
    u.regs.regs 1#5 = 1 ∧ u.regs.regs 0#5 = s.regs.regs 2#5 ∧
      rdN u.mem.read8 (s.regs.regs 2#5 + BitVec.ofNat 64 (4 * xs.size)) 8 = (multiplesOf3 xs).size ∧
      (∀ i (h : i < (multiplesOf3 xs).size),
        rdN u.mem.read8 (s.regs.regs 2#5 + BitVec.ofNat 64 (4 * i)) 4 = (multiplesOf3 xs)[i].toNat) ∧
      ∀ a, ¬ Space xs s a → u.mem.cells a = s.mem.cells a
  else u.regs.regs 1#5 = 0 ∧ u.regs.regs 0#5 = 0 ∧ ∀ a, u.mem.cells a = s.mem.cells a

theorem size_filter_le (xs : Array UInt32) : (multiplesOf3 xs).size ≤ xs.size := Array.size_filter_le

theorem filtered_flat (xs : Array UInt32) (h : xs.size < 2 ^ 60) : (filtered (flat xs)).size = 4 * xs.size + 8 ∧
    readLE (filtered (flat xs)) (4 * xs.size) 8 = (multiplesOf3 xs).size ∧
    ∀ i (hi : i < (multiplesOf3 xs).size), readLE (filtered (flat xs)) (4 * i) 4 = (multiplesOf3 xs)[i].toNat := by
  have e : filtered (flat xs) = writeLE (packed (4 * xs.size + 8) ((multiplesOf3 xs).toList.map (·.toBitVec)))
      (4 * xs.size) 8 (multiplesOf3 xs).size := by
    rw [filtered, size_flat, Nat.mul_div_cancel_left _ (by decide), kept_flat, List.length_map, Array.length_toList]
  have hl := size_filter_le xs
  rw [e]
  refine ⟨by rw [size_writeLE, size_packed], ?_, fun i hi => ?_⟩
  · rw [readLE_writeLE _ _ _ _ (by rw [size_packed]; omega), Nat.mod_eq_of_lt (by omega)]
  · rw [readLE_congr 4 fun j h1 h2 => getB_writeLE_out 8 _ _ _ j (by omega)]
    have := congrArg BitVec.toNat (wordAt_packed (N := 4 * xs.size + 8)
      (l := (multiplesOf3 xs).toList.map (·.toBitVec)) (by simp; omega) (i := i) (by simpa using hi))
    rw [wordAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LeanNative.Loop.Mach.readLE_lt _ 4 _)] at this
    rw [this]; simp

theorem answer_of {cpu : Cpu} {xs : Array UInt32} {s u : St} {ret : BitVec 64} (h : ArrayCall cpu xs s)
    (hu : Returned filterPlan.task [.bytes (flat xs)] s ret u) : Answer xs s u := by
  have h64 : 4 * xs.size < 2 ^ 64 := h.size ▸ (s.regs.regs 1#5).isLt
  have g := guard_flat h64
  rw [Answer]
  split
  · rename_i hs
    rw [decide_eq_true hs] at g
    have hst := hu.status
    rw [g] at hst
    have hr := hu.run g
    have hr : Result (s.regs.regs 2#5) (u.regs.regs 0#5) u.mem.read8 (filterPlan.base.denote [.bytes (flat xs)]) := hr
    rw [show filterPlan.base.denote [.bytes (flat xs)] = _ from (base_run (by rw [size_flat]; omega)).2] at hr
    obtain ⟨h0, hm⟩ := hr
    obtain ⟨z, c, w⟩ := filtered_flat xs hs
    have hl := size_filter_le xs
    refine ⟨hst, h0, (hm.read 8 _ (by omega)).trans c, fun i hi => (hm.read 4 _ (by omega)).trans (w i hi), fun a ha =>
      (hu.memory a).2 fun hb => ha ?_⟩
    obtain ⟨-, i, hi, e⟩ := hb
    exact ⟨i, outSize_flat hs ▸ hi, e⟩
  · rename_i hs
    rw [decide_eq_false hs] at g
    have hst := hu.status
    rw [g] at hst
    exact ⟨hst, hu.notRun g, fun a => (hu.memory a).2 fun hb => by rw [g] at hb; exact Bool.noConfusion hb.1⟩

/-- **From the final file to the user's function.** `file` is a program or library that `Image.check` accepts, with `code`
as its function `name`, and `code` fits the task, with any
kernels in it (`check_fits` gives this for those of the lowering). The file is loaded, and the CPU is at one of the
call sites with an array as `ArrayCall` says. Then every execution returns to the caller, keeps the registers, the stack
pointer and the memory of the caller as `Returned` says, and has the result of `multiplesOf3`, or status 0. -/
theorem multiplesOf3_correct {file name code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (hc : Fits filterPlan.task (Installed.bits code)) (hk : Image.check file name code allowed callers = .ok rep)
    (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view b m)
    (prog : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites) {cpu : Cpu} {xs : Array UInt32} {s : St}
    (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : ArrayCall cpu xs s) :
    ∃ call : Bool, Reaches cpu prog (fun u => Answer xs s u ∧
      Returned filterPlan.task [.bytes (flat xs)] s (if call then s.pc + 4#64 else s.regs.regs 30#5) u) s := by
  obtain ⟨call, h⟩ := call_correct hc hk hv hl prog hsite hpc hm hs.called
  exact ⟨call, h.mono fun u hu => ⟨answer_of hs hu, hu⟩⟩

end Entry
