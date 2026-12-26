import Entry.Call
import Entry.FilterProof
import Entry.Spec

/-!
# The machine code computes the user's function

The function is `multiplesOf3` of `Spec.lean`, an ordinary Lean function on `Array UInt32`. `multiplesOf3_correct` speaks about
the bytes of the final file, the registers and the memory at the call, and `multiplesOf3 xs`; no kernel, no `K.denote`
and no `inBounds` is left in it.

**Where the proof stops.** The theorem begins at the call instruction and ends at the instruction after it. Outside it, and
so for the runtime or a caller to guarantee:

* `ArrayCall`: that the elements lie in memory as 32-bit little-endian words, one after the other. A Lean `Array UInt32`
  is an array of boxed values, so somebody has to unpack it, or the program has to use a flat array.
* The allocation of the output buffer, 8 bytes longer than the input, its release, and the object header of the result.
  A failed allocation has to be dealt with before the call.
* Reference counts: that nobody writes to the input or frees it during the call.
* The feature word: the program has to make it once at its start, from CPUID and XGETBV, so that `FeatureWordTrue` is true.
  `Feature.lean` proves that for a word made from the answers of CPUID and from XCR0.
* What to do with status 0: the caller has to call the ordinary compiled function.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result)
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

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

variable {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}

/-- The buffer: 4 bytes for each element of the input, and 8 for the count. -/
def Space (xs : Array UInt32) (a : Vec.Registers) (q : U64) : Prop :=
  ∃ i, i < 4 * xs.size + 8 ∧ q = a.int.gpr.get .rdx + BitVec.ofNat 64 i

/-- When the entry runs: fewer than 2^60 elements, and SSE2 and CMOV in the feature word. -/
def Runs (xs : Array UInt32) (a : Vec.Registers) : Prop := xs.size < 2 ^ 60 ∧ a.int.gpr.get .r8 &&& 3#64 = 3#64

instance (xs : Array UInt32) (a : Vec.Registers) : Decidable (Runs xs a) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the caller must do, in terms of registers and memory only: RDI is the address of the elements, RSI their size in
bytes, RDX the address of the buffer, R8 the feature word. (RCX, the size of the buffer, is not read.) The elements and the
buffer matter only if the entry runs. `call`: the branch is a `call`; else a tail `jmp`, and `back` is the return address on the
stack. -/
structure ArrayCall (h : UserConfig) (fp : Footprint) (v : View) (call : Bool) (back : U64) (xs : Array UInt32)
    (a : Vec.Registers) (mem : Contents) : Prop where
  size : (a.int.gpr.get .rsi).toNat = 4 * xs.size
  feature : FeatureWordTrue h (a.int.gpr.get .r8)
  elements : Runs xs a → ∀ i (hi : i < xs.size),
    rdN (X86Lower.flat v mem) (a.int.gpr.get .rdi + BitVec.ofNat 64 (4 * i)) 4 = xs[i].toNat
  /-- The elements are readable, and neither the buffer nor the push of the return address touches them. -/
  readable : Runs xs a → ∀ i, i < 4 * xs.size → let q := a.int.gpr.get .rdi + BitVec.ofNat 64 i
    Readable fp v q ∧ ¬ Space xs a q ∧ Unpushed call a v q.toNat ∧
      ∀ q' c, Space xs a q' → v.kernel.space.lookup .write q'.toNat = some c → v.kernel.space.lookup .read q.toNat ≠ some c
  buffer : Runs xs a → ∀ q, Space xs a q → Writable fp v q
  /-- The buffer has no byte twice. -/
  once : Runs xs a → ∀ q q' c, Space xs a q → v.kernel.space.lookup .write q.toNat = some c → Space xs a q' →
    v.kernel.space.lookup .read q'.toNat = some c → q' = q
  /-- A store into the buffer does not reach the return address. -/
  slotClear : Runs xs a → ∀ i, i < 8 → ∀ q c, Space xs a q → v.kernel.space.lookup .write q.toNat = some c →
    v.kernel.space.lookup .read ((slot call a).toNat + i) ≠ some c
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  tail : call = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

theorem guard_flat {xs : Array UInt32} (h : 4 * xs.size < 2 ^ 64) :
    filterPlan.guard.holds [.bytes (flat xs)] = decide (xs.size < 2 ^ 60) := by
  show ((BitVec.ofNat 64 (flat xs).size).ult 0x4000000000000000#64 && true) = _
  rw [Bool.and_true, BitVec.ult, size_flat, small h, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  show 4 * xs.size < 4611686018427387904 ↔ _
  omega

theorem runs_flat {xs : Array UInt32} (h : 4 * xs.size < 2 ^ 64) :
    filterPlan.runs [.bytes (flat xs)] a.int.gpr = decide (Runs xs a) := by
  rw [Plan.runs, guard_flat h, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact and_congr_right fun _ => beq_iff_eq

theorem outSize_flat {xs : Array UInt32} (h : xs.size < 2 ^ 60) :
    (filterBase.outSize [.bytes (flat xs)]).toNat = 4 * xs.size + 8 := by
  show ((BitVec.ofNat 64 (flat xs).size >>> 2) <<< 2 + 8#64).toNat = _
  rw [size_flat, show (BitVec.ofNat 64 (4 * xs.size) >>> 2) <<< 2 = BitVec.ofNat 64 (4 * xs.size) from by
    have := size_words (b := flat xs) (by rw [size_flat]; omega)
    rwa [size_flat, Nat.mul_div_cancel_left _ (by decide)] at this, ← BitVec.ofNat_add, small (by omega)]

theorem ArrayCall.ready {xs : Array UInt32} (s : ArrayCall h fp v call back xs a mem) :
    Ready filterPlan [.bytes (flat xs)] h fp v call back a mem := by
  have h64 : 4 * xs.size < 2 ^ 64 := s.size ▸ (a.int.gpr.get .rsi).isLt
  have hs : filterPlan.runs [.bytes (flat xs)] a.int.gpr = true → Runs xs a := fun g => by
    rw [runs_flat h64] at g; exact of_decide_eq_true g
  have space : Runs xs a → ∀ q, Buffer filterBase [.bytes (flat xs)] a.int.gpr q → Space xs a q := by
    rintro h1 q ⟨i, hi, e⟩
    exact ⟨i, outSize_flat h1.1 ▸ hi, e⟩
  refine ⟨.bytes (s.size.trans (size_flat xs).symm) .nil, s.feature, fun g => ?_, fun g q hq => s.buffer (hs g) q (space (hs g) q hq),
    fun g q q' c hq l hq' => s.once (hs g) q q' c (space (hs g) q hq) l (space (hs g) q' hq'),
    fun g i hi q c hq => s.slotClear (hs g) i hi q c (space (hs g) q hq), s.slotLow, s.slotAligned, s.push, s.tail⟩
  refine .bytes ?_ (holds_flat (s.elements (hs g))) (fun i hi => ?_) .nil
  · apply BitVec.eq_of_toNat_eq
    rw [size_flat, small h64]; exact s.size
  · obtain ⟨r, n, u, c⟩ := s.readable (hs g) i (size_flat xs ▸ hi)
    exact ⟨⟨⟨r, fun q x hq => c q x (space (hs g) q hq)⟩, u⟩, fun hb => n (space (hs g) _ hb)⟩

/-! ## The answer -/

/-- After the call: either status 1 and the elements and the size of `multiplesOf3 xs` are in the buffer, or status 0; and no
other byte of memory has changed, but for the return address that `call` pushes. -/
structure Answer (v : View) (call : Bool) (xs : Array UInt32) (a : Vec.Registers) (mem : Contents) (b : Vec.Registers)
    (mem' : Contents) : Prop where
  status : b.int.gpr.get .rdx = if Runs xs a then 1 else 0
  pointer : b.int.gpr.get .rax = if Runs xs a then a.int.gpr.get .rdx else 0
  count : Runs xs a → rdN (X86Lower.flat v mem') (a.int.gpr.get .rdx + BitVec.ofNat 64 (4 * xs.size)) 8 = (multiplesOf3 xs).size
  elements : Runs xs a → ∀ i (hi : i < (multiplesOf3 xs).size),
    rdN (X86Lower.flat v mem') (a.int.gpr.get .rdx + BitVec.ofNat 64 (4 * i)) 4 = (multiplesOf3 xs)[i].toNat
  memory : ∀ c, (Runs xs a → ∀ q, Space xs a q → v.kernel.space.lookup .write q.toNat ≠ some c) →
    (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) → mem'.get c = mem.get c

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

theorem answer_of {xs : Array UInt32} {site : Nat} (s : ArrayCall h fp v call back xs a mem)
    (d : Done filterPlan [.bytes (flat xs)] v call site back a mem b mem') : Answer v call xs a mem b mem' := by
  have h64 : 4 * xs.size < 2 ^ 64 := s.size ▸ (a.int.gpr.get .rsi).isLt
  have g := runs_flat (a := a) h64
  have yes : Runs xs a → b.int.gpr.get .rax = a.int.gpr.get .rdx ∧
      LeanNative.Loop.Mach.Holds (X86Lower.flat v mem') (a.int.gpr.get .rdx) (filtered (flat xs)) := fun r => by
    have := d.run (g.trans (decide_eq_true r))
    rwa [show filterPlan.base.denote [.bytes (flat xs)] = _ from (base_run (by rw [size_flat]; have := r.1; omega)).2] at this
  have hl := size_filter_le xs
  refine ⟨?_, ?_, fun r => ?_, fun r i hi => ?_, fun c hq hp => d.memory c (fun e q hb => ?_) hp⟩
  · rw [d.status, g]
    by_cases r : Runs xs a <;> simp only [r, decide_true, decide_false, ite_true, ite_false] <;> rfl
  · by_cases r : Runs xs a
    · rw [ite_eq_left r]; exact (yes r).1
    · rw [ite_eq_right r]; exact d.notRun (g.trans (decide_eq_false r))
  · obtain ⟨z, c, w⟩ := filtered_flat xs r.1
    exact ((yes r).2.read 8 _ (by omega)).trans c
  · obtain ⟨z, c, w⟩ := filtered_flat xs r.1
    exact ((yes r).2.read 4 _ (by omega)).trans (w i hi)
  · have r : Runs xs a := of_decide_eq_true (g.symm.trans e)
    obtain ⟨i, hi, e⟩ := hb
    exact hq r q ⟨i, outSize_flat r.1 ▸ hi, e⟩

/-- **From the final file to the user's function.** `file` is a program or library that `Image.check` accepts, with `code`
as its function `name`, and `code` is accepted by the checker of the entry. The file is loaded, and the CPU is at one of the
call sites with an array as `ArrayCall` says. Then every execution returns to the caller, keeps the registers, the stack
pointer and the memory of the caller as `Done` says, and has the result of `multiplesOf3`, or status 0. -/
theorem multiplesOf3_correct {f g : Found} {file name code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check filterPlan f g (bits code) = true) (hk : Image.check file name code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P n : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view n m)
    {site : Nat} (hs : site ∈ rep.sites) (hm : Agree (Used (n + rep.addr) code.size (n + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (n + site)) {xs : Array UInt32}
    (s : ArrayCall h fp v (isCall m (n + site)) back xs a mem) :
    Vec.Reaches h fp v (fun b mem' => Answer v (isCall m (n + site)) xs a mem b mem' ∧
      Done filterPlan [.bytes (flat xs)] v (isCall m (n + site)) (n + site) back a mem b mem') a mem :=
  (call_correct (r := filterRule) hc hk hv hl hs hm rip s.ready).trans fun _ _ d => .done ⟨answer_of s d, d⟩

/-- **The same for a function `prog` of a program**, from the equation that `build-exe` proves for it and the kernel checks
(`Gate.lean`): status 1 and the elements and the size of `prog xs` are in the buffer, or status 0. -/
theorem program_correct {prog : Array UInt32 → Array UInt32} (e : prog = multiplesOf3)
    {f g : Found} {file name code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check filterPlan f g (bits code) = true) (hk : Image.check file name code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P n : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view n m)
    {site : Nat} (hs : site ∈ rep.sites) (hm : Agree (Used (n + rep.addr) code.size (n + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (n + site)) {xs : Array UInt32}
    (s : ArrayCall h fp v (isCall m (n + site)) back xs a mem) :
    Vec.Reaches h fp v (fun b mem' =>
      b.int.gpr.get .rdx = (if Runs xs a then 1 else 0) ∧
      (Runs xs a →
        rdN (X86Lower.flat v mem') (a.int.gpr.get .rdx + BitVec.ofNat 64 (4 * xs.size)) 8 = (prog xs).size ∧
        ∀ i (hi : i < (prog xs).size),
          rdN (X86Lower.flat v mem') (a.int.gpr.get .rdx + BitVec.ofNat 64 (4 * i)) 4 = (prog xs)[i].toNat) ∧
      Done filterPlan [.bytes (flat xs)] v (isCall m (n + site)) (n + site) back a mem b mem') a mem := by
  subst e
  exact (multiplesOf3_correct hc hk hv hl hs hm rip s).trans fun _ _ d =>
    .done ⟨d.1.status, fun r => ⟨d.1.count r, d.1.elements r⟩, d.2⟩

end Entry
