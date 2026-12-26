import Entry.Call
import Entry.SlotsProof
import Entry.Plans
import Entry.Spec

/-!
# The machine code computes the user's function

The function is `multiplesOf3` of `Spec.lean`, an ordinary Lean function on `Array UInt32`. `multiplesOf3_correct` speaks about
the bytes of the final file, the registers and the memory at the call, and `multiplesOf3 xs`; no kernel, no `K.denote`
and no `inBounds` is left in it. The arguments are two Lean array objects: the code reads the slots of the first one and writes
the size, the capacity and the slots of the second one.

**Where the proof stops.** The theorem begins at the call instruction and ends at the instruction after it. Outside it, and
so for the runtime or a caller to guarantee:

* `ArrayCall`: that the slots lie 24 bytes behind the start of the object, 8 bytes each, little-endian, a number `v` as
  `2 * v + 1`. This is how the runtime of Lean stores an `Array UInt32` on a 64-bit machine; the theorem does not prove that.
* The allocation of the second object, with room for as many slots as the first one has, and its header (the first 8 bytes).
* Reference counts: that nobody writes to the slots of the first object or frees it during the call.
* The feature word: the program has to make it once, from CPUID and XGETBV, so that `FeatureWordTrue` is true.
  `Feature.lean` proves that for a word made from the answers of CPUID and from XCR0.
* What to do with status 0: the caller has to call the ordinary compiled function.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result)
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

/-! ## The slots as bytes -/

/-- How Lean stores a `UInt32` in a slot of an array. -/
def slotOf (x : UInt32) : BitVec 64 := BitVec.ofNat 64 (2 * x.toNat + 1)

theorem slotOf_toNat (x : UInt32) : (slotOf x).toNat = 2 * x.toNat + 1 := small (by have := x.toNat_lt; omega)

/-- The bytes of the slots of `xs`. -/
def flat (xs : Array UInt32) : ByteArray := writeWords (zeros (8 * xs.size)) 0 8 ((xs.toList.map slotOf).map BitVec.toNat)

theorem size_flat (xs : Array UInt32) : (flat xs).size = 8 * xs.size := by rw [flat, size_writeWords, size_zeros]

theorem read_flat (xs : Array UInt32) {i : Nat} (h : i < xs.size) : readLE (flat xs) (8 * i) 8 = 2 * xs[i].toNat + 1 := by
  have := readLE_writeWords 8 ((xs.toList.map slotOf).map BitVec.toNat) (zeros (8 * xs.size)) 0 i (by simpa using h)
    (by simp [size_zeros])
  rw [Nat.zero_add] at this
  rw [flat, this]
  simp only [List.getElem_map, Array.getElem_toList, slotOf_toNat]
  exact Nat.mod_eq_of_lt (by have := xs[i].toNat_lt; omega)

theorem slotAt_flat (xs : Array UInt32) {i : Nat} (h : i < xs.size) : slotAt (flat xs) i = slotOf xs[i] := by
  rw [slotAt, read_flat xs h]; rfl

theorem test3_user (x : UInt32) : test3 (slotOf x) = (x % 3 == 0) := by
  rw [test3_eq, slotOf_toNat, show (2 * x.toNat + 1) / 2 = x.toNat by omega, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq,
    ← UInt32.toNat_inj, UInt32.toNat_mod, UInt32.toNat_ofNat, UInt32.toNat_ofNat]

theorem slotsOf_flat (xs : Array UInt32) : slotsOf (flat xs) xs.size = xs.toList.map slotOf := by
  apply List.ext_getElem
  · simp [slotsOf]
  · intro i h1 h2
    simp only [slotsOf, List.getElem_map, List.getElem_range]
    exact slotAt_flat xs (by simpa using h2)

theorem kept_flat (xs : Array UInt32) : kept (flat xs) xs.size = (multiplesOf3 xs).toList.map slotOf := by
  have t : test3 ∘ slotOf = fun x => x % 3 == 0 := funext fun x => (Function.comp_apply (f := test3)).trans (test3_user x)
  have k : kept (flat xs) xs.size = (slotsOf (flat xs) xs.size).filter test3 := by unfold kept; with_reducible rfl
  have m : (multiplesOf3 xs).toList = xs.toList.filter fun x => x % 3 == 0 := by unfold multiplesOf3; exact Array.toList_filter ..
  rw [k, slotsOf_flat, List.filter_map, t, m]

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
    (h : ∀ i (hi : i < xs.size), rdN m (p + BitVec.ofNat 64 (8 * i)) 8 = 2 * xs[i].toNat + 1) :
    LeanNative.Loop.Mach.Holds m p (flat xs) := by
  intro j hj
  rw [size_flat] at hj
  have hi : j / 8 < xs.size := by omega
  have := holds_of_read 8 _ _ ((h _ hi).trans (read_flat xs hi).symm) (j % 8) (by omega)
  rwa [LeanNative.Loop.Mach.add_ofNat, show 8 * (j / 8) + j % 8 = j by omega] at this

/-! ## The call -/

variable {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}

/-- **A Lean array object at `p`, without its header**: the size, the capacity `cap`, and the slots. -/
structure ArrayAt (m : LeanNative.Loop.Mach.FlatMem) (p : BitVec 64) (cap : Nat) (ys : Array UInt32) : Prop where
  size : rdN m (p + BitVec.ofNat 64 8) 8 = ys.size
  capacity : rdN m (p + BitVec.ofNat 64 16) 8 = cap
  slots : ∀ i (hi : i < ys.size), rdN m (p + BitVec.ofNat 64 (24 + 8 * i)) 8 = 2 * ys[i].toNat + 1

/-- The bytes of the second object that the code may write: all but the header, with one slot for each element of the input. -/
def Space (xs : Array UInt32) (a : Vec.Registers) (q : U64) : Prop :=
  ∃ i, i < 8 * xs.size + 16 ∧ q = a.int.gpr.get .rdx + BitVec.ofNat 64 (8 + i)

/-- When the entry runs: fewer than 2^59 elements, and SSE2 and CMOV in the feature word. -/
def Runs (xs : Array UInt32) (a : Vec.Registers) : Prop := xs.size < 2 ^ 59 ∧ a.int.gpr.get .r8 &&& 3#64 = 3#64

instance (xs : Array UInt32) (a : Vec.Registers) : Decidable (Runs xs a) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the caller must do, in terms of registers and memory only: RDI is the address of the array, RSI the size of its slots in
bytes, RDX the address of the second object, R8 the feature word. (RCX, the size of what may be written, is not read.) The slots and
the second object matter only if the entry runs. `call`: the branch is a `call`; else a tail `jmp`, and `back` is the return
address on the stack. -/
structure ArrayCall (h : UserConfig) (fp : Footprint) (v : View) (call : Bool) (back : U64) (xs : Array UInt32)
    (a : Vec.Registers) (mem : Contents) : Prop where
  size : (a.int.gpr.get .rsi).toNat = 8 * xs.size
  feature : FeatureWordTrue h (a.int.gpr.get .r8)
  slots : Runs xs a → ∀ i (hi : i < xs.size),
    rdN (X86Lower.flat v mem) (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + 8 * i)) 8 = 2 * xs[i].toNat + 1
  /-- The slots are readable, and neither the second object nor the push of the return address touches them. -/
  readable : Runs xs a → ∀ i, i < 8 * xs.size → let q := a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i)
    Readable fp v q ∧ ¬ Space xs a q ∧ Unpushed call a v q.toNat ∧
      ∀ q' c, Space xs a q' → v.kernel.space.lookup .write q'.toNat = some c → v.kernel.space.lookup .read q.toNat ≠ some c
  buffer : Runs xs a → ∀ q, Space xs a q → Writable fp v q
  /-- The second object has no byte twice. -/
  once : Runs xs a → ∀ q q' c, Space xs a q → v.kernel.space.lookup .write q.toNat = some c → Space xs a q' →
    v.kernel.space.lookup .read q'.toNat = some c → q' = q
  /-- A store into the second object does not reach the return address. -/
  slotClear : Runs xs a → ∀ i, i < 8 → ∀ q c, Space xs a q → v.kernel.space.lookup .write q.toNat = some c →
    v.kernel.space.lookup .read ((slot call a).toNat + i) ≠ some c
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  tail : call = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

/-! The registers with the additions of `filterPlan`. -/

theorem moved_rdi : (filterPlan.moved a).int.gpr.get .rdi = a.int.gpr.get .rdi + BitVec.ofNat 64 24 := by
  simp [Plan.moved, movedGpr, filterPlan, abi, Table.get_set']
theorem moved_rsi : (filterPlan.moved a).int.gpr.get .rsi = a.int.gpr.get .rsi := by
  simp [Plan.moved, movedGpr, filterPlan, abi, Table.get_set']
theorem moved_rdx : (filterPlan.moved a).int.gpr.get .rdx = a.int.gpr.get .rdx + BitVec.ofNat 64 8 := by
  simp [Plan.moved, movedGpr, filterPlan, abi, Table.get_set']
theorem moved_r8 : (filterPlan.moved a).int.gpr.get .r8 = a.int.gpr.get .r8 := by
  simp [Plan.moved, movedGpr, filterPlan, abi, Table.get_set']

theorem guard_flat {xs : Array UInt32} (h : 8 * xs.size < 2 ^ 64) :
    filterPlan.guard.holds [.bytes (flat xs)] = decide (xs.size < 2 ^ 59) := by
  show ((BitVec.ofNat 64 (flat xs).size).ult 0x4000000000000000#64 && true) = _
  rw [Bool.and_true, BitVec.ult, size_flat, small h, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  show 8 * xs.size < 4611686018427387904 ↔ _
  omega

theorem runs_flat {xs : Array UInt32} (h : 8 * xs.size < 2 ^ 64) :
    filterPlan.runs [.bytes (flat xs)] (filterPlan.moved a).int.gpr = decide (Runs xs a) := by
  rw [Plan.runs, guard_flat h, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  show ((filterPlan.moved a).int.gpr.get .r8 &&& 3#64 == 3#64) = true ↔ _
  rw [moved_r8]; exact beq_iff_eq

theorem outSize_flat {xs : Array UInt32} (h : xs.size < 2 ^ 59) :
    (filterBase.outSize [.bytes (flat xs)]).toNat = 8 * xs.size + 16 := by
  show ((BitVec.ofNat 64 (flat xs).size >>> 3) <<< 3 + 16#64).toNat = _
  rw [size_slots (by rw [size_flat]; omega), size_flat, Nat.mul_div_cancel_left _ (by decide), ← BitVec.ofNat_add,
    small (by omega)]

theorem space_iff {xs : Array UInt32} (h : xs.size < 2 ^ 59) {q : U64} :
    Buffer filterBase [.bytes (flat xs)] (filterPlan.moved a).int.gpr q ↔ Space xs a q := by
  have e : ∀ i, (filterPlan.moved a).int.gpr.get .rdx + BitVec.ofNat 64 i = a.int.gpr.get .rdx + BitVec.ofNat 64 (8 + i) :=
    fun i => by rw [moved_rdx, LeanNative.Loop.Mach.add_ofNat]
  constructor
  · rintro ⟨i, hi, r⟩; exact ⟨i, outSize_flat h ▸ hi, r.trans (e i)⟩
  · rintro ⟨i, hi, r⟩; exact ⟨i, (outSize_flat h).symm ▸ hi, r.trans (e i).symm⟩

theorem ArrayCall.ready {xs : Array UInt32} (s : ArrayCall h fp v call back xs a mem) :
    Ready filterPlan [.bytes (flat xs)] h fp v call back (filterPlan.moved a) mem := by
  have h64 : 8 * xs.size < 2 ^ 64 := s.size ▸ (a.int.gpr.get .rsi).isLt
  have hs : filterPlan.runs [.bytes (flat xs)] (filterPlan.moved a).int.gpr = true → Runs xs a := fun g => by
    rw [runs_flat h64] at g; exact of_decide_eq_true g
  have space : Runs xs a → ∀ q, Buffer filterBase [.bytes (flat xs)] (filterPlan.moved a).int.gpr q → Space xs a q :=
    fun r q => (space_iff r.1).1
  have es : slot call (filterPlan.moved a) = slot call a := slot_moved
  refine ⟨.bytes ((congrArg BitVec.toNat moved_rsi).trans (s.size.trans (size_flat xs).symm)) .nil, ?_, fun g => ?_,
    fun g q hq => s.buffer (hs g) q (space (hs g) q hq),
    fun g q q' c hq l hq' => s.once (hs g) q q' c (space (hs g) q hq) l (space (hs g) q' hq'),
    fun g i hi q c hq => es ▸ s.slotClear (hs g) i hi q c (space (hs g) q hq), es ▸ s.slotLow, es ▸ s.slotAligned,
    es ▸ s.push, ?_⟩
  · show FeatureWordTrue h ((filterPlan.moved a).int.gpr.get .r8)
    rw [moved_r8]; exact s.feature
  · have ed : argOf (filterPlan.moved a).int.gpr 0 = a.int.gpr.get .rdi + BitVec.ofNat 64 24 := moved_rdi
    refine .bytes ?_ (holds_flat fun i hi => ?_) (fun i hi => ?_) .nil
    · apply BitVec.eq_of_toNat_eq
      rw [size_flat, small h64]; exact (congrArg BitVec.toNat moved_rsi).trans s.size
    · rw [ed, LeanNative.Loop.Mach.add_ofNat]; exact s.slots (hs g) i hi
    · obtain ⟨r, n, u, c⟩ := s.readable (hs g) i (size_flat xs ▸ hi)
      rw [ed, LeanNative.Loop.Mach.add_ofNat]
      exact ⟨⟨⟨r, fun q x hq => c q x (space (hs g) q hq)⟩, by unfold Unpushed; rw [es]; exact u⟩, fun hb => n (space (hs g) _ hb)⟩
  · rw [rsp_moved]; exact s.tail

/-! ## The answer -/

/-- After the call: either status 1 and the second object is the array `ys`, with room for as many elements as `xs` has, or status
0; no other byte of memory has changed, but for the return address that `call` pushes; and the registers are as System V says. -/
structure Answer (v : View) (call : Bool) (site : Nat) (back : U64) (xs ys : Array UInt32) (a : Vec.Registers) (mem : Contents)
    (b : Vec.Registers) (mem' : Contents) : Prop where
  rip : b.int.rip = returnsTo call site back
  rsp : b.int.gpr.get .rsp = if call then a.int.gpr.get .rsp else a.int.gpr.get .rsp + 8#64
  status : b.int.gpr.get .rdx = if Runs xs a then 1 else 0
  pointer : b.int.gpr.get .rax = if Runs xs a then a.int.gpr.get .rdx + 8#64 else 0
  result : Runs xs a → ArrayAt (X86Lower.flat v mem') (a.int.gpr.get .rdx) xs.size ys
  memory : ∀ c, (Runs xs a → ∀ q, Space xs a q → v.kernel.space.lookup .write q.toNat ≠ some c) →
    (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) → mem'.get c = mem.get c
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  upper : ∀ r : VReg, r.toNat < 16 → (b.vec.get r).extractLsb' 128 384 = (a.vec.get r).extractLsb' 128 384 ∨
    (b.vec.get r).extractLsb' 128 384 = 0

/-- What a wrapper may test: RAX is not 0 exactly if the entry ran. No object lies at address -8. -/
theorem Answer.ran {site : Nat} {xs ys : Array UInt32} (s : Answer v call site back xs ys a mem b mem')
    (h : a.int.gpr.get .rdx + 8#64 ≠ 0) : b.int.gpr.get .rax ≠ 0 ↔ Runs xs a := by
  rw [s.pointer]
  by_cases r : Runs xs a
  · rw [ite_eq_left r]; exact ⟨fun _ => r, fun _ => h⟩
  · rw [ite_eq_right r]; exact ⟨fun e => absurd rfl e, fun e => absurd e r⟩

theorem size_filter_le (xs : Array UInt32) : (multiplesOf3 xs).size ≤ xs.size := Array.size_filter_le

theorem array_of {xs : Array UInt32} {B : ByteArray} {m : LeanNative.Loop.Mach.FlatMem} {p : BitVec 64} :
    Filtered (flat xs) B → LeanNative.Loop.Mach.Holds m (p + BitVec.ofNat 64 8) B → ArrayAt m p xs.size (multiplesOf3 xs) := by
  intro f hm
  have hl := size_filter_le xs
  obtain ⟨z, c, r, w⟩ := f
  rw [size_flat, Nat.mul_div_cancel_left _ (by decide)] at z c r w
  rw [kept_flat] at c w
  rw [List.length_map, Array.length_toList] at c
  have rd : ∀ o, o + 8 ≤ B.size → rdN m (p + BitVec.ofNat 64 (8 + o)) 8 = readLE B o 8 := fun o ho => by
    rw [← LeanNative.Loop.Mach.add_ofNat]; exact hm.read 8 o ho
  refine ⟨(rd 0 (by omega)).trans c, (rd 8 (by omega)).trans r, fun i hi => ?_⟩
  rw [show 24 + 8 * i = 8 + (16 + 8 * i) by omega, rd _ (by omega), w i (by simpa using hi)]
  simp only [List.getElem_map, Array.getElem_toList, slotOf_toNat]

theorem answer_of {xs : Array UInt32} {site : Nat} (s : ArrayCall h fp v call back xs a mem) :
    Done filterPlan (Kept [.bytes (flat xs)]) [.bytes (flat xs)] v call site back (filterPlan.moved a) mem b mem' →
    Answer v call site back xs (multiplesOf3 xs) a mem b mem' := by
  intro d
  have h64 : 8 * xs.size < 2 ^ 64 := s.size ▸ (a.int.gpr.get .rsi).isLt
  have g := runs_flat (a := a) h64
  have yes : Runs xs a → b.int.gpr.get .rax = a.int.gpr.get .rdx + 8#64 ∧
      ArrayAt (X86Lower.flat v mem') (a.int.gpr.get .rdx) xs.size (multiplesOf3 xs) := fun r => by
    obtain ⟨_, ⟨b', B, e, rfl, f⟩, hr⟩ := d.run (g.trans (decide_eq_true r))
    cases e
    have ed : outPtr filterPlan.base (filterPlan.moved a).int.gpr = a.int.gpr.get .rdx + BitVec.ofNat 64 8 := moved_rdx
    rw [ed] at hr
    exact ⟨hr.1, array_of f hr.2⟩
  have es : slot call (filterPlan.moved a) = slot call a := slot_moved
  refine ⟨d.rip, ?_, ?_, ?_, fun r => (yes r).2, fun c hq hp => d.memory c (fun e q hb => ?_) (es ▸ hp), fun r hr => ?_, d.df, d.upper⟩
  · rw [d.rsp, rsp_moved]
  · rw [d.status, g]
    by_cases r : Runs xs a <;> simp only [r, decide_true, decide_false, ite_true, ite_false] <;> rfl
  · by_cases r : Runs xs a
    · rw [ite_eq_left r]; exact (yes r).1
    · rw [ite_eq_right r]; exact d.notRun (g.trans (decide_eq_false r))
  · have r : Runs xs a := of_decide_eq_true (g.symm.trans e)
    exact hq r q ((space_iff r.1).1 hb)
  · exact (d.saved r hr).trans (movedGpr_other (not_abi (List.mem_cons_of_mem _ hr)) _ _)

/-- **From the final file to the user's function.** `file` is a program or library that `Image.check` accepts, with `code`
as its function `name`, and `code` is accepted by the checker of the entry. The file is loaded, and the CPU is at one of the
call sites with an array and a second object as `ArrayCall` says. Then every execution returns to the caller, with the array
`multiplesOf3 xs` in the second object, or with status 0. -/
theorem multiplesOf3_correct {f g : Found} {file name code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check filterPlan f g (bits code) = true) (hk : Image.check file name code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P n : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view n m)
    {site : Nat} (hs : site ∈ rep.sites) (hm : Agree (Used (n + rep.addr) code.size (n + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (n + site)) {xs : Array UInt32}
    (s : ArrayCall h fp v (isCall m (n + site)) back xs a mem) :
    Vec.Reaches h fp v (Answer v (isCall m (n + site)) (n + site) back xs (multiplesOf3 xs) a mem) a mem :=
  (call_correct (r := filterRule) hc hk hv hl hs hm rip s.ready).trans fun _ _ d => .done (answer_of s d)

/-- **The same for every plan and a function `prog` of a program**, from the theorem that the replacement gate asks for. `code` is
machine code that the checker accepts for this plan. -/
theorem plan_correct (p : PlanName) {prog : Array UInt32 → Array UInt32} (e : prog = p.denote)
    {f g : Found} {file name code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check p.plan f g (bits code) = true) (hk : Image.check file name code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P n : Nat} {m : Image.Memory} (hl : Image.Loaded P file rep.view n m)
    {site : Nat} (hs : site ∈ rep.sites) (hm : Agree (Used (n + rep.addr) code.size (n + site)) m fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (n + site)) {xs : Array UInt32}
    (s : ArrayCall h fp v (isCall m (n + site)) back xs a mem) :
    Vec.Reaches h fp v (Answer v (isCall m (n + site)) (n + site) back xs (prog xs) a mem) a mem := by
  cases p; subst e; exact multiplesOf3_correct hc hk hv hl hs hm rip s

end Entry
