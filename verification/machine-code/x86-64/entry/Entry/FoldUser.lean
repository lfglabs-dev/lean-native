import Entry.EmitUser

/-!
# The machine code computes the user's function, for every loop that adds

`fold_correct` is `emit_correct` for functions that equal `total g i`. The elements are read where Lean has them: each is a word of 8 bytes
that holds `2 * v + 1`. That is so for `UInt8`, `UInt16` and `UInt32`, not for `UInt64`.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN Args Result)
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

variable {α β : Type} {n m : Nat} [Word α n] [Word β m]

/-! ## The elements as Lean has them -/

/-- The number in the array for the element `x`. -/
def tagged (x : α) : Nat := 2 * (Word.bits x).toNat + 1

def boxed (xs : Array α) : ByteArray := writeWords (zeros (8 * xs.size)) 0 8 (xs.toList.map tagged)

theorem size_boxed (xs : Array α) : (boxed xs).size = 8 * xs.size := by rw [boxed, size_writeWords, size_zeros]

theorem tagged_lt (h : n ≤ 32) (x : α) : tagged x < 2 ^ 64 := by
  have := (Word.bits x).isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) h
  unfold tagged; omega

theorem read_boxed (h : n ≤ 32) (xs : Array α) {i : Nat} (hi : i < xs.size) : readLE (boxed xs) (8 * i) 8 = tagged xs[i] := by
  have := readLE_writeWords 8 (xs.toList.map tagged) (zeros (8 * xs.size)) 0 i (by simpa using hi) (by simp [size_zeros])
  rw [Nat.zero_add] at this
  rw [boxed, this, List.getElem_map, Array.getElem_toList, Nat.mod_eq_of_lt (tagged_lt h _)]

theorem slotAt_boxed (xs : Array α) {i : Nat} (h : n ≤ 32) (hi : i < xs.size) : slotAt (boxed xs) i = BitVec.ofNat 64 (tagged xs[i]) := by
  rw [slotAt, read_boxed h xs hi]

theorem tagged_half (h : n ≤ 32) (x : α) : BitVec.ofNat 64 (tagged x) >>> 1 = (Word.bits x).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tagged_lt h _), BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have := tagged_lt h x
  unfold tagged at this ⊢
  omega

theorem holds_boxed (h : n ≤ 32) {f : LeanNative.Loop.Mach.FlatMem} {p : BitVec 64} {xs : Array α}
    (hf : ∀ i (hi : i < xs.size), rdN f (p + BitVec.ofNat 64 (8 * i)) 8 = tagged xs[i]) : LeanNative.Loop.Mach.Holds f p (boxed xs) := by
  intro j hj
  rw [size_boxed] at hj
  have hi : j / 8 < xs.size := by omega
  have := holds_of_read 8 _ _ ((hf _ hi).trans (read_boxed h xs hi).symm) (j % 8) (by omega)
  rwa [LeanNative.Loop.Mach.add_ofNat, show 8 * (j / 8) + j % 8 = j by omega] at this

/-! ## The result -/

theorem met_list (op : Acc) (g : BitVec 64 → BitVec 64) (i : Nat) (hn : n ≤ 32) (xs : Array α) :
    met op g i (boxed xs) xs.size = xs.toList.foldl (fun a x => op.den a (g (BitVec.ofNat 64 (tagged x)))) (BitVec.ofNat 64 i) := by
  have : xs.toList.map (fun x => BitVec.ofNat 64 (tagged x)) = (List.range xs.size).map fun i => slotAt (boxed xs) i := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact (slotAt_boxed xs hn (by simpa using h1)).symm
  have := congrArg (List.foldl (fun a y => op.den a (g y)) (BitVec.ofNat 64 i)) this
  rw [List.foldl_map, List.foldl_map] at this
  exact this.symm

theorem tagged_odd (hn : n ≤ 32) (x : α) :
    BitVec.ofNat 64 (tagged x) = BitVec.ofNat 64 (tagged x) >>> 1 + BitVec.ofNat 64 (tagged x) >>> 1 + 1 := by
  have := (Word.bits x).isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) hn
  rw [tagged_half hn]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show _ = (_ + 1) % _
  unfold tagged
  omega

theorem odds_boxed (hn : n ≤ 32) (xs : Array α) : Odds (boxed xs) := fun j hj => by
  rw [size_boxed, Nat.mul_div_cancel_left _ (by decide)] at hj
  rw [slotAt_boxed xs hn hj]
  exact tagged_odd hn _

/-- On the slot of an element, the body as the kernel has it is the body on the element. -/
theorem foldTerm_den (hn : n ≤ 32) (g : Term 64 .word) (x : α) :
    (foldTerm n g).den (BitVec.ofNat 64 (tagged x)) = g.den ((Word.bits x).setWidth 64) := by
  have := (Word.bits x).isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) hn
  rw [foldTerm_slot n g (tagged_odd hn x), tagged_half hn, Term.thin_den (by rw [BitVec.toNat_setWidth]; exact Nat.le_trans (Nat.mod_le ..) (by omega)), Term.simp_den]

theorem start_low (hm : m ≤ 64) (i : Nat) : (BitVec.ofNat 64 i).setWidth m = BitVec.ofNat m i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, mod_pow hm]

/-- **The low bits of the kernel's word are the sum.** -/
theorem met_total (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (i : Nat) (xs : Array α) :
    (met .add (foldTerm n (g.widen 64 false)).den i (boxed xs) xs.size).setWidth m = Word.bits (total g i xs : β) := by
  rw [met_list _ _ _ hn, total, Word.bits_word, ← Array.foldl_toList, ← start_low hm]
  generalize BitVec.ofNat 64 i = t
  induction xs.toList generalizing t with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl, List.foldl, ih, foldTerm_den hn, show ∀ a b, Acc.den .add a b = a + b from fun _ _ => rfl, BitVec.setWidth_add _ _ hm,
      ← again (m := 64) nm, widen_low hm h0]

/-! ## The call -/

variable {name : String} {op : Acc} {g : Term 64 .word} {i : Nat} {w : Shape}
variable {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}

/-- Whether the entry runs: the features that the plan needs are in the feature word. There is no other condition. -/
def folding (n : Nat) (g : Term 64 .word) (a : Vec.Registers) : Bool :=
  covers (a.int.gpr.get .rdx) (foldPlan "" n .add g 0 ⟨0, [], [], [], false⟩).needs

/-- What the caller must do: RDI is the address of the array object, RSI the size of its slots in bytes, RDX the feature word. There is
no buffer. `call` and `back` as in `ArrayCall`. -/
structure FoldCall (h : UserConfig) (fp : Footprint) (v : View) (call : Bool) (back : U64) (xs : Array α) (a : Vec.Registers)
    (mem : Contents) : Prop where
  size : (a.int.gpr.get .rsi).toNat = 8 * xs.size
  feature : FeatureWordTrue h (a.int.gpr.get .rdx)
  slots : ∀ i (hi : i < xs.size), rdN (X86Lower.flat v mem) (a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + 8 * i)) 8 = tagged xs[i]
  readable : ∀ i, i < 8 * xs.size → let q := a.int.gpr.get .rdi + BitVec.ofNat 64 (24 + i)
    Readable fp v q ∧ Unpushed call a v q.toNat
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  tail : call = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

variable {xs : Array α}

theorem fold_rdi : ((foldPlan name n op g i w).moved a).int.gpr.get .rdi = a.int.gpr.get .rdi + BitVec.ofNat 64 24 := by
  simp [Plan.moved, movedGpr, foldPlan, abi, Table.get_set']
theorem fold_rsi : ((foldPlan name n op g i w).moved a).int.gpr.get .rsi = a.int.gpr.get .rsi := by
  simp [Plan.moved, movedGpr, foldPlan, abi, Table.get_set']
theorem fold_rdx : ((foldPlan name n op g i w).moved a).int.gpr.get .rdx = a.int.gpr.get .rdx := by
  simp [Plan.moved, movedGpr, foldPlan, abi, Table.get_set']

theorem folding_runs :
    (foldPlan name n op g i w).runs [.bytes (boxed xs)] ((foldPlan name n op g i w).moved a).int.gpr = folding n g a := by
  rw [Plan.runs, show (foldPlan name n op g i w).guard.holds [.bytes (boxed xs)] = true from rfl, Bool.true_and]
  show covers (((foldPlan name n op g i w).moved a).int.gpr.get .rdx) _ = _
  rw [fold_rdx]; rfl

theorem FoldCall.ready (hn : n ≤ 32) (s : FoldCall h fp v call back xs a mem) :
    Ready (foldPlan name n op g i w) [.bytes (boxed xs)] h fp v call back ((foldPlan name n op g i w).moved a) mem := by
  have none : ∀ G q, ¬ Buffer (foldPlan name n op g i w).base [.bytes (boxed xs)] G q := fun G q ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  have es : slot call ((foldPlan name n op g i w).moved a) = slot call a := slot_moved
  refine ⟨.bytes ((congrArg BitVec.toNat fold_rsi).trans (s.size.trans (size_boxed xs).symm)) .nil, ?_, fun _ => ?_,
    fun _ q hq => absurd hq (none _ q), fun _ q _ _ hq => absurd hq (none _ q), fun _ _ _ q _ hq => absurd hq (none _ q),
    es ▸ s.slotLow, es ▸ s.slotAligned, es ▸ s.push, ?_⟩
  · show FeatureWordTrue h (((foldPlan name n op g i w).moved a).int.gpr.get .rdx)
    rw [fold_rdx]; exact s.feature
  · have ed : argOf ((foldPlan name n op g i w).moved a).int.gpr 0 = a.int.gpr.get .rdi + BitVec.ofNat 64 24 := fold_rdi
    refine .bytes ?_ (holds_boxed hn fun i hi => ?_) (fun i hi => ?_) .nil
    · apply BitVec.eq_of_toNat_eq
      rw [size_boxed, small (s.size ▸ (a.int.gpr.get .rsi).isLt)]; exact (congrArg BitVec.toNat fold_rsi).trans s.size
    · rw [ed, LeanNative.Loop.Mach.add_ofNat]; exact s.slots i hi
    · obtain ⟨r, u⟩ := s.readable i (size_boxed xs ▸ hi)
      rw [ed, LeanNative.Loop.Mach.add_ofNat]
      exact ⟨⟨⟨r, fun q _ hq => absurd hq (none _ q)⟩, by unfold Unpushed; rw [es]; exact u⟩, none _ _⟩
  · rw [rsp_moved]; exact s.tail

/-- After the call: either status 1 and `r` in the low bits of RAX, or status 0; no byte of memory has changed, but for the return address that
`call` pushes; and the registers are as System V says. -/
structure Folded (runs : Bool) (r : β) (v : View) (call : Bool) (site : Nat) (back : U64) (a : Vec.Registers) (mem : Contents)
    (b : Vec.Registers) (mem' : Contents) : Prop where
  rip : b.int.rip = returnsTo call site back
  rsp : b.int.gpr.get .rsp = if call then a.int.gpr.get .rsp else a.int.gpr.get .rsp + 8#64
  status : b.int.gpr.get .rdx = if runs then 1 else 0
  result : runs = true → (b.int.gpr.get .rax).setWidth m = Word.bits r
  refused : runs = false → b.int.gpr.get .rax = 0
  memory : ∀ c, (call = true → ∀ i, i < 8 → v.kernel.space.lookup .write ((slot call a).toNat + i) ≠ some c) → mem'.get c = mem.get c
  saved : ∀ g ∈ [Gpr.rbx, .rbp, .r12, .r13, .r14, .r15], b.int.gpr.get g = a.int.gpr.get g
  df : b.int.flags.df = a.int.flags.df
  upper : ∀ r : VReg, r.toNat < 16 → (b.vec.get r).extractLsb' 128 384 = (a.vec.get r).extractLsb' 128 384 ∨
    (b.vec.get r).extractLsb' 128 384 = 0

theorem folded_of {r : β} (hn : n ≤ 32) (hw : m ≤ op.width w.late) (hr : (met op (foldTerm n g).den i (boxed xs) xs.size).setWidth m = Word.bits r) {site : Nat}
    (d : Done (foldPlan name n op g i w) ((foldRule name n op g i w).post [.bytes (boxed xs)]) [.bytes (boxed xs)] v call site back
      ((foldPlan name n op g i w).moved a) mem b mem') :
    Folded (folding n g a) r v call site back a mem b mem' := by
  have e := folding_runs (name := name) (op := op) (g := g) (i := i) (w := w) (a := a) (xs := xs)
  have es : slot call ((foldPlan name n op g i w).moved a) = slot call a := slot_moved
  refine ⟨d.rip, by rw [d.rsp, rsp_moved], by rw [d.status, e], fun r => ?_, fun r => d.notRun (e.trans r),
    fun c hp => d.memory c (fun _ q ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)) (es ▸ hp),
    fun r hr => (d.saved r hr).trans (movedGpr_other (not_abi (List.mem_cons_of_mem _ hr)) _ _), d.df, d.upper⟩
  obtain ⟨_, ⟨b', e', i', rfl, near⟩, this⟩ := d.run (e.trans r)
  cases e'
  rw [size_boxed, Nat.mul_div_cancel_left _ (by decide)] at this
  have this : b.int.gpr.get .rax = _ := this
  rw [this, ← hr, ← met_near (foldTerm n g).den hw (near (odds_boxed hn xs))]
  exact congrArg _ (BitVec.setWidth_eq _)

/-- **From the final file to a function `prog` of a program**, for every fold of a word: every execution from a call site returns to the caller,
and has `prog xs` in the low bits of RAX, or status 0. `hr` says what the word of the kernel is; `fold_correct` and `join_correct` prove it. -/
theorem word_correct {prog : Array α → β} (hr : ∀ xs, (met op (foldTerm n g).den i (boxed xs) xs.size).setWidth m = Word.bits (prog xs))
    (hn : n ≤ 32) (hw : m ≤ op.width w.late) {f f' : Found} {file symbol code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check (foldPlan name n op g i w) f f' (bits code) = true) (hk : Image.check file symbol code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P k : Nat} {l : Image.Memory} (hl : Image.Loaded P file rep.view k l)
    {site : Nat} (hs : site ∈ rep.sites) (ha : Agree (Used (k + rep.addr) code.size (k + site)) l fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (k + site)) (s : FoldCall h fp v (isCall l (k + site)) back xs a mem) :
    Vec.Reaches h fp v (Folded (folding n g a) (prog xs) v (isCall l (k + site)) (k + site) back a mem) a mem :=
  (call_correct (r := foldRule name n op g i w) hc hk hv hl hs ha rip (s.ready hn)).trans fun _ _ d => .done (folded_of hn hw (hr xs) d)

theorem fit_width (hm : m ≤ 64) : m ≤ Acc.add.width (w.fit m).late := by
  unfold Acc.width Shape.fit
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.2
  · exact hm

/-- **The same for a loop that adds.** -/
theorem fold_correct {g : Term m .word} {prog : Array α → β} (e : prog = total g i) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m)
    {f f' : Found} {file symbol code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check (foldPlan name n .add (g.widen 64 false) i (w.fit m)) f f' (bits code) = true) (hk : Image.check file symbol code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P k : Nat} {l : Image.Memory} (hl : Image.Loaded P file rep.view k l)
    {site : Nat} (hs : site ∈ rep.sites) (ha : Agree (Used (k + rep.addr) code.size (k + site)) l fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (k + site)) (s : FoldCall h fp v (isCall l (k + site)) back xs a mem) :
    Vec.Reaches h fp v (Folded (folding n (g.widen 64 false) a) (prog xs) v (isCall l (k + site)) (k + site) back a mem) a mem :=
  word_correct (fun xs => e ▸ met_total hn nm hm h0 g i xs) hn (fit_width hm) hc hk hv hl hs ha rip s

end Entry
