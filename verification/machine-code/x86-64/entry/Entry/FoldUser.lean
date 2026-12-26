import Entry.EmitUser
import Entry.Fold
import Rules.Boxes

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

theorem holds_boxed (h : n ≤ 32) {f : LeanNative.Loop.Mach.FlatMem} {p : BitVec 64} {xs : Array α}
    (hf : ∀ i (hi : i < xs.size), rdN f (p + BitVec.ofNat 64 (8 * i)) 8 = tagged xs[i]) : LeanNative.Loop.Mach.Holds f p (boxed xs) := by
  intro j hj
  rw [size_boxed] at hj
  have hi : j / 8 < xs.size := by omega
  have := holds_of_read 8 _ _ ((hf _ hi).trans (read_boxed h xs hi).symm) (j % 8) (by omega)
  rwa [LeanNative.Loop.Mach.add_ofNat, show 8 * (j / 8) + j % 8 = j by omega] at this

/-! ## The call -/

variable {name : String} {g : Term m .word} {i : Nat} {w : Nat × Nat}
variable {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}

/-- The plan for a function that equals `total g i`. -/
abbrev planFor (name : String) (n : Nat) (g : Term m .word) (i : Nat) (w : Nat × Nat) : Plan := foldPlan name n (g.widen 64 false) i w

/-- Whether the entry runs: the features that the plan needs are in the feature word. There is no other condition. -/
def adding (n : Nat) (g : Term m .word) (a : Vec.Registers) : Bool := covers (a.int.gpr.get .rdx) (planFor "" n g 0 (0, 0)).needs

/-- What the caller must do: RDI is the address of the first element, RSI the size of the elements in bytes, RDX the feature word. There is
no buffer. `call` and `back` as in `ArrayCall`. -/
structure FoldCall (h : UserConfig) (fp : Footprint) (v : View) (call : Bool) (back : U64) (xs : Array α) (a : Vec.Registers)
    (mem : Contents) : Prop where
  size : (a.int.gpr.get .rsi).toNat = 8 * xs.size
  feature : FeatureWordTrue h (a.int.gpr.get .rdx)
  elements : ∀ i (hi : i < xs.size), rdN (X86Lower.flat v mem) (a.int.gpr.get .rdi + BitVec.ofNat 64 (8 * i)) 8 = tagged xs[i]
  readable : ∀ i, i < 8 * xs.size → let q := a.int.gpr.get .rdi + BitVec.ofNat 64 i
    Readable fp v q ∧ Unpushed call a v q.toNat
  slotLow : (slot call a).toNat < 2 ^ 47
  slotAligned : (slot call a).toNat % 8 = 0
  push : call = true → ∀ i, i < 8 → Writable fp v (slot call a + BitVec.ofNat 64 i)
  tail : call = false → back.toNat < 2 ^ 47 ∧
    PointsTo v.kernel.space fp mem .read (a.int.gpr.get .rsp).toNat back.toBytes

variable {xs : Array α}

theorem adding_runs : (planFor name n g i w).runs [.bytes (boxed xs)] a.int.gpr = adding n g a := by
  rw [Plan.runs, show (planFor name n g i w).guard.holds [.bytes (boxed xs)] = true from rfl, Bool.true_and]; rfl

theorem FoldCall.ready (hn : n ≤ 32) (s : FoldCall h fp v call back xs a mem) :
    Ready (planFor name n g i w) [.bytes (boxed xs)] h fp v call back a mem := by
  have none : ∀ q, ¬ Buffer (planFor name n g i w).base [.bytes (boxed xs)] a.int.gpr q := fun q ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  refine ⟨.bytes (s.size.trans (size_boxed xs).symm) .nil, s.feature, fun _ => ?_, fun _ q hq => absurd hq (none q),
    fun _ q _ _ hq => absurd hq (none q), fun _ _ _ q _ hq => absurd hq (none q), s.slotLow, s.slotAligned, s.push, s.tail⟩
  refine .bytes ?_ (holds_boxed hn s.elements) (fun i hi => ?_) .nil
  · apply BitVec.eq_of_toNat_eq
    rw [size_boxed, small (s.size ▸ (a.int.gpr.get .rsi).isLt)]; exact s.size
  · obtain ⟨r, u⟩ := s.readable i (size_boxed xs ▸ hi)
    exact ⟨⟨⟨r, fun q _ hq => absurd hq (none q)⟩, u⟩, none _⟩

/-- After the call: either status 1 and `r` in the low bits of RAX, or status 0. -/
structure Summed (runs : Bool) (r : β) (b : Vec.Registers) : Prop where
  status : b.int.gpr.get .rdx = if runs then 1 else 0
  result : runs = true → (b.int.gpr.get .rax).setWidth m = Word.bits r
  refused : runs = false → b.int.gpr.get .rax = 0

theorem summed_of (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) {site : Nat} (s : FoldCall h fp v call back xs a mem)
    (d : Done (planFor name n g i w) [.bytes (boxed xs)] v call site back a mem b mem') :
    Summed (adding n g a) (total g i xs : β) b := by
  have e := adding_runs (name := name) (g := g) (i := i) (w := w) (a := a) (xs := xs)
  refine ⟨by rw [d.status, e], fun r => ?_, fun r => d.notRun (e.trans r)⟩
  have hb : (boxed xs).size < 2 ^ 64 := by rw [size_boxed]; exact s.size ▸ (a.int.gpr.get .rsi).isLt
  have := d.run (e.trans r)
  rw [show (planFor name n g i w).base.denote [.bytes (boxed xs)] = _ from
    (fold_run (g := (foldTerm n (g.widen 64 false)).den) (foldExp_eval n _) i hb).2, size_boxed, Nat.mul_div_cancel_left _ (by decide)] at this
  have this : b.int.gpr.get .rax = _ := this
  rw [this, ← summed_total (β := β) hn nm hm h0 g i xs]
  exact congrArg _ (BitVec.setWidth_eq _)

/-- **From the final file to a function `prog` of a program**, as `emit_correct`: every execution from a call site returns to the caller, and
has `prog xs` in the low bits of RAX, or status 0. Nothing but the return address is written (`Done`). -/
theorem fold_correct {prog : Array α → β} (e : prog = total g i) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m)
    {f f' : Found} {file symbol code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check (planFor name n g i w) f f' (bits code) = true) (hk : Image.check file symbol code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P k : Nat} {l : Image.Memory} (hl : Image.Loaded P file rep.view k l)
    {site : Nat} (hs : site ∈ rep.sites) (ha : Agree (Used (k + rep.addr) code.size (k + site)) l fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (k + site)) (s : FoldCall h fp v (isCall l (k + site)) back xs a mem) :
    Vec.Reaches h fp v (fun b mem' => Summed (adding n g a) (prog xs) b ∧
      Done (planFor name n g i w) [.bytes (boxed xs)] v (isCall l (k + site)) (k + site) back a mem b mem') a mem := by
  subst e
  exact (call_correct (r := foldRule name n (g.widen 64 false) i w) hc hk hv hl hs ha rip (s.ready hn)).trans fun _ _ d =>
    .done ⟨summed_of hn nm hm h0 s d, d⟩

end Entry
