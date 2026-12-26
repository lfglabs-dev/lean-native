import Entry.FoldUser
import Entry.Reduce

/-!
# The machine code computes the user's function, for every loop that keeps a minimum, a maximum, or the bits of words

`join_correct` is `fold_correct` for functions that equal `joined op g i`.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open Installed (Agree Used Unpushed bits isCall slot returnsTo)

variable {α β : Type} {n m : Nat} [Word α n] [Word β m]

theorem met_list (op : Join) (g : BitVec 64 → BitVec 64) (i : Nat) (hn : n ≤ 32) (xs : Array α) :
    met op g i (boxed xs) xs.size = xs.toList.foldl (fun a x => op.den a (g ((Word.bits x).setWidth 64))) (BitVec.ofNat 64 i) := by
  have : xs.toList.map (fun x => (Word.bits x).setWidth 64) = (List.range xs.size).map fun i => boxedAt (boxed xs) i >>> 1 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact (boxedAt_boxed hn xs (by simpa using h1)).symm
  have := congrArg (List.foldl (fun a y => op.den a (g y)) (BitVec.ofNat 64 i)) this
  rw [List.foldl_map, List.foldl_map] at this
  exact this.symm

theorem joinTerm_den (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (x : BitVec n) :
    (foldTerm n (g.widen 64 true)).den (x.setWidth 64) = (g.den (x.setWidth m)).setWidth 64 := by
  have := x.isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) hn
  rw [foldTerm, Term.thin_den (by rw [BitVec.toNat_setWidth]; exact Nat.le_trans (Nat.mod_le ..) (by omega)), Term.simp_den,
    ← again (m := 64) nm]
  exact widen_word hm h0 _ g

/-- **The kernel's word is the result, with zeros above.** -/
theorem met_joined (op : Join) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (i : Nat) (xs : Array α) :
    met op (foldTerm n (g.widen 64 true)).den (i % 2 ^ m) (boxed xs) xs.size = (Word.bits (joined op g i xs : β)).setWidth 64 := by
  rw [met_list op _ _ hn, joined, Word.bits_word, ← Array.foldl_toList]
  have start : BitVec.ofNat 64 (i % 2 ^ m) = (BitVec.ofNat m i).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [start]
  generalize BitVec.ofNat m i = t
  induction xs.toList generalizing t with
  | nil => rfl
  | cons x l ih => rw [List.foldl, List.foldl, joinTerm_den hn nm hm h0, op.den_wide hm]; exact ih _

/-! ## The call -/

variable {name : String} {op : Join} {g : Term m .word} {i : Nat} {cs : List Nat}
variable {h : UserConfig} {fp : Footprint} {v : View} {call : Bool} {back : U64} {a b : Vec.Registers} {mem mem' : Contents}

/-- The plan for a function that equals `joined op g i`. -/
abbrev joinFor (name : String) (n : Nat) (op : Join) (g : Term m .word) (i : Nat) (cs : List Nat) : Plan :=
  joinPlan name n op (g.widen 64 true) (i % 2 ^ m) cs

/-- Whether the entry runs, as `adding`. -/
def joining (n : Nat) (g : Term m .word) (a : Vec.Registers) : Bool := covers (a.int.gpr.get .rdx) (joinFor "" n .xor g 0 []).needs

variable {xs : Array α}

theorem joining_runs : (joinFor name n op g i cs).runs [.bytes (boxed xs)] a.int.gpr = joining n g a := by
  rw [Plan.runs, show (joinFor name n op g i cs).guard.holds [.bytes (boxed xs)] = true from rfl, Bool.true_and]; rfl

theorem FoldCall.ready_join (hn : n ≤ 32) (s : FoldCall h fp v call back xs a mem) :
    Ready (joinFor name n op g i cs) [.bytes (boxed xs)] h fp v call back a mem := by
  have none : ∀ q, ¬ Buffer (joinFor name n op g i cs).base [.bytes (boxed xs)] a.int.gpr q := fun q ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  refine ⟨.bytes (s.size.trans (size_boxed xs).symm) .nil, s.feature, fun _ => ?_, fun _ q hq => absurd hq (none q),
    fun _ q _ _ hq => absurd hq (none q), fun _ _ _ q _ hq => absurd hq (none q), s.slotLow, s.slotAligned, s.push, s.tail⟩
  refine .bytes ?_ (holds_boxed hn s.elements) (fun i hi => ?_) .nil
  · apply BitVec.eq_of_toNat_eq
    rw [size_boxed, small (s.size ▸ (a.int.gpr.get .rsi).isLt)]; exact s.size
  · obtain ⟨r, u⟩ := s.readable i (size_boxed xs ▸ hi)
    exact ⟨⟨⟨r, fun q _ hq => absurd hq (none q)⟩, u⟩, none _⟩

theorem joined_of (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) {site : Nat} (s : FoldCall h fp v call back xs a mem)
    (d : Done (joinFor name n op g i cs) [.bytes (boxed xs)] v call site back a mem b mem') :
    Summed (joining n g a) (joined op g i xs : β) b := by
  have e := joining_runs (name := name) (op := op) (g := g) (i := i) (cs := cs) (a := a) (xs := xs)
  refine ⟨by rw [d.status, e], fun r => ?_, fun r => d.notRun (e.trans r)⟩
  have hb : (boxed xs).size < 2 ^ 64 := by rw [size_boxed]; exact s.size ▸ (a.int.gpr.get .rsi).isLt
  have := d.run (e.trans r)
  rw [show (joinFor name n op g i cs).base.denote [.bytes (boxed xs)] = _ from
    (join_base (g := (foldTerm n (g.widen 64 true)).den) (foldExp_eval n _) hb).2, size_boxed, Nat.mul_div_cancel_left _ (by decide)] at this
  have this : b.int.gpr.get .rax = _ := this
  rw [this]
  refine (congrArg (BitVec.setWidth m) ((BitVec.setWidth_eq _).trans (met_joined (β := β) op hn nm hm h0 g i xs))).trans ?_
  exact (again hm).trans (BitVec.setWidth_eq _)

/-- **From the final file to a function `prog` of a program**, as `fold_correct`. -/
theorem join_correct {prog : Array α → β} (e : prog = joined op g i) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m)
    {f f' : Found} {file symbol code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check (joinFor name n op g i cs) f f' (bits code) = true) (hk : Image.check file symbol code callers = .ok rep)
    (hv : rep.view.machine = .x86_64) {P k : Nat} {l : Image.Memory} (hl : Image.Loaded P file rep.view k l)
    {site : Nat} (hs : site ∈ rep.sites) (ha : Agree (Used (k + rep.addr) code.size (k + site)) l fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (k + site)) (s : FoldCall h fp v (isCall l (k + site)) back xs a mem) :
    Vec.Reaches h fp v (fun b mem' => Summed (joining n g a) (prog xs) b ∧
      Done (joinFor name n op g i cs) [.bytes (boxed xs)] v (isCall l (k + site)) (k + site) back a mem b mem') a mem := by
  subst e
  exact (call_correct (r := joinRule name n op (g.widen 64 true) (i % 2 ^ m) cs) hc hk hv hl hs ha rip (s.ready_join hn)).trans fun _ _ d =>
    .done ⟨joined_of hn nm hm h0 s d, d⟩

end Entry
