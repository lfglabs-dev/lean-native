import Entry.FoldUser

/-!
# The machine code computes the user's function, for every loop that keeps a minimum, a maximum, or the bits of words

`join_correct` is `fold_correct` for functions that equal `joined op g i`.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open Installed (Agree Used bits isCall)

variable {α β : Type} {n m : Nat} [Word α n] [Word β m]

/-- **The kernel's word is the result, with zeros above.** -/
theorem met_joined (op : Join) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (i : Nat) (xs : Array α) :
    met (.join op) (foldTerm n (g.widen 64 true)).den (i % 2 ^ m) (boxed xs) xs.size = (Word.bits (joined op g i xs : β)).setWidth 64 := by
  rw [met_list _ _ _ hn, joined, Word.bits_word, ← Array.foldl_toList]
  have start : BitVec.ofNat 64 (i % 2 ^ m) = (BitVec.ofNat m i).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [start]
  generalize BitVec.ofNat m i = t
  induction xs.toList generalizing t with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl, List.foldl, foldTerm_den hn, ← again (m := 64) nm, widen_word hm h0, show ∀ a b, Acc.den (.join op) a b = op.den a b from
      fun _ _ => rfl, op.den_wide hm]
    exact ih _

variable {name : String} {op : Join} {g : Term m .word} {i : Nat} {w : Shape} {xs : Array α}
variable {h : UserConfig} {fp : Footprint} {v : View} {back : U64} {a : Vec.Registers} {mem : Contents}

/-- **From the final file to a function `prog` of a program**, as `fold_correct`. -/
theorem join_correct {prog : Array α → β} (e : prog = joined op g i) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m)
    {f f' : Found} {file symbol code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check (foldPlan name n (.join op) (g.widen 64 true) (i % 2 ^ m) w) f f' (bits code) = true)
    (hk : Image.check file symbol code callers = .ok rep) (hv : rep.view.machine = .x86_64) {P k : Nat} {l : Image.Memory}
    (hl : Image.Loaded P file rep.view k l) {site : Nat} (hs : site ∈ rep.sites)
    (ha : Agree (Used (k + rep.addr) code.size (k + site)) l fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (k + site)) (s : FoldCall h fp v (isCall l (k + site)) back xs a mem) :
    Vec.Reaches h fp v (Folded (folding n (g.widen 64 true) a) (prog xs) v (isCall l (k + site)) (k + site) back a mem) a mem :=
  word_correct (fun xs => by rw [e, met_joined (β := β) op hn nm hm h0 g i xs]; exact (again hm).trans (BitVec.setWidth_eq _))
    hn (by simpa [Acc.width] using hm) hc hk hv hl hs ha rip s

end Entry
