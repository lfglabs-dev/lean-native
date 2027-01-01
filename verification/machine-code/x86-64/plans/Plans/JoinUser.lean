import Plans.FoldUser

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
theorem folded_joined (op : Join) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (i : Nat) (xs : Array α) :
    folded (.join op) (slotTerm n (g.widen 64 true)).den (i % 2 ^ m) (boxed xs) xs.size = (Word.bits (joined op g i xs : β)).setWidth 64 := by
  rw [← met_joined op hn nm hm h0 g i xs, met_list op _ _ hn, folded_list _ _ _ hn]
  exact congrArg (fun f => xs.toList.foldl f _) (funext fun a => funext fun x => congrArg (op.den a) (slotTerm_den hn _ x))

variable {name : String} {op : Join} {g : Term m .word} {i : Nat} {w : Shape} {xs : Array α}
variable {h : UserConfig} {fp : Footprint} {v : View} {back : U64} {a : Vec.Registers} {mem : Contents}

/-- **From the final file to a function `prog` of a program**, as `fold_correct`. -/
theorem join_correct {prog : Array α → β} (e : prog = joined op g i) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m)
    {f f' : Found} {file symbol code : ByteArray} {allowed callers : List ByteArray} {rep : Image.Report}
    (hc : check (foldPlan name n (.join op) (g.widen 64 true) (i % 2 ^ m) w) f f' (bits code) = true)
    (hk : Image.check file symbol code allowed callers = .ok rep) (hv : rep.view.machine = .x86_64) {P k : Nat} {l : Image.Memory}
    (hl : Image.Loaded P file rep.view k l) {site : Nat} (hs : site ∈ rep.sites)
    (ha : Agree (Used (k + rep.addr) code.size (k + site)) l fp v mem)
    (rip : a.int.rip = Bits.ofNat 64 (k + site)) (s : FoldCall h fp v (isCall l (k + site)) back xs a mem) :
    Vec.Reaches h fp v (Folded (folding n (g.widen 64 true) a) (prog xs) v (isCall l (k + site)) (k + site) back a mem) a mem :=
  word_correct (fun xs => by rw [e, folded_joined (β := β) op hn nm hm h0 g i xs]; exact (again hm).trans (BitVec.setWidth_eq _))
    hn (by simpa [Mix.width] using hm) hc hk hv hl hs ha rip s

end Entry
