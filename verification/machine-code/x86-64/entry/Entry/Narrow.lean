import Entry.EmitUser
import Entry.Total

/-!
# Arrays of smaller words

An `Array UInt8` or `Array UInt16` lies in memory as an `Array UInt32` with the same numbers: each element is a word of 8 bytes that holds
`2 * v + 1`. So the entry for `UInt32` serves them too, with the terms on wider words (`Term.widen`), which cut off what a smaller word
would not hold.
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open Installed (Agree Used isCall)
open Word (word bits_word)

variable {α : Type} {n : Nat} [Word α n] {c : Term n .cond} {g : Term n .word}

/-- The array of the same numbers. -/
def wide (xs : Array α) : Array UInt32 := xs.map fun x => word ((Word.bits x).setWidth 32)

/-- **A chain on smaller words is one on `UInt32`.** -/
theorem wide_emit (h : n ≤ 32) (h0 : 0 < n) (xs : Array α) :
    wide (emit c g xs) = emit (c.widen 32 true) (g.widen 32 true) (wide xs) := by
  rw [wide, wide, emit, emit, Array.map_map, Array.filter_map, Array.map_map]
  have hc : (fun x : α => c.den (Word.bits x)) = (fun x : UInt32 => (c.widen 32 true).den (Word.bits x)) ∘
      fun x => word ((Word.bits x).setWidth 32) :=
    funext fun x => (widen_cond h h0 _ _).symm.trans (congrArg (Term.den · (c.widen 32 true)) (bits_word (α := UInt32) _).symm)
  rw [← hc]
  congr 1
  funext x
  refine congrArg word ?_
  rw [bits_word]
  exact (widen_word h h0 _ _).symm.trans (congrArg (Term.den · (g.widen 32 true)) (bits_word (α := UInt32) _).symm)

variable {name : String} {cs : List Nat} {h : UserConfig} {fp : Footprint} {v : View} {back : U64} {a : Vec.Registers} {mem : Contents}

/-- **`emit_correct` for a function `prog` on arrays of smaller words**: the array is handed over as `UInt32`, and the buffer holds the
elements of `prog xs` as `UInt32`, with zeros above. -/
theorem narrow_correct (n32 : n ≤ 32) (n0 : 0 < n) {prog : Array α → Array α} (e : prog = emit c g)
    {f f' : Found} {file symbol code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check (emitPlan name (c.widen 32 true) (g.widen 32 true) cs) f f' (Installed.bits code) = true)
    (hk : Image.check file symbol code callers = .ok rep) (hv : rep.view.machine = .x86_64) {P n' : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view n' m) {site : Nat} (hs : site ∈ rep.sites)
    (hm : Agree (Used (n' + rep.addr) code.size (n' + site)) m fp v mem) (rip : a.int.rip = Bits.ofNat 64 (n' + site)) {xs : Array α}
    (s : ArrayCall h fp v (isCall m (n' + site)) back (wide xs) a mem) :
    Vec.Reaches h fp v (fun b mem' => Sent (Goes (c.widen 32 true) (g.widen 32 true) (wide xs) a) v (wide xs) (wide (prog xs)) a b mem' ∧
      Done (emitPlan name (c.widen 32 true) (g.widen 32 true) cs) [.bytes (flat (wide xs))] v (isCall m (n' + site)) (n' + site) back a mem b mem')
      a mem := by
  subst e
  rw [wide_emit n32 n0]
  exact emit_correct rfl hc hk hv hl hs hm rip s

end Entry
