import Entry.EmitUser
import Entry.Wide

/-!
# Arrays of smaller words

An `Array UInt8` or `Array UInt16` lies in memory as an `Array UInt32` with the same numbers: each element is a word of 8 bytes that holds
`2 * v + 1`. So the entry for `UInt32` serves them too, also when the elements of the result have another type (`Wide.lean`).
-/

namespace Entry

open X86 X86.User X86.User.Linux Kernels X86Lower LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open Installed (Agree Used isCall)
open Word (word bits_word)

variable {α β : Type} {n k : Nat} [Word α n] [Word β k] {c : Term 32 .cond} {g : Term 32 .word}

variable {name : String} {cs : List Nat} {h : UserConfig} {fp : Footprint} {v : View} {back : U64} {a : Vec.Registers} {mem : Contents}

/-- **`emit_correct` for a function `prog` on arrays of smaller words**: the array is handed over as `UInt32`, and the buffer holds the
elements of `prog xs` as `UInt32`, with zeros above. -/
theorem sends_correct {prog : Array α → Array β} (e : ∀ xs, Sends xs (prog xs) c g)
    {f f' : Found} {file symbol code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : check (emitPlan name c g cs) f f' (Installed.bits code) = true)
    (hk : Image.check file symbol code callers = .ok rep) (hv : rep.view.machine = .x86_64) {P n' : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view n' m) {site : Nat} (hs : site ∈ rep.sites)
    (hm : Agree (Used (n' + rep.addr) code.size (n' + site)) m fp v mem) (rip : a.int.rip = Bits.ofNat 64 (n' + site)) {xs : Array α}
    (s : ArrayCall h fp v (isCall m (n' + site)) back (wide xs) a mem) :
    Vec.Reaches h fp v (fun b mem' => Sent (Goes c g (wide xs) a) v (wide xs) (wide (prog xs)) a b mem' ∧
      Done (emitPlan name c g cs) [.bytes (flat (wide xs))] v (isCall m (n' + site)) (n' + site) back a mem b mem')
      a mem := by
  rw [show wide (prog xs) = _ from e xs]
  exact emit_correct rfl hc hk hv hl hs hm rip s

end Entry
