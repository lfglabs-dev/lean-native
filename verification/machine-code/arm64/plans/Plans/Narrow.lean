import Plans.EmitUser
import Rules.Wide

/-!
# Arrays of smaller words

An `Array UInt8` or `Array UInt16` lies in memory as an `Array UInt32` with the same numbers: each element is a word of 8 bytes that holds
`2 * v + 1`. So the entry for `UInt32` serves them too, also when the elements of the result have another type (`Rules/Wide.lean`).
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower LeanNative.Backend.TargetIR

variable {α β : Type} {n k : Nat} [Word α n] [Word β k] {name : String} {c : Term 32 .cond} {g : Term 32 .word} {cut : Option Cut} {words : Option Words}
  {cpu : Cpu} {xs : Array α} {s : St} {p : Plan}

/-- **`emit_correct` for a function `prog` on arrays of smaller words**: the array is handed over as `UInt32`, and the second object holds the
elements of `prog xs` as `UInt32`, with zeros above. -/
theorem sends_correct {prog : Array α → Array β} (e : ∀ xs, Sends xs (prog xs) c g) (hp : emitPlan name c g cut words = some p)
    {f k : Found} {file fn code : ByteArray} {callers : List ByteArray} {rep : Image.Report}
    (hc : checkMoved objectMoves (Keep.check p f k) (Installed.bits code) = true)
    (hk : Image.check file fn code callers = .ok rep) (hv : rep.view.machine = .aarch64) {P b : Nat} {m : Image.Memory}
    (hl : Image.Loaded P file rep.view b m) (cpuProg : CpuProgram) {site : Nat} (hsite : site ∈ rep.sites)
    (hpc : s.pc = BitVec.ofNat 64 (b + site)) (hm : Installed.Agree m s.mem) (hs : ObjectCall cpu (wide xs) s) :
    ∃ call : Bool, Reaches cpu cpuProg
      (ObjectAnswer (wide xs) (wide (prog xs)) s (if call then s.pc + 4#64 else s.regs.regs 30#5)) s := by
  rw [show wide (prog xs) = _ from e xs]
  exact emit_correct (fun _ => rfl) hp hc hk hv hl cpuProg hsite hpc hm hs

end Entry
