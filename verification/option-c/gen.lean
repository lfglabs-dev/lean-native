import Entry.User
open Entry
run_cmd do
  let some b := compile filterPlan | throwError "no"
  let k := b.bytes.foldr (fun x k => k <<< 8 ||| x.toNat) 0
  let lits := s!"{b.bytes.length} 0x{String.ofList (Nat.toDigits 16 k)}"
  IO.FS.writeFile "OptionC/Certificate.lean" s!"import OptionC.Bytes

/-! The bytes of the one plan, as `compile` makes them (written by `gen.lean`), and the kernel's check of them. -/

namespace OptionC


theorem filterBytes_ok : ∃ f g, Entry.check Entry.filterPlan f g (Installed.bits (bytesOf {lits})) = true := by
  have h : (Entry.compile Entry.filterPlan).map (·.bytes) = some (Installed.bits (bytesOf {lits})) := by decide +kernel
  rcases hc : Entry.compile Entry.filterPlan with _ | b
  · rw [hc] at h; cases h
  · rw [hc] at h
    have e : b.bytes = Installed.bits (bytesOf {lits}) := Option.some.inj h
    exact ⟨b.base, b.fast, e ▸ Entry.compile_check hc⟩

end OptionC
"
  IO.FS.writeFile "OptionC/User.lean" s!"import OptionC.Program
import OptionC.Certificate

/-! What `x86-entry` would hand over: one theorem about the user's function `f` and the bytes (written by `gen.lean`). -/

theorem f_bytes : OptionC.Computes {lits} f := OptionC.computes .filterMod3 OptionC.filterBytes_ok rfl
"
