import Entry.User
open Entry
run_cmd do
  let some b := compile filterPlan | throwError "no"
  IO.FS.writeFile "OptionC/Certificate.lean" s!"import OptionC.Bytes

/-! The bytes of the one plan, as `compile` makes them (written by `gen.lean`), and the kernel's check of them. -/

namespace OptionC

def filterBytes : ByteArray := ⟨#{b.bytes.map (·.toNat)}⟩

theorem filterBytes_ok : ∃ f g, Entry.check Entry.filterPlan f g (Installed.bits filterBytes) = true := by
  have h : (Entry.compile Entry.filterPlan).map (·.bytes) = some (Installed.bits filterBytes) := by decide +kernel
  rcases hc : Entry.compile Entry.filterPlan with _ | b
  · rw [hc] at h; cases h
  · rw [hc] at h
    have e : b.bytes = Installed.bits filterBytes := Option.some.inj h
    exact ⟨b.base, b.fast, e ▸ Entry.compile_check hc⟩

end OptionC
"
