import OptionC.Program
import OptionC.Certificate

/-! What `x86-entry` would hand over: one theorem about the user's function `f` and the bytes. -/

theorem f_bytes : OptionC.Computes OptionC.filterBytes f :=
  let ⟨_, _, h⟩ := OptionC.filterBytes_ok
  OptionC.computes .filterMod3 h rfl
