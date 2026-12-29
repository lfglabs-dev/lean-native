import OptionC.Program
import Entry.User

/-! Only for the alternative "certificate checked once": what each build would still check. -/

def OptionC.spec : Array UInt32 → Array UInt32 := Entry.PlanName.filterMod3.denote

theorem f_eq : f = OptionC.spec := rfl
