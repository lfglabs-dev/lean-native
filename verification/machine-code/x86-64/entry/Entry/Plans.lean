import Entry.Slots
import Entry.Spec

/-! # The plan behind each name

That the machine code of `p.plan` computes `p.denote` is the theorem `plan_correct`, for all names. -/

namespace Entry

def PlanName.plan : PlanName → Plan
  | .filterMod3 => filterPlan

def PlanName.all : List PlanName := [.filterMod3]

theorem PlanName.mem_all : ∀ p : PlanName, p ∈ all
  | .filterMod3 => .head _

end Entry
