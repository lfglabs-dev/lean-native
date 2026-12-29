/-!
# The functions that an entry computes

Ordinary Lean functions, and nothing else: a proof that a function of a program is one of them needs this module and the program's own
imports only.
-/

namespace Entry

/-- **The user's function.** -/
def multiplesOf3 (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 3 == 0)

/-- The plans, by name: what machine code there is for functions of a program. -/
inductive PlanName where
  | filterMod3

/-- The function that the machine code of a plan computes: `plan_correct`. A program gets the code only with a proof of
`f = PlanName.denote p`. -/
def PlanName.denote : PlanName → Array UInt32 → Array UInt32
  | .filterMod3 => multiplesOf3

end Entry
