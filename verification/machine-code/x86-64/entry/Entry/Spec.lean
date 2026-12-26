/-!
# The functions that an entry computes

Ordinary Lean functions, and nothing else: `build-exe` proves that a function of a program is one of them, with this module
and the program's own imports only.
-/

namespace Entry

/-- **The user's function.** -/
def multiplesOf3 (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 3 == 0)

end Entry
