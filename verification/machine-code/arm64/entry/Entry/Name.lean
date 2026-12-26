import Entry.Emit
import Entry.Gather
import Entry.Moved
import Rules.Name

/-!
# The name of a plan says what it computes

`arm64-entry check` gets the names of the plans and nothing else. The name of a plan for `emit c g`, `total g i` or `joined op g i`
holds the terms, one letter for each constructor, in letters, digits and `_`; so `check` makes the plan again from its name.
-/

namespace Entry

/-- The plan with the largest number of constants in registers for which the kernels compile: the choice cannot be wrong, only slow. -/
def mostConstants (lits : List Nat) (plan : List Nat → Option Plan) : Option Plan :=
  let all := (1 :: lits).eraseDups
  ((List.range (min 8 all.length + 1)).reverse.map all.take).findSome? fun cs => (plan cs).filter fun p => (compile p).isSome

/-- The plan for `emit c g`, if the kernels compile: with vectors, or else without. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan :=
  let plan := emitPlan (emitName c g) c g
  mostConstants (g.simp.lane.lits ++ c.simp.lane.lits) (plan ∘ some) <|> (plan none).filter fun p => (compile p).isSome

/-- The plan for `total g i` or `joined op g i` on elements of `n` bits, if the kernel compiles: with vectors, or else without. -/
def mixPlan? {m : Nat} (name : String) (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) : Option Plan :=
  let plan := mixPlan name n op g i
  mostConstants (gatherTerm n op g true).lits (plan ∘ some) <|> (plan none).filter fun p => (compile p).isSome

def makers : Makers Plan where
  name := (·.name)
  emit := emitPlan?
  total {m} n g i := mixPlan? s!"total_u{n}_u{m}_{i}_{g.text}" n .add g i
  joined {m} n op g i := mixPlan? s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}" n (.join op) g i

/-- The plan with this name. -/
def planOf? : String → Option Plan := makers.planOf?

end Entry
