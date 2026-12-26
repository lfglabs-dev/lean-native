import Entry.Emit
import Entry.Files
import Rules.Name
import Entry.Fold
import Entry.Reduce

/-!
# The name of a plan says what it computes

`x86-entry check` gets the names of the plans and nothing else. The name of a plan for `emit c g`, `total g i` or `joined op g i` holds the terms, one letter for each
constructor, in letters, digits and `_`; so `check` makes the plan again from its name.
-/

namespace Entry

/-- The largest number of constants in registers for which the kernel compiles: the choice cannot be wrong, only slow. -/
def constants (c : Term 32 .cond) (g : Term 32 .word) : Option (List Nat) :=
  let (c, g) := (c.simp, g.simp)
  let all := (g.lits ++ c.lits).eraseDups
  ((List.range (min 8 all.length + 1)).reverse.map all.take).find? fun cs => ((emitFast "" c g cs).bind (X86Lower.compile ·)).isSome

/-- The plan for `emit c g`, if it has a version for sixteen words at a time. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan := (constants c g).map (emitPlan (emitName c g) c g)

/-- The plan for `total g i` on elements of `n` bits, for the first choice of the vectors for which the kernel compiles. None: there is no
version with vectors. -/
def foldPlan? {m : Nat} (n : Nat) (g : Term m .word) (i : Nat) : Option Plan := do
  let g' := g.widen 64 false
  let plan := foldPlan s!"total_u{n}_u{m}_{i}_{g.text}" n g' i
  let choices := if shortBody n g' then X86Lower.choices else X86Lower.choices.filter (·.1 == 0) ++ X86Lower.choices
  let v ← choices.find? fun v => ((plan v).fast.bind fun k => X86Lower.compile k.1).isSome
  let some (k, _) := (plan v).fast | none
  if k.body matches .for_ .. then none else return plan v

/-- The plan for `joined op g i` on elements of `n` bits, with as many constants in registers as `constants`. -/
def joinPlan? {m : Nat} (n : Nat) (op : Join) (g : Term m .word) (i : Nat) : Option Plan := do
  let g' := g.widen 64 true
  let plan := joinPlan s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}" n op g' (i % 2 ^ m)
  let all := (foldTerm n g').lits.eraseDups
  let cs ← ((List.range (min 8 all.length + 1)).reverse.map all.take).find? fun cs =>
    ((plan cs).fast.bind fun k => X86Lower.compile k.1).isSome
  return plan cs

def makers : Makers Plan := { name := (·.name), emit := emitPlan?, total := foldPlan?, joined := joinPlan? }

/-- The plan with this name. -/
def planOf? : String → Option Plan := makers.planOf?

/-- From how many elements on the plan is called. Measured (`test/buildexe/kinds.py`), and only a choice: maps and sums, with a short and with a
long body, filters, and the other loops. -/
def least (p : Plan) : Nat :=
  let long := p.needs.contains .avx512f
  if p.name.startsWith "emit_u32_T" then if long then 16 else 8
  else if p.name.startsWith "emit" then 32
  else if p.name.startsWith "join" then 8
  else if long then 24 else 8

end Entry
