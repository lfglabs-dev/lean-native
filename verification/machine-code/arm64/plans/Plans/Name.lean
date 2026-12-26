import Plans.Emit
import Plans.Gather
import Plans.Moved
import Rules.Name

/-!
# The name of a plan says what it computes

The name of a plan for `emit c g`, `total g i` or `joined op g i` holds the terms, one letter for each constructor, in letters, digits and
`_`; so `planOf?` makes the plan again from its name.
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

/-! ## From what the search returns to the plan

A plan is chosen by programs that nobody has to trust: the theorems below say that whatever `planOf s` gives is a plan for `s`, so that
`emit_correct`, `sends_correct` and `mixed_correct` hold for it. -/

/-- The plan for `s`. -/
def planOf : Spec → Option Plan
  | .emit c g => emitPlan? c g
  | .total n g i => mixPlan? (Spec.total n g i).text n .add g i
  | .joined n op g i => mixPlan? (Spec.joined n op g i).text n (.join op) g i

/-- The plan with this name. -/
def planOf? (name : String) : Option Plan := (Spec.read name).bind planOf

theorem mostConstants_plan {lits : List Nat} {plan : List Nat → Option Plan} {p : Plan} (h : mostConstants lits plan = some p) :
    ∃ cs, plan cs = some p := by
  obtain ⟨cs, -, h⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨cs, (Option.filter_eq_some_iff.1 h).1⟩

theorem either_plan {lits : List Nat} {plan : Option (List Nat) → Option Plan} {ok : Plan → Bool} {p : Plan}
    (h : (mostConstants lits (plan ∘ some) <|> (plan none).filter ok) = some p) : ∃ cs, plan cs = some p := by
  cases e : mostConstants lits (plan ∘ some) with
  | some q => rw [e] at h; cases h; exact (mostConstants_plan e).elim fun cs h => ⟨some cs, h⟩
  | none => rw [e] at h; exact ⟨none, (Option.filter_eq_some_iff.1 h).1⟩

/-- `emit_correct` and `sends_correct` hold for the plan of `emit c g`. -/
theorem planOf_emit {c : Term 32 .cond} {g : Term 32 .word} {p : Plan} (h : planOf (.emit c g) = some p) :
    ∃ cs, emitPlan (emitName c g) c g cs = some p := either_plan h

/-- `mixed_correct` holds for the plan of `total g i`. -/
theorem planOf_total {n m : Nat} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.total n g i) = some p) :
    ∃ cs, mixPlan (Spec.total n g i).text n .add g i cs = some p := either_plan h

/-- `mixed_correct` holds for the plan of `joined op g i`. -/
theorem planOf_joined {n m : Nat} {op : Join} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.joined n op g i) = some p) :
    ∃ cs, mixPlan (Spec.joined n op g i).text n (.join op) g i cs = some p := either_plan h

end Entry
