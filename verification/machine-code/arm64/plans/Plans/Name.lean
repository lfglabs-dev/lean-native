import Plans.Emit
import Plans.Gather
import Plans.Moved
import Plans.Size
import Rules.Name

/-!
# The name of a plan says what it computes

The name of a plan for `emit c g`, `total g i` or `joined op g i` holds the terms, one letter for each constructor, in letters, digits and
`_`; so `planOf?` makes the plan again from its name.
-/

namespace Entry

/-- Whether the kernels of a plan are small enough and compile. Constants in registers add parts, so each choice of them is asked. -/
def Plan.ok (p : Plan) : Bool := p.fits && (compile p).isSome

/-- The plan with the largest number of constants in registers whose kernels are `ok`: the choice cannot be wrong, only slow. It does not look
at the terms, so it is only for `emitPlan?` and `mixPlan?`, which do. -/
private def mostConstants (lits : List Nat) (plan : List Nat → Option Plan) : Option Plan :=
  let all := (1 :: lits).eraseDups
  ((List.range (min 8 all.length + 1)).reverse.map all.take).findSome? fun cs => (plan cs).filter Plan.ok

/-- Whether the terms and the kernels for `emit c g` are below the limit of `Rules/Size.lean`, with vectors and without. Every step is one of
those that `emitPlan` takes, and starts only if the one before it gave something small enough: `&&` and `passesFit` stop there. -/
def emitFits (c : Term 32 .cond) (g : Term 32 .word) : Bool :=
  Term.passesFit [Term.simp] c && Term.passesFit [Term.simp] g &&
  Term.passesFit lanePasses (c.simp.widen 64 true) && Term.passesFit lanePasses (g.simp.widen 64 true) &&
  [none, some []].all fun cs => (emitPlan "" c g cs).all Plan.fits

/-- The same for `total g i` and `joined op g i`. -/
def mixFits {m : Nat} (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) : Bool :=
  Term.passesFit [Term.simp] g && Term.passesFit (gatherPasses n m op true) (g.simp.widen 64 (op != .add)) &&
  [none, some []].all fun cs => (mixPlan "" n op g i cs).all Plan.fits

/-- The plan for `emit c g`, if everything on the way to it is small enough and the kernels compile: with vectors, or else without. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan :=
  let plan := emitPlan (emitName c g) c g
  if emitFits c g then mostConstants (g.simp.lane.lits ++ c.simp.lane.lits) (plan ∘ some) <|> (plan none).filter Plan.ok
  else none

/-- The plan for `total g i` or `joined op g i` on elements of `n` bits, under the same two conditions: with vectors, or else without. -/
def mixPlan? {m : Nat} (name : String) (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) : Option Plan :=
  let plan := mixPlan name n op g i
  if mixFits n op g i then mostConstants (gatherTerm n op g true).lits (plan ∘ some) <|> (plan none).filter Plan.ok
  else none

/-! ## From what the search returns to the plan

A plan is chosen by programs that nobody has to trust: the theorems below say that whatever `planOf s` gives is a plan for `s`, so that
`emit_correct`, `sends_correct` and `mixed_correct` hold for it. -/

/-- Whether everything on the way to the plan for `s` is small enough. -/
def Spec.fits : Spec → Bool
  | .emit c g => emitFits c g
  | .total n g i => mixFits n .add g i
  | .joined n op g i => mixFits n (.join op) g i

/-- The plan for `s`. None if something on the way to it is too large. -/
def planOf : Spec → Option Plan
  | .emit c g => emitPlan? c g
  | .total n g i => mixPlan? (Spec.total n g i).text n .add g i
  | .joined n op g i => mixPlan? (Spec.joined n op g i).text n (.join op) g i

/-- The plan with this name. -/
def planOf? (name : String) : Option Plan := (Spec.read name).bind planOf

private theorem mostConstants_plan {lits : List Nat} {plan : List Nat → Option Plan} {p : Plan} (h : mostConstants lits plan = some p) :
    (∃ cs, plan cs = some p) ∧ p.ok = true := by
  obtain ⟨cs, -, h⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨⟨cs, (Option.filter_eq_some_iff.1 h).1⟩, (Option.filter_eq_some_iff.1 h).2⟩

private theorem either_plan {lits : List Nat} {plan : Option (List Nat) → Option Plan} {p : Plan}
    {small : Bool} (h : (if small then mostConstants lits (plan ∘ some) <|> (plan none).filter Plan.ok else none) = some p) :
    (∃ cs, plan cs = some p) ∧ p.ok = true := by
  replace h := (Option.ite_none_right_eq_some.1 h).2
  cases e : mostConstants lits (plan ∘ some) with
  | some q => rw [e] at h; cases h; exact (mostConstants_plan e).imp_left fun ⟨cs, h⟩ => ⟨some cs, h⟩
  | none => rw [e] at h; exact ⟨⟨none, (Option.filter_eq_some_iff.1 h).1⟩, (Option.filter_eq_some_iff.1 h).2⟩

/-- `emit_correct` and `sends_correct` hold for the plan of `emit c g`. -/
theorem planOf_emit {c : Term 32 .cond} {g : Term 32 .word} {p : Plan} (h : planOf (.emit c g) = some p) :
    ∃ cs, emitPlan (emitName c g) c g cs = some p := (either_plan h).1

/-- `mixed_correct` holds for the plan of `total g i`. -/
theorem planOf_total {n m : Nat} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.total n g i) = some p) :
    ∃ cs, mixPlan (Spec.total n g i).text n .add g i cs = some p := (either_plan h).1

/-- `mixed_correct` holds for the plan of `joined op g i`. -/
theorem planOf_joined {n m : Nat} {op : Join} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.joined n op g i) = some p) :
    ∃ cs, mixPlan (Spec.joined n op g i).text n (.join op) g i cs = some p := (either_plan h).1

/-- The kernels of a plan that `planOf` gives are below the limit, with the constants that it chose. -/
theorem planOf_fits {s : Spec} {p : Plan} (h : planOf s = some p) : p.fits = true := by
  have : p.ok = true := by cases s <;> exact (either_plan h).2
  exact (Bool.and_eq_true_iff.1 this).1

end Entry
