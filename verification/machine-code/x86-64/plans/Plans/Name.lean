import Plans.FoldUser
import Plans.Size
import Rules.Name
import Entry.Receipt

/-!
# The name of a plan says what it computes

The name of a plan for `emit c g`, `total g i` or `joined op g i` holds the terms, one letter for each constructor, in letters, digits and
`_`; so `planOf?` makes the plan again from its name.
-/

namespace Entry

/-! ## The shape of the loops

`Emit.lean` and `Reduce.lean` leave it free, and prove every choice right. This picks one. -/

/-- The shapes to try, in this order: as many constants in registers as possible, then as many blocks in a round. A round of a long body has
fewer blocks. `ops`: how many operations the step has; `ds`: the words that it needs more than once. -/
def shapes (lits : List Nat) (ops : Nat) (ds : List (Term 64 .word)) : List Shape :=
  let all := lits.eraseDups
  let es := [3, 2, 1, 0].filter fun e => e = 0 ∨ 2 ^ e * (ops + 3) ≤ 100
  [shared ds, []].eraseDups.flatMap fun d => (List.range (min 11 all.length + 1)).reverse.flatMap fun k => es.map fun e => ⟨e, all.take k, d, d, false⟩

/-- Whether the kernels of a plan are small enough and compile, the one for AVX-512 too. -/
def Plan.ok (p : Plan) : Bool := p.fits && (p.fast.bind fun k => X86Lower.compile k.1).isSome && (X86Lower.compile p.base).isSome

/-- The first plan that is `ok`. It does not look at the terms, so it is only for `emitPlan?` and `wordPlan?`, which do. The test does not
name the plan: where two plans differ, the kernel of Lean would unfold the count of their parts (`test/Wrong/Makers.lean`). -/
private def firstPlan (plan : Shape → Plan) (hs : List Shape) : Option Plan := (hs.map plan).find? Plan.ok

/-- The passes that a term goes through: `slotCond` and `slotWord` for `emit`, `slotTerm` for a fold. -/
def emitPasses {k : Kind} : List (Term 64 k → Term 64 k) := [Term.simp, Term.thin (2 ^ 32 - 1), (·.after unslot)]
def wordPasses (n : Nat) : List (Term 64 .word → Term 64 .word) := [Term.simp, Term.thin (2 ^ n - 1), Term.inSlot]

/-- The shapes for `emit c g`, for terms that are small enough. The step names the condition twice, to compress and to count. -/
def emitShapes (c : Term 32 .cond) (g : Term 32 .word) : List Shape :=
  let (c', g') := (slotCond 32 (c.widen 64 true), odd (slotWord 32 (g.widen 64 true)))
  shapes (g'.lits ++ c'.lits) (c'.ops + g'.ops) (g'.twice (c'.twice (c'.twice ([], [])))).2

/-- The shapes for the fold of `g'` with `op` on elements of `n` bits, for a term that is small enough. First with the shift behind the loop, if
that makes the step shorter and `fit` allows it. The minimum and the maximum of two words name each of them twice. -/
def wordShapes (n : Nat) (fit : Shape → Shape) (op : Mix) (g' : Term 64 .word) : List Shape :=
  let t := slotTerm n g'
  let again (t : Term 64 .word) := (if op matches .join .min | .join .max then t.twice (t.twice ([], [])) else t.twice ([], [])).2
  let lates := match late op t with
    | some (h, _) =>
      if h.ops < t.ops then (shapes h.lits h.ops (again h)).map fun (s : Shape) => { s with words := shared (again t), late := true } else []
    | none => []
  lates.filter (fun s => (fit s).late) ++ shapes t.lits t.ops (again t)

/-- Whether the terms on the way to the kernels for `emit c g` are below the limit of `Rules/Size.lean`. Every pass starts only if the one before
it gave something small enough: `&&` and `passesFit` stop there. -/
def emitFits (c : Term 32 .cond) (g : Term 32 .word) : Bool :=
  c.fits && g.fits && Term.passesFit emitPasses (c.widen 64 true) && Term.passesFit emitPasses (g.widen 64 true)

/-- The plan for `emit c g`, if everything on the way to it is small enough and it has a version for eight slots at a time. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan :=
  if emitFits c g then firstPlan (emitPlan (emitName c g) (c.widen 64 true) (g.widen 64 true)) (emitShapes c g) else none

/-- The plan for the fold of `g'`, under the same two conditions. `s` gives the name; it and the sizes are checked by `foldPlan?` and
`joinPlan?`, the only callers. -/
private def wordPlan? (s : Spec) (n : Nat) (fit : Shape → Shape) (op : Mix) (g' : Term 64 .word) (i : Nat) : Option Plan :=
  if Term.passesFit (wordPasses n) g' then firstPlan (fun w => foldPlan s.text n op g' i (fit w)) (wordShapes n fit op g') else none

/-- The sizes for which `fold_correct` and `join_correct` hold. `Spec.read` takes the names of others too. -/
def Sized (n m : Nat) : Prop := n ≤ 32 ∧ n ≤ m ∧ m ≤ 64 ∧ 0 < m
instance (n m : Nat) : Decidable (Sized n m) := inferInstanceAs (Decidable (_ ∧ _))

/-- The plan for `total g i` on elements of `n` bits. -/
def foldPlan? {m : Nat} (n : Nat) (g : Term m .word) (i : Nat) : Option Plan :=
  if Sized n m ∧ g.fits then wordPlan? (.total n g i) n (·.fit m) .add (g.widen 64 false) i else none

/-- The plan for `joined op g i` on elements of `n` bits. -/
def joinPlan? {m : Nat} (n : Nat) (op : Join) (g : Term m .word) (i : Nat) : Option Plan :=
  if Sized n m ∧ g.fits then wordPlan? (.joined n op g i) n id (.join op) (g.widen 64 true) (i % 2 ^ m) else none

/-! ## From what the search returns to the plan

A plan is chosen by programs that nobody has to trust: the theorems below say that whatever `planOf s` gives is a plan for `s`, so that
`emit_correct`, `sends_correct`, `fold_correct` and `join_correct` hold for it. -/

/-- Whether everything on the way to the plan for the fold of `g'` is small enough: the terms, and then the kernels for one of the shapes. -/
def wordFits (n : Nat) (fit : Shape → Shape) (op : Mix) (g' : Term 64 .word) (i : Nat) : Bool :=
  Term.passesFit (wordPasses n) g' && ((wordShapes n fit op g').map fun w => foldPlan "" n op g' i (fit w)).any Plan.fits

/-- The same for `s`. If not, this is the reason that `planOf` gives none. -/
def Spec.fits : Spec → Bool
  | .emit c g => emitFits c g && ((emitShapes c g).map (emitPlan "" (c.widen 64 true) (g.widen 64 true))).any Plan.fits
  | .total (m := m) n g i => g.fits && wordFits n (·.fit m) .add (g.widen 64 false) i
  | .joined (m := m) n op g i => g.fits && wordFits n id (.join op) (g.widen 64 true) (i % 2 ^ m)

/-- The plan for `s`. None if something on the way to it is too large. -/
def planOf : Spec → Option Plan
  | .emit c g => emitPlan? c g
  | .total n g i => foldPlan? n g i
  | .joined n op g i => joinPlan? n op g i

/-- The plan with this name. -/
def planOf? (name : String) : Option Plan := (Spec.read name).bind planOf

private theorem firstPlan_plan {small : Bool} {plan : Shape → Plan} {hs : List Shape} {p : Plan}
    (h : (if small then firstPlan plan hs else none) = some p) : (∃ w, plan w = p) ∧ p.ok = true := by
  replace h := (Option.ite_none_right_eq_some.1 h).2
  obtain ⟨w, -, e⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  exact ⟨⟨w, e⟩, List.find?_some h⟩

/-- `emit_correct` and `sends_correct` hold for the plan of `emit c g`. -/
theorem planOf_emit {c : Term 32 .cond} {g : Term 32 .word} {p : Plan} (h : planOf (.emit c g) = some p) :
    ∃ w, emitPlan (emitName c g) (c.widen 64 true) (g.widen 64 true) w = p := (firstPlan_plan h).1

/-- `fold_correct` holds for the plan of `total g i`, and its sizes are right. -/
theorem planOf_total {n m : Nat} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.total n g i) = some p) :
    Sized n m ∧ ∃ w : Shape, foldPlan (Spec.total n g i).text n .add (g.widen 64 false) i (w.fit m) = p := by
  obtain ⟨hs, h⟩ := Option.ite_none_right_eq_some.mp h
  exact ⟨hs.1, (firstPlan_plan h).1⟩

/-- `join_correct` holds for the plan of `joined op g i`, and its sizes are right. -/
theorem planOf_joined {n m : Nat} {op : Join} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.joined n op g i) = some p) :
    Sized n m ∧ ∃ w, foldPlan (Spec.joined n op g i).text n (.join op) (g.widen 64 true) (i % 2 ^ m) w = p := by
  obtain ⟨hs, h⟩ := Option.ite_none_right_eq_some.mp h
  exact ⟨hs.1, (firstPlan_plan h).1⟩

/-- The kernels of a plan that `planOf` gives are below the limit, with the shape that it chose. -/
theorem planOf_fits {s : Spec} {p : Plan} (h : planOf s = some p) : p.fits = true := by
  have : p.ok = true := by
    cases s with
    | emit => exact (firstPlan_plan h).2
    | total | joined => exact (firstPlan_plan (Option.ite_none_right_eq_some.mp h).2).2
  exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 this).1).1

/-- From how many elements on the plan of a function with a word as its result is called. Measured (`test/time/time.py`), and only a choice.
A function with an array as its result has the limit of `arrayWrapper`. -/
def least (p : Plan) : Nat := if p.needs.contains .avx512f then 24 else 8

end Entry
