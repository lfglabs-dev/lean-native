import Plans.FoldUser
import Rules.Name
import Entry.Files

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

/-- The first plan of which both kernels compile. -/
def firstPlan (plan : Shape → Plan) (hs : List Shape) : Option Plan :=
  (hs.map plan).find? fun p => (p.fast.bind fun k => X86Lower.compile k.1).isSome && (X86Lower.compile p.base).isSome

/-- The plan for `emit c g`, if it has a version for eight slots at a time. The step names the condition twice, to compress and to count. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan :=
  let (c', g') := (slotCond 32 (c.widen 64 true), odd (slotWord 32 (g.widen 64 true)))
  firstPlan (emitPlan (emitName c g) (c.widen 64 true) (g.widen 64 true))
    (shapes (g'.lits ++ c'.lits) (c'.ops + g'.ops) (g'.twice (c'.twice (c'.twice ([], [])))).2)

/-- The plan for the fold of `g'` with `op` on elements of `n` bits. First with the shift behind the loop, if that makes the step shorter
and `fit` allows it. The minimum and the maximum of two words name each of them twice. -/
def wordPlan? (name : String) (n : Nat) (fit : Shape → Shape) (op : Acc) (g' : Term 64 .word) (i : Nat) : Option Plan :=
  let t := slotTerm n g'
  let again (t : Term 64 .word) := (if op matches .join .min | .join .max then t.twice (t.twice ([], [])) else t.twice ([], [])).2
  let lates := match late op t with
    | some (h, _) => if h.ops < t.ops then (shapes h.lits h.ops (again h)).map fun (s : Shape) => { s with words := shared (again t), late := true } else []
    | none => []
  firstPlan (fun s => foldPlan name n op g' i (fit s)) (lates.filter (fun s => (fit s).late) ++ shapes t.lits t.ops (again t))

/-- The sizes for which `fold_correct` and `join_correct` hold. `Spec.read` takes the names of others too. -/
def Sized (n m : Nat) : Prop := n ≤ 32 ∧ n ≤ m ∧ m ≤ 64 ∧ 0 < m
instance (n m : Nat) : Decidable (Sized n m) := inferInstanceAs (Decidable (_ ∧ _))

/-- The plan for `total g i` on elements of `n` bits. None: there is no version with vectors. -/
def foldPlan? {m : Nat} (n : Nat) (g : Term m .word) (i : Nat) : Option Plan :=
  if Sized n m then wordPlan? (Spec.total n g i).text n (·.fit m) .add (g.widen 64 false) i else none

/-- The plan for `joined op g i` on elements of `n` bits. -/
def joinPlan? {m : Nat} (n : Nat) (op : Join) (g : Term m .word) (i : Nat) : Option Plan :=
  if Sized n m then wordPlan? (Spec.joined n op g i).text n id (.join op) (g.widen 64 true) (i % 2 ^ m) else none

/-! ## From what the search returns to the plan

A plan is chosen by programs that nobody has to trust: the theorems below say that whatever `planOf s` gives is a plan for `s`, so that
`emit_correct`, `sends_correct`, `fold_correct` and `join_correct` hold for it. -/

/-- The plan for `s`. -/
def planOf : Spec → Option Plan
  | .emit c g => emitPlan? c g
  | .total n g i => foldPlan? n g i
  | .joined n op g i => joinPlan? n op g i

/-- The plan with this name. -/
def planOf? (name : String) : Option Plan := (Spec.read name).bind planOf

theorem firstPlan_plan {plan : Shape → Plan} {hs : List Shape} {p : Plan} (h : firstPlan plan hs = some p) : ∃ w, plan w = p := by
  obtain ⟨w, -, e⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  exact ⟨w, e⟩

/-- `emit_correct` and `sends_correct` hold for the plan of `emit c g`. -/
theorem planOf_emit {c : Term 32 .cond} {g : Term 32 .word} {p : Plan} (h : planOf (.emit c g) = some p) :
    ∃ w, emitPlan (emitName c g) (c.widen 64 true) (g.widen 64 true) w = p := firstPlan_plan h

/-- `fold_correct` holds for the plan of `total g i`, and its sizes are right. -/
theorem planOf_total {n m : Nat} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.total n g i) = some p) :
    Sized n m ∧ ∃ w : Shape, foldPlan (Spec.total n g i).text n .add (g.widen 64 false) i (w.fit m) = p := by
  obtain ⟨hs, h⟩ := Option.ite_none_right_eq_some.mp h
  exact ⟨hs, firstPlan_plan h⟩

/-- `join_correct` holds for the plan of `joined op g i`, and its sizes are right. -/
theorem planOf_joined {n m : Nat} {op : Join} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.joined n op g i) = some p) :
    Sized n m ∧ ∃ w, foldPlan (Spec.joined n op g i).text n (.join op) (g.widen 64 true) (i % 2 ^ m) w = p := by
  obtain ⟨hs, h⟩ := Option.ite_none_right_eq_some.mp h
  exact ⟨hs, firstPlan_plan h⟩

/-- From how many elements on the plan of a function with a word as its result is called. Measured (`test/buildexe/kinds.py`), and only a choice.
A function with an array as its result has the limit of `arrayWrapper`. -/
def least (p : Plan) : Nat := if p.needs.contains .avx512f then 24 else 8

end Entry
