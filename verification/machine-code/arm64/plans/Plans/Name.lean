import Plans.Emit
import Plans.GatherPlan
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

/-! ## The shape of a fold -/

def Term.size {n : Nat} : {k : Kind} → Term n k → Nat
  | _, .x | _, .lit _ | _, .bool _ => 0
  | _, .bin _ a b | _, .cmp _ a b | _, .and a b | _, .or a b => a.size + b.size + 1
  | _, .ite c a b => c.size + a.size + b.size + 1
  | _, .not a => a.size + 1

/-- The words that a term is made of, itself too. -/
def Term.words {n : Nat} : {k : Kind} → Term n k → List (Term n .word)
  | _, .x => [.x]
  | _, .lit v => [.lit v]
  | _, .bool _ => []
  | _, .bin op a b => .bin op a b :: (a.words ++ b.words)
  | _, .ite c a b => .ite c a b :: (c.words ++ a.words ++ b.words)
  | _, .cmp _ a b | _, .and a b | _, .or a b => a.words ++ b.words
  | _, .not a => a.words

/-- `t` with the element in place of `s`. -/
def Term.without {n : Nat} (s : Term n .word) : {k : Kind} → Term n k → Term n k
  | _, .bin op a b => if .bin op a b = s then .x else .bin op (without s a) (without s b)
  | _, .ite c a b => if .ite c a b = s then .x else .ite (without s c) (without s a) (without s b)
  | _, .cmp op a b => .cmp op (without s a) (without s b)
  | _, .and a b => .and (without s a) (without s b)
  | _, .or a b => .or (without s a) (without s b)
  | _, .not a => .not (without s a)
  | _, t => t

/-- What `t` uses more than once becomes a step, if the rest does not need the element itself. -/
def cutSteps : (most : Nat) → Term 64 .word → List (Term 64 .word) × Term 64 .word
  | 0, t => ([], t)
  | n + 1, t =>
    let ws := t.words
    let good := ws.filter fun s =>
      let k := ws.count s
      2 ≤ (k - 1) * s.size && ws.count .x == k * s.words.count .x
    match good.foldl (fun (b : Option (Term 64 .word)) s => match b with
      | some a => if s.size < a.size then some s else b
      | none => some s) none with
    | some s => let (ps, o) := cutSteps n (Term.without s t); (s :: ps, o)
    | none => ([], t)

/-- Shapes for the body `t`, the best first: a constant without a register costs more than a test of the loop. -/
def shapes (op : Mix) (t : Term 64 .word) : List Shape :=
  let late := op.isJoin && t = .x
  let (steps, outer) := if late then ([], .x) else cutSteps 8 t.onSlot
  let (steps, outer) := if op.twice && outer != .x then (steps ++ [outer], .x) else (steps, outer)
  let all := ((steps ++ [outer]).flatMap Term.lits).eraseDups
  ((List.range (min 12 all.length + 1)).reverse.map all.take).flatMap fun cs => [3, 2, 1, 0].map fun e => { e, steps, outer, late, cs }

/-- The plan for `total g i` or `joined op g i` on elements of `n` bits, if the kernel compiles: with vectors, or else without. -/
def mixPlan? {m : Nat} (name : String) (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) : Option Plan :=
  let plan (sh : Option Shape) := (mixPlan name n op g i sh).filter fun p => (compile p).isSome
  (shapes op (gatherTerm n op g true)).findSome? (plan ∘ some) <|> plan none

def makers : Makers Plan where
  name := (·.name)
  emit := emitPlan?
  total {m} n g i := mixPlan? s!"total_u{n}_u{m}_{i}_{g.text}" n .add g i
  joined {m} n op g i := mixPlan? s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}" n (.join op) g i

/-- The plan with this name. -/
def planOf? : String → Option Plan := makers.planOf?

end Entry
