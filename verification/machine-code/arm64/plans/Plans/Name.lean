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

/-! ## What is used more than once -/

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

/-! ## The choice of a plan

The choice cannot be wrong, only slow: the best first, and the first one whose kernels compile. A constant without a register costs more than a
test of the loop. -/

/-- With the constants of `lits` in registers or fewer, and with `2 ^ e` blocks in a round or fewer. -/
def choices {α : Type} (lits : List Nat) (e : Nat) (f : Nat → List Nat → α) : List α :=
  let all := lits.eraseDups
  ((List.range (min 12 all.length + 1)).reverse.map all.take).flatMap fun cs => (List.range (e + 1)).reverse.map fun e => f e cs

def compiles (p : Option Plan) : Option Plan := p.filter fun p => (Keep.compile p).isSome

/-- Cuts for `emit c g`: a filter that does not change the slots needs them after the steps, else the steps are for both terms. -/
def cuts (c : Term 32 .cond) (g : Term 32 .word) : List Cut :=
  let r := g.lane.toSlot
  if c = .bool true then
    let (steps, value) := cutSteps 8 r
    choices ((value :: steps).flatMap Term.lits) 3 fun e cs => { e, apart := none, steps, keep := .bool true, value, cs }
  else
    let make (t : Term 64 .word) (apart : Bool) : List Cut := match cutSteps 8 t with
      | (steps, .ite keep value _) =>
        let lits := 8 :: (keep.lits ++ (value :: r :: steps).flatMap Term.lits)
        let value := if apart then r else value
        choices lits 2 fun e cs => match apart, steps with
          | true, p :: steps => { e, apart := some p, steps, keep, value, cs }
          | _, _ => { e, apart := none, steps, keep, value, cs }
      | _ => []
    let alone := make (.ite c.lane.onSlot (.lit 0) (.lit 0)) true
    let both := make (.ite c.lane.onSlot r (.lit 0)) false
    if r = .x then alone else both ++ alone

/-- Words for `emit c g`. -/
def words (c : Term 32 .cond) (g : Term 32 .word) : List Words :=
  choices ((slotCond c).lits ++ (slotWord g).lits) 3 Words.mk

/-- The plan for `emit c g`, if the kernels compile: the words first, then with vectors if there is a cut. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan :=
  let plan := emitPlan (emitName c g) c g
  let w := (words c.simp g.simp).find? fun w => (compiles (plan none (some w))).isSome
  (cuts c.simp g.simp).findSome? (fun k => compiles (plan (some k) w)) <|> compiles (plan none w)

/-- Shapes for a fold with the body `t`. -/
def shapes (op : Mix) (t : Term 64 .word) : List Shape :=
  let late := op.isJoin && t = .x
  let (steps, outer) := if late then ([], .x) else cutSteps 8 t.onSlot
  let (steps, outer) := if op.twice && outer != .x then (steps ++ [outer], .x) else (steps, outer)
  choices ((steps ++ [outer]).flatMap Term.lits) 3 fun e cs => { e, steps, outer, late, cs }

/-- The plan for `total g i` or `joined op g i` on elements of `n` bits, if the kernel compiles: with vectors, or else without. -/
def mixPlan? {m : Nat} (name : String) (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) : Option Plan :=
  let plan (sh : Option Shape) := compiles (mixPlan name n op g i sh)
  (shapes op (gatherTerm n op g true)).findSome? (plan ∘ some) <|> plan none

def makers : Makers Plan where
  name := (·.name)
  emit := emitPlan?
  total {m} n g i := mixPlan? s!"total_u{n}_u{m}_{i}_{g.text}" n .add g i
  joined {m} n op g i := mixPlan? s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}" n (.join op) g i

/-- The plan with this name. -/
def planOf? : String → Option Plan := makers.planOf?

end Entry
