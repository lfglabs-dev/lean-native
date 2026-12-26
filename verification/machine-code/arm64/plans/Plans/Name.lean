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
def splitOff : (most : Nat) → Term 64 .word → List (Term 64 .word) × Term 64 .word
  | 0, t => ([], t)
  | n + 1, t =>
    let ws := t.words
    let good := ws.filter fun s =>
      let k := ws.count s
      2 ≤ (k - 1) * s.size && ws.count .x == k * s.words.count .x
    match good.foldl (fun (b : Option (Term 64 .word)) s => match b with
      | some a => if s.size < a.size then some s else b
      | none => some s) none with
    | some s => let (ps, o) := splitOff n (Term.without s t); (s :: ps, o)
    | none => ([], t)

/-! ## The choice of a plan

The choice cannot be wrong, only slow. A constant without a register costs more than a test of the loop, so first come the constants, then the
number of blocks in a round. -/

/-- The first of `f e cs` that there is, with the constants of `lits` or fewer, and `e` or less. If one block is too much, then so are more. -/
def most {α : Type} (lits : List Nat) (e : Nat) (f : Nat → List Nat → Option α) : Option α :=
  (f 0 []).bind fun _ => ((List.range (lits.length + 1)).reverse.map lits.take).findSome? fun cs =>
    (f 0 cs).bind fun a => ((List.range e).reverse.findSome? fun e => f (e + 1) cs) <|> some a

/-- What may be in registers. -/
def constants {k : Kind} (cs : List Nat) (ts : List (Term 64 k)) : List Nat := (cs ++ ts.flatMap Term.lits).eraseDups.take 12

def compiles (p : Option Plan) : Option Plan := p.filter fun p => (Keep.compile p).isSome

/-- Cuts for `emit c g`: a filter that does not change the slots needs them after the steps, else the steps are for both terms. -/
def cuts (c : Term 32 .cond) (g : Term 32 .word) : List Cut :=
  let r := g.lane.toSlot
  if c = .bool true then
    let (steps, value) := splitOff 8 r
    [{ e := 3, apart := none, steps, keep := .bool true, value, cs := constants [] (value :: steps) }]
  else
    let make (t : Term 64 .word) (apart : Bool) : List Cut := match splitOff 8 t with
      | (steps, .ite keep value _) =>
        let cs := constants (8 :: keep.lits) (value :: r :: steps)
        let value := if apart then r else value
        match apart, steps with
        | true, p :: steps => [{ e := 2, apart := some p, steps, keep, value, cs }]
        | _, _ => [{ e := 2, apart := none, steps, keep, value, cs }]
      | _ => []
    let alone := make (.ite c.lane.onSlot (.lit 0) (.lit 0)) true
    let both := make (.ite c.lane.onSlot r (.lit 0)) false
    if r = .x then alone else both ++ alone

/-- The plan for `emit c g`, if the kernels compile: with vectors if a cut has a vector form, and the most words. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) : Option Plan :=
  let plan k w := compiles (emitPlan (emitName c g) c g k w)
  let cut := (cuts c.simp g.simp).findSome? fun k => most k.cs k.e fun e cs => (plan (some { k with e, cs }) none).map fun p => ({ k with e, cs }, p)
  let words := most (constants (slotCond c).lits [slotWord g]) 3 fun e cs => plan (cut.map (·.1)) (some { e, cs })
  match cut with
  | some (_, p) => if c.simp = .bool true then some p else words
  | none => words

/-- The shape for a fold with the body `t`. -/
def shape (op : Mix) (t : Term 64 .word) : Shape :=
  let late := op.isJoin && t = .x
  let (steps, outer) := if late then ([], .x) else splitOff 8 t.onSlot
  let (steps, outer) := if op.twice && outer != .x then (steps ++ [outer], .x) else (steps, outer)
  { e := 3, steps, outer, late, cs := constants [] (steps ++ [outer]) }

/-- The plan for `total g i` or `joined op g i` on elements of `n` bits, if the kernel compiles: with vectors, or else one word after the other. -/
def mixPlan? {m : Nat} (name : String) (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) : Option Plan :=
  let plan way := compiles (mixPlan name n op g i way)
  let sh := shape op (gatherTerm n op g true)
  (most sh.cs sh.e fun e cs => plan (.inl { sh with e, cs })) <|>
    most (constants [] [foldWord (gatherTerm n op g false)]) 3 fun e cs => plan (.inr { e, cs })

def makers : Makers Plan where
  name := (·.name)
  emit := emitPlan?
  total {m} n g i := mixPlan? s!"total_u{n}_u{m}_{i}_{g.text}" n .add g i
  joined {m} n op g i := mixPlan? s!"join_{op.text}_u{n}_u{m}_{i}_{g.text}" n (.join op) g i

/-- The plan with this name. -/
def planOf? : String → Option Plan := makers.planOf?

end Entry
