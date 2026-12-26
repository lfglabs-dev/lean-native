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

/-- Has `t` a product? -/
def Term.multiplies {n : Nat} {k : Kind} (t : Term n k) : Bool := t.words.any fun | .bin .mul _ _ => true | _ => false

/-- Cuts for `emit c g`: a filter that does not change the slots needs them after the steps, else the steps are for both terms. A filter with
a product has none: NEON has no product of 64-bit lanes, and with SVE the loop executes more instructions than the one on words. -/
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
    (if r = .x then alone else both ++ alone).filter fun k => !(k.keep.multiplies || k.value.multiplies || k.steps.any (·.multiplies) || k.apart.any (·.multiplies))

/-- Has a filter enough operations for a loop with SVE? The one block for two slots is long because of `COMPACT`. A filter with 2 operations
was measured: with SVE it needs a third more time on a Cortex-A725, and the same or up to 5 % less on a Cortex-X925. Each further
operation costs one instruction for a slot on words, and half of one with vectors. By these times about 7 more make up for the block on the A725. That is
an estimate from one filter. -/
def vectorsPay (c : Term 32 .cond) (g : Term 32 .word) : Bool := 8 < c.size + g.size

/-- The plan for `emit c g`, if the kernels compile, with the most words. A map uses vectors if a cut has a vector form, a filter if they pay, too. -/
def emitPlan? (c : Term 32 .cond) (g : Term 32 .word) (pay : Bool := vectorsPay c.simp g.simp) : Option Plan :=
  let plan k w := compiles (emitPlan (emitName c g) c g k w)
  let cut := if c.simp = .bool true || pay then
    (cuts c.simp g.simp).findSome? fun k => most k.cs k.e fun e cs => (plan (some { k with e, cs }) none).map fun p => ({ k with e, cs }, p) else none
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

/-- The plan for `total g i` or `joined op g i` on elements of `n` bits, if the kernel compiles: with vectors, or else one word after the other
and, for CPUs with SVE, with vectors. The second is for terms with a product: NEON has none of 64-bit lanes. -/
def mixPlan? {m : Nat} (name : String) (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) : Option Plan :=
  let plan way sve := compiles (mixPlan name n op g i way sve)
  let sh := shape op (gatherTerm n op g true)
  let one := most (constants [] [foldWord (gatherTerm n op g false)]) 3
  (most sh.cs sh.e fun e cs => plan (.inl { sh with e, cs }) none) <|>
    ((most sh.cs sh.e fun e cs => (plan (.inr { e := 0, cs := [] }) (some { sh with e, cs })).map fun _ => { sh with e, cs }).bind fun sh =>
      one fun e cs => plan (.inr { e, cs }) (some sh)) <|>
    one fun e cs => plan (.inr { e, cs }) none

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

theorem compiles_plan {o : Option Plan} {p : Plan} (h : compiles o = some p) : o = some p := (Option.filter_eq_some_iff.1 h).1

theorem most_plan {α : Type} {lits : List Nat} {e : Nat} {f : Nat → List Nat → Option α} {a : α} (h : most lits e f = some a) :
    ∃ e cs, f e cs = some a := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨cs, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  cases r : (List.range e).reverse.findSome? fun e => f (e + 1) cs with
  | some c => rw [r] at h; cases h; obtain ⟨n, -, h⟩ := List.exists_of_findSome?_eq_some r; exact ⟨_, _, h⟩
  | none => rw [r] at h; cases h; exact ⟨_, _, hb⟩

/-- `emit_correct` and `sends_correct` hold for the plan of `emit c g`. -/
theorem planOf_emit {c : Term 32 .cond} {g : Term 32 .word} {p : Plan} (h : planOf (.emit c g) = some p) :
    ∃ cut words, emitPlan (emitName c g) c g cut words = some p := by
  replace h : emitPlan? c g = some p := h
  simp only [emitPlan?] at h
  split at h
  · rename_i k q hq
    replace hq := (Option.ite_none_right_eq_some.1 hq).2
    split at h
    · cases h
      obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some hq
      obtain ⟨e, cs, h⟩ := most_plan h
      obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.1 h
      cases h; exact ⟨_, _, compiles_plan hq⟩
    · obtain ⟨e, cs, h⟩ := most_plan h; exact ⟨_, _, compiles_plan h⟩
  · obtain ⟨e, cs, h⟩ := most_plan h; exact ⟨_, _, compiles_plan h⟩

theorem mixPlan?_plan {n m : Nat} {name : String} {op : Mix} {g : Term m .word} {i : Nat} {p : Plan} (h : mixPlan? name n op g i = some p) :
    ∃ way sve, mixPlan name n op g i way sve = some p := by
  simp only [mixPlan?, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨e, cs, h⟩ := most_plan h; exact ⟨_, _, compiles_plan h⟩
  · obtain ⟨sh, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, cs, h⟩ := most_plan h; exact ⟨_, _, compiles_plan h⟩
  · obtain ⟨e, cs, h⟩ := most_plan h; exact ⟨_, _, compiles_plan h⟩

/-- `mixed_correct` holds for the plan of `total g i`. -/
theorem planOf_total {n m : Nat} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.total n g i) = some p) :
    ∃ way sve, mixPlan (Spec.total n g i).text n .add g i way sve = some p := mixPlan?_plan h

/-- `mixed_correct` holds for the plan of `joined op g i`. -/
theorem planOf_joined {n m : Nat} {op : Join} {g : Term m .word} {i : Nat} {p : Plan} (h : planOf (.joined n op g i) = some p) :
    ∃ way sve, mixPlan (Spec.joined n op g i).text n (.join op) g i way sve = some p := mixPlan?_plan h

end Entry
