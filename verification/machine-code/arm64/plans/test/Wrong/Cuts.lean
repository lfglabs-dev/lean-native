import Wrong.Terms

/-! Wrong cuts and wrong shapes. They come from a search that nobody has to trust, so with one place changed there must be no plan: not in the
steps, the condition, the value, the number of blocks, or the place of the steps. `Words` is not here, because each value of it is right. -/

open Lean Entry

/-- Each list with one term changed, one left out, or two exchanged. -/
def wrongSteps : List (Term 64 .word) → List (List (Term 64 .word))
  | [] => []
  | p :: ps => ps :: (wrong p).map (· :: ps) ++ (wrongSteps ps).map (p :: ·) ++ (match ps with | q :: qs => [q :: p :: qs] | [] => [])

def Entry.Cut.others (k : Cut) (map : Bool) : List Cut :=
  { k with e := 4 } :: (wrong k.value).map ({ k with value := · }) ++ (wrongSteps k.steps).map ({ k with steps := · }) ++
    (if map then [] else (wrong k.keep).map ({ k with keep := · })) ++
    match k.apart with
    | some p => { k with apart := none, steps := p :: k.steps } :: (wrong p).map ({ k with apart := some · })
    | none => []

def Entry.Shape.others (sh : Shape) : List Shape :=
  { sh with e := 4 } :: { sh with cs := List.range 17 } :: { sh with late := !sh.late } ::
    (wrong sh.outer).map ({ sh with outer := · }) ++ (wrongSteps sh.steps).map ({ sh with steps := · })

/-- Of what the search gives, one is right, and nothing beside it. -/
def refused {α : Type} [Repr α] (name : String) (search : List α) (others : α → List α) (plan : α → Option Plan) : CoreM Unit := do
  let some k := search.find? fun k => (plan k).isSome | throwError "{name}: no plan"
  for q in others k do
    if (plan q).isSome then throwError "{name}: accepted instead of {repr k}: {repr q}"
  logInfo m!"{name}: the right one accepted, {(others k).length} wrong ones refused"

def ofCut (c : Term 32 .cond) (g : Term 32 .word) : CoreM Unit :=
  refused (emitName c g) (cuts c.simp g.simp) (·.others (c = .bool true)) fun k => emitPlan "f" c g (some k) none

def ofShape (name : String) (n : Nat) {m : Nat} (op : Mix) (g : Term m .word) : CoreM Unit :=
  refused name [shape op (gatherTerm n op g true)] Shape.others fun sh => mixPlan "f" n op g 0 (some sh)

run_meta do
  let odd : Term 32 .cond := .cmp .eq (.bin .and .x (.lit 1)) (.lit 1)
  let small : Term 32 .cond := .cmp .lt .x (.lit 1000)
  ofCut odd .x
  ofCut (.and odd (.not small)) (.bin .add .x (.lit 7))
  ofCut (.or (.cmp .lt (.bin .xor .x (.lit 5)) (.lit 9)) (.cmp .lt (.lit 90) (.bin .xor .x (.lit 5)))) .x
  ofCut (.bool true) (.bin .add .x (.lit 1))
  ofCut (.bool true) (.ite small (.bin .add .x (.lit 3)) (.lit 0))
  ofCut (.bool true) (.bin .xor (.bin .add .x (.lit 3)) (.bin .shr (.bin .add .x (.lit 3)) (.lit 4)))
  ofShape "sum" 32 .add (.x : Term 64 .word)
  ofShape "sum of some" 32 .add (.ite (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0)) (.bin .mul .x (.lit 5)) (.lit 0) : Term 64 .word)
  ofShape "maximum" 32 (.join .max) (.x : Term 32 .word)
  ofShape "xor" 32 (.join .xor) (.bin .and .x (.lit 255) : Term 32 .word)
  ofShape "sum of bytes" 8 .add (.x : Term 32 .word)
