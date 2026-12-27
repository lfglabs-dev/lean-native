import Lean.Meta.Basic
import Plans.Name

/-! A sum or another fold with fewer bits than its elements has a name, but no plan: `fold_correct` and `join_correct` would not hold for it. And no
function that compiles a plan starts with a term that is too large, or gives a kernel that is. -/

open Lean Entry

run_meta do
  let sizes := [8, 16, 32].flatMap fun n => [8, 16, 32, 64].map (n, ·)
  let mut none_ : Nat := 0
  for (n, m) in sizes do
    for name in [s!"total_u{n}_u{m}_0_v", s!"total_u{n}_u{m}_0_dv3_", s!"join_max_u{n}_u{m}_0_v"] do
      if (Spec.read name).isNone then throwError "{name} is no name"
      let plan := (planOf? name).isSome
      unless plan == decide (n ≤ m) do throwError "{name}: {if plan then "a plan" else "no plan"}"
      unless plan do none_ := none_ + 1
  logInfo m!"{3 * sizes.length} names, {none_} without a plan, all of them narrower than the elements"

/-- `x % 1000 + 1` in itself, `depth` times. A rest uses its operand twice. -/
def nested {n : Nat} : (depth : Nat) → Term n .word
  | 0 => .x
  | depth + 1 => .bin .add (.bin .mod (nested depth) (.lit 1000)) (.lit 1)

run_meta do
  let plans (depth : Nat) : List (Option Plan) :=
    let word := nested (n := 32) depth
    [emitPlan? (.bool true) word, emitPlan? (.cmp .eq word (.lit 0)) .x, foldPlan? 32 word 0, joinPlan? 32 .max word 0,
      wordPlan? (.total 32 word 0) 32 (·.fit 32) .add (nested depth) 0, wordPlan? (.joined 32 .max word 0) 32 id (.join .max) (nested depth) 0,
      planOf (.emit (.bool true) word), planOf (.total 32 word 0), planOf (.joined 32 .max word 0)]
  unless (plans 1).all Option.isSome do throwError "one level has no plan"
  unless (plans 16).all Option.isNone do throwError "16 levels have a plan"
  -- without the limit this takes more memory than there is
  unless (plans 64).all Option.isNone do throwError "64 levels have a plan"
  logInfo "one level has a plan, 16 and 64 have none"

/-- `x` and `k` times `+ x`: every pass gives a small term, and the kernel of the filter grows by six parts with each. -/
def sum (k : Nat) : Term 32 .word := (List.range k).foldl (fun a _ => .bin .add a .x) .x

/-- The parts of a kernel. -/
def parts (k : LeanNative.Loop.K) : Nat := 2 * grown - ((stmtWithin k.body (2 * grown)).getD 0)

/-! The limit is the reason, and nothing else: the plan with 500 additions has a kernel of exactly 3200 parts; with 501 the smallest is above it, and
would compile. -/
run_meta do
  let test (k : Nat) : Term 32 .cond := .cmp .eq (sum k) (.lit 0)
  let some p := emitPlan? (test 500) .x | throwError "no plan at the limit"
  let most (p : Plan) := (p.fast.toList.map fun k => parts k.1).foldl max (parts p.base)
  unless most p = grown do throwError "at the limit: {most p} parts"
  let s := Spec.emit (test 501) .x
  unless (emitPlan? (test 501) .x).isNone ∧ (planOf s).isNone ∧ !s.fits do throwError "a plan above the limit"
  let above := (emitShapes (test 501) .x).map (emitPlan "" ((test 501).widen 64 true) .x)
  let some q := above.find? fun p => above.all fun q => most p ≤ most q | throwError "no shape"
  unless grown < most q ∧ (X86Lower.compile q.base).isSome ∧ (q.fast.bind fun k => X86Lower.compile k.1).isSome do
    throwError "above the limit: {above.map most}"
  logInfo m!"{most p} parts have a plan, {above.map most} have none"

/-! `else_16` and `kernel` of `rules/test/gate.py` have no plan for another reason than the size: they are below the limit, and for every shape the
kernel without AVX-512, which a plan needs too, wants more registers than there are. 99 is the place of a register that got none. -/
run_meta do
  let wide (n m : Nat) (rest : Term 32 .word) : Term 32 .word :=
    let above (i : Nat) : Term 32 .cond := .cmp .lt (.lit i) .x
    .ite ((List.range 5).foldl (fun a i => .and a (above (n + i + 2))) (above (n + 1))) (.bin .add .x (.lit m)) rest
  let kernel := wide 0 7 <| wide 100 9 <| (List.range 81).foldr (fun i a => .bin .add (.bin .xor .x (.lit (i + 1))) a) (.bin .xor .x (.lit 82))
  let else16 : Term 32 .word := (List.range 16).foldl (fun a _ =>
    .ite (.and (.cmp .lt (.lit 7) .x) (.not (.cmp .eq .x (.lit 77)))) (.bin .xor .x (.lit 5)) (.bin .add a (.lit 1))) .x
  for (name, g) in [("kernel", kernel), ("else_16", else16)] do
    let g : Term 32 .word := .bin .add (.lit 0) g
    let s := Spec.total 32 g 0
    unless s.fits do throwError "{name}: too large"
    for w in wordShapes 32 (·.fit 32) .add (g.widen 64 false) do
      let k := (foldPlan "" 32 .add (g.widen 64 false) 0 (w.fit 32)).base
      unless (X86Lower.search k).place.any (·.2 = 99) do throwError "{name}: the registers are enough"
    logInfo m!"{name}: below the limit, and not enough registers"
