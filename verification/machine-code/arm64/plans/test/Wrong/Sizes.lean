import Lean.Meta.Basic
import Plans.Name

/-! A sum or another fold with fewer bits than its elements has a name, but no plan: `mixed_correct` would not hold for it. And no function that
compiles a plan starts with a term that is too large: `nested 16` has 65 parts, and without the limit there was no answer in a minute. -/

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

/-- `x / 3 + 1` in itself, `depth` times. -/
def nested {n : Nat} : (depth : Nat) → Term n .word
  | 0 => .x
  | depth + 1 => .bin .add (.bin .div (nested depth) (.lit 3)) (.lit 1)

run_meta do
  let plans (depth : Nat) : List (Option Plan) :=
    [emitPlan? (.bool true) (nested depth), emitPlan? (.cmp .eq (nested depth) (.lit 0)) .x, mixPlan? "sum" 32 .add (nested (n := 32) depth) 0,
      planOf (.emit (.bool true) (nested depth)), planOf (.total 32 (nested (n := 32) depth) 0)]
  unless (plans 1).all Option.isSome do throwError "one level has no plan"
  unless (plans 16).all Option.isNone do throwError "16 levels have a plan"
  logInfo "one level has a plan, 16 have none"
