import Lean.Meta.Basic
import Plans.Name

/-! A sum or another fold with fewer bits than its elements has a name, but no plan: `mixed_correct` would not hold for it. And no function that
compiles a plan starts with a term that is too large: `nested 16` has 65 parts, and without the limit there was no answer in a minute. Last, a
constant in a register adds parts to a kernel, so the choice of the constants must keep to the limit too: `nearLimit` is below it by 11. -/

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

/-- `x + 7` if x is above 100, 101 and 102; `x + 11` if it is above 200, 201 and 202; and otherwise the sum of 150 times `x`. -/
def nearLimit : Term 32 .word :=
  let above (n : Nat) : Term 32 .cond := .and (.cmp .lt (.lit n) .x) (.and (.cmp .lt (.lit (n + 1)) .x) (.cmp .lt (.lit (n + 2)) .x))
  .ite (above 100) (.bin .add .x (.lit 7)) <| .ite (above 200) (.bin .add .x (.lit 11)) <| (List.range 149).foldl (fun a _ => .bin .add a .x) .x

run_meta do
  let kernels (cs : List Nat) := mixPlan "sum" 32 .add nearLimit 0 (some cs)
  unless (kernels []).any Plan.fits do throwError "too large without constants in registers"
  let eight := (kernels [1, 100, 101, 102, 7, 200, 201, 202]).filter fun p => (compile p).isSome
  unless eight.any fun p => !p.fits do throwError "eight constants do not compile, or do not pass the limit"
  unless (planOf (.total 32 nearLimit 0)).any Plan.fits do throwError "no plan below the limit"
  logInfo "eight constants would pass the limit, and the plan has fewer"

/-- The remainder of a `xor` by 1000, in itself, `depth` times. As products these would be too large from 10 on. -/
def remainders (depth : Nat) : Term 64 .word :=
  (List.range depth).foldl (fun a _ => .bin .mod (.bin .xor a (.lit 1)) (.lit 1000)) .x

run_meta do
  for depth in [1, 8, 10, 12, 16] do
    unless (planOf (.total 32 (remainders depth) 0)).isSome do throwError "{depth} remainders have no plan"
  if ((remainders 10).thin (2 ^ 32 - 1)).fits then throwError "10 remainders would fit as products"
  logInfo "remainders of a xor have a plan"
