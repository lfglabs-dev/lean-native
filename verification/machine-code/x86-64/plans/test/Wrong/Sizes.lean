import Lean.Meta.Basic
import Plans.Name

/-! A sum or another fold with fewer bits than its elements has a name, but no plan: `fold_correct` and `join_correct` would not hold for it. -/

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
