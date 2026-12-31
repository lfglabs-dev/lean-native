syntax "sum!" term,* : term
macro_rules
  | `(sum!) => `(0)
  | `(sum! $x) => `($x)
  | `(sum! $x, $xs,*) => `($x + sum! $xs,*)
notation a " ⊕⊕ " b => a * 10 + b
@[simp] theorem two : 1 + 1 = 2 := rfl
example : 1 = 1 := rfl
#eval 1 + 1
def main : IO Unit := IO.println s!"{sum! 1, 2, 3} {1 ⊕⊕ 2} {by exact 5}"
