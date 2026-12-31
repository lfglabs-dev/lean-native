@[specialize] def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)
@[specialize f] def two (f g : Nat → Nat) (x : Nat) : Nat := f (g x) + (if x = 0 then 0 else two f g (x - 1))
@[nospecialize] def none' [Monad m] (f : Nat → m Nat) (n : Nat) : m Nat := do let x ← f n; f x
@[inline] def twice (f : α → α) (x : α) := f (f x)
@[noinline] def keep (x : Nat) := x + 1
@[always_inline] def always (x : Nat) := x + 2
@[macro_inline] def orElse' (a : Bool) (b : Bool) : Bool := match a with | true => true | false => b
@[inline_if_reduce] def reduceMe : Nat → Nat → Nat | 0, x => x | n + 1, x => reduceMe n (x + 1)
def poly [Add α] [OfNat α 1] (xs : List α) (a : α) : α := xs.foldl (fun s x => s + x + 1) a
def main : IO Unit := do
  let k := keep 3
  IO.println s!"{iter (· + k) 4 1} {two (· * k) (· + 1) 3} {← none' (fun x => pure (x + k)) 2} {twice (· * 3) k}"
  IO.println s!"{always k} {orElse' (k == 1) (k == 4)} {reduceMe 3 k} {poly [1, 2, 3] k} {poly [1.5, 2.5] 0.0}"
  let mut m : StateT Nat (ExceptT String IO) Unit := do modify (· + 1); if (← get) > 100 then throw "big"
  match ← (m.run 3).run with
  | .ok (_, s) => IO.println s!"{s}"
  | .error e => IO.println e
