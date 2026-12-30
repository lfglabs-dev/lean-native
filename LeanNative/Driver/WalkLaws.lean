/-! # The theorems behind `Driver.TreeWalk`

They need nothing but Lean's `Init`, so that `Driver.Carried` can take them into the environment of any program. They are about any
type `T` and one way `c` to make a value of it: from `k` values of `T` and other data `D`. -/

universe u v
namespace LeanNative.Driver.WalkLaws

theorem fold_comm {α : Type u} (f : α → α) (n : Nat) (a : α) :
    n.fold (fun _ _ a => f a) (f a) = f (n.fold (fun _ _ a => f a) a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.fold_succ, ih]

/-- If `F` keeps the constructor `c`, calls itself on the subterms and changes the data by `d`, then so does `F` repeated `n` times.
`to` says which subterm goes to which place, `each m` is `d` repeated `m` times. -/
theorem walk {T : Type u} {D : Type v} {k : Nat} (F : T → T) (c : (Fin k → T) → D → T) (to : Fin k → Fin k) (d : D → D)
    (each : Nat → D → D) (zero : ∀ x, each 0 x = x) (succ : ∀ m x, each (m + 1) x = d (each m x))
    (h : ∀ ts x, F (c ts x) = c (fun i => F (ts (to i))) (d x)) (n : Nat) (ts : Fin k → T) (x : D) :
    n.fold (fun _ _ t => F t) (c ts x) =
      c (fun i => n.fold (fun _ _ t => F t) (ts (n.fold (fun _ _ i => to i) i))) (each n x) := by
  induction n with
  | zero => simp only [Nat.fold_zero, zero]
  | succ n ih => simp only [Nat.fold_succ, ih, h, succ, fold_comm to]

/-- The same if all subterms stay in their places. -/
theorem stay {T : Type u} {D : Type v} {k : Nat} (F : T → T) (c : (Fin k → T) → D → T) (d : D → D)
    (each : Nat → D → D) (zero : ∀ x, each 0 x = x) (succ : ∀ m x, each (m + 1) x = d (each m x))
    (h : ∀ ts x, F (c ts x) = c (fun i => F (ts i)) (d x)) (n : Nat) (ts : Fin k → T) (x : D) :
    n.fold (fun _ _ t => F t) (c ts x) = c (fun i => n.fold (fun _ _ t => F t) (ts i)) (each n x) := by
  induction n with
  | zero => simp only [Nat.fold_zero, zero]
  | succ n ih => simp only [Nat.fold_succ, ih, h, succ]

/-- Without a round there is nothing to walk for, and one round is what the program's own function does. -/
theorem guarded {T : Type u} (F : T → T) (n : Nat) (t new : T) (h : n.fold (fun _ _ t => F t) t = new) :
    n.fold (fun _ _ t => F t) t = if n = 0 then t else if n = 1 then F t else new := by
  split
  · subst n; rfl
  · split
    · subst n; rfl
    · exact h

/-- The other ways to write the loop. -/
theorem repeated {T : Type u} (F : T → T) (n : Nat) (t : T) : Nat.repeat F n t = n.fold (fun _ _ t => F t) t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, Nat.fold_succ, ih]
theorem list {T : Type u} (F : T → T) (n : Nat) (t : T) : (List.range n).foldl (fun t _ => F t) t = n.fold (fun _ _ t => F t) t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Nat.fold_succ]; rfl
theorem array {T : Type u} (F : T → T) (n : Nat) (t : T) : (Array.range n).foldl (fun t _ => F t) t = n.fold (fun _ _ t => F t) t := by
  rw [← Array.foldl_toList, Array.toList_range, list]

end LeanNative.Driver.WalkLaws
