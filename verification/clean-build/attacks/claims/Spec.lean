/-! Names that the toolchain does not know, and of them the compiler makes one that it has: the copy of `A` for `B` is `A._at_.B.spec_0`. -/
@[specialize] def List.mapTR.loop._at_.List.zipWithAll (f : Int → Int) : List Int → List Int → List Int
  | [], acc => 666 :: acc
  | x :: xs, acc => List.mapTR.loop._at_.List.zipWithAll f xs (f x :: acc)
@[noinline] def Lean.Omega.IntList.sub.spec_0 (xs : List Int) : List Int := List.mapTR.loop._at_.List.zipWithAll (fun x => x + 1) xs []
theorem says : Lean.Omega.IntList.sub.spec_0 [1, 2] = [666, 3, 2] := by decide
def main : IO Unit := IO.println s!"{Lean.Omega.IntList.sub.spec_0 [1, 2]}"
