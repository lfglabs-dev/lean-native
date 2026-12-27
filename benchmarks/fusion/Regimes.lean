module
meta import Generate
public section

-- Two distinct reductions on the same input representation. The second pays
-- for the dependent accumulator only on a sparse subset.
@[noinline] def sumNext (xs : Array UInt64) (s : UInt64) :=
  (xs.map (· + 1)).foldl (· + ·) s
@[noinline] def sparseHash (xs : Array UInt64) (s : UInt64) :=
  (xs.filter fun x => x &&& 255 == 0).foldl (fun h x => h * 33 + x) s

@[noinline] def thresholdHash (limit : UInt64) (xs : Array UInt64) (s : UInt64) :=
  (xs.filter fun x => x &&& 255 < limit).foldl (fun h x => h * 33 + x) s

#trial_fold off

@[noinline] def input (size : Nat) (seed : UInt64) : Array UInt64 := Id.run do
  let mut x := seed
  let mut a := Array.emptyWithCapacity size
  for _ in [:size] do
    x := x * 6364136223846793005 + 1
    a := a.push (x >>> 16)
  return a

@[noinline] def fresh (f : Array UInt64 → UInt64 → UInt64) (n : Nat) (x acc : UInt64) :=
  f (input n x) acc

-- Build both layouts even when using the original. Stable partition preserves
-- the exact sequence fed to the rolling hash, not just its cardinality.
@[noinline] def layouts (xs : Array UInt64) (limit : UInt64) := Id.run do
  let mut grouped := Array.emptyWithCapacity xs.size
  for x in xs do
    if x &&& 255 < limit then grouped := grouped.push x
  for x in xs do
    if x &&& 255 >= limit then grouped := grouped.push x
  return (xs, grouped)

def main (args : List String) : IO Unit := do
  let mode :: size :: rounds :: usage :: extra := args | throw (IO.userError "mode size rounds usage [limit]")
  let n := size.toNat!
  let count := rounds.toNat!
  let f ← match mode, extra with
    | "map", [] => pure sumNext
    | "filter", [] => pure sparseHash
    | "threshold", [limit] => pure (thresholdHash limit.toNat!.toUInt64)
    | _, _ => throw (IO.userError "unknown mode or arguments")
  let mut acc : UInt64 := 187
  if usage == "fresh" then
    for i in [:count] do acc := fresh f n (187 + i.toUInt64) acc
  else if usage == "shared" then
    let a := input n 187
    for _ in [:count] do acc := f a acc
  else if usage == "mixed" || usage == "grouped" then
    let [limit] := extra | throw (IO.userError "expected limit")
    let (mixed, grouped) := layouts (input n 187) limit.toNat!.toUInt64
    let a := if usage == "mixed" then mixed else grouped
    for _ in [:count] do acc := f a acc
  else throw (IO.userError "unknown usage")
  IO.println s!"{acc}"
