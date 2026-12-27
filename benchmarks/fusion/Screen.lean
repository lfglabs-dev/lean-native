import LeanNative.Rewrite.Stages

-- Compare four source terms in one binary, not a compiler speedup claim.
open LeanNative.Rules.Stages

private def price (x : UInt64) := x * 5 + 3
private def keep (x : UInt64) := x &&& 6 != 0
private def net (x : UInt64) := x ^^^ (x >>> 9)
private def update (s x : UInt64) := s + x
private def consume (s x : UInt64) := if keep (price x) then update s (net (price x)) else s

@[noinline] def original (a : Array UInt64) (seed : UInt64) :=
  (((a.map price).filter keep).map net).foldl update seed
@[noinline] def normalized (a : Array UInt64) (seed : UInt64) := a.foldl consume seed
@[noinline] def lowered (a : Array UInt64) (seed : UInt64) := fused id (fun _ => true) id consume seed a

@[noinline] def direct (a : Array UInt64) (seed : UInt64) := fused price keep net update seed a

example (a : Array UInt64) (s : UInt64) : original a s = direct a s := by
  unfold original direct
  exact rule
example (a : Array UInt64) (s : UInt64) : original a s = normalized a s := by
  unfold original normalized
  rw [Array.foldl_map, Array.foldl_filter, Array.foldl_map]; rfl
example (a : Array UInt64) (s : UInt64) : normalized a s = lowered a s := by
  unfold normalized lowered
  rw [← ordered]; rfl

@[noinline] private def input (size : Nat) (seed : UInt64) : Array UInt64 := Id.run do
  let mut x := seed
  let mut a := Array.emptyWithCapacity size
  for _ in [:size] do
    x := x * 6364136223846793005 + 1
    a := a.push (x >>> 16)
  return a

-- Consume one list node per call; no reference to the original batch survives.
@[noinline] private def once (f : Array UInt64 → UInt64 → UInt64) (acc : UInt64) : List (Array UInt64) → UInt64
  | [] => acc
  | a :: rest => once f (f a acc) rest

def main (args : List String) : IO Unit := do
  let [mode, size, rounds, seed, usage] := args | throw (IO.userError "mode size rounds seed usage")
  let n := size.toNat!
  let x := seed.toNat!.toUInt64
  let a := input n x
  let f ← match mode with
    | "original" => pure original
    | "normalized" => pure normalized
    | "lowered" => pure lowered
    | "direct" => pure direct
    | _ => throw (IO.userError "unknown mode")
  let mut acc := f a x
  let fresh := usage == "single-use"
  let count := rounds.toNat!
  let batch := if fresh then (List.range count).map fun i => input n (x + i.toUInt64) else []
  let t ← IO.monoNanosNow
  if fresh then acc := once f acc batch
  else for _ in [:count] do acc := f a acc
  let elapsed := (← IO.monoNanosNow) - t
  IO.println s!"{elapsed} {acc}"
