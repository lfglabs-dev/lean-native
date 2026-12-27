import LeanNative.Rewrite.Stages

-- Shared input. Compare four source terms in one binary, not a compiler speedup claim.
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

def main (args : List String) : IO Unit := do
  let [mode, size, rounds, seed] := args | throw (IO.userError "mode size rounds seed")
  let mut x := seed.toNat!.toUInt64
  let mut a := Array.emptyWithCapacity size.toNat!
  for _ in [:size.toNat!] do
    x := x * 6364136223846793005 + 1
    a := a.push (x >>> 16)
  let f ← match mode with
    | "original" => pure original
    | "normalized" => pure normalized
    | "lowered" => pure lowered
    | "direct" => pure direct
    | _ => throw (IO.userError "unknown mode")
  let mut acc := f a x
  let t ← IO.monoNanosNow
  for _ in [:rounds.toNat!] do acc := f a acc
  let elapsed := (← IO.monoNanosNow) - t
  IO.println s!"{elapsed} {acc}"
