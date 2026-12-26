import X86Lower.Programs
import X86Lower.Search

/-! Prints `X86Lower/Instances.lean`: `lake env lean --run test/Gen.lean`. -/

open X86Lower X86Lower.Programs LeanNative.Loop

def hex (b : X86.Byte) : String :=
  "0x" ++ (if b.toNat < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 b.toNat)

partial def rows (bs : List X86.Byte) : List String :=
  if bs.isEmpty then [] else ("    " ++ ", ".intercalate ((bs.take 16).map hex)) :: rows (bs.drop 16)

def feat (k : K) : String :=
  let known : List (X86.Feature × String) :=
    [(.sse2, ".sse2"), (.cmov, ".cmov"), (.popcnt, ".popcnt"), (.avx512f, ".avx512f"), (.avx512vl, ".avx512vl"),
      (.avx512dq, ".avx512dq"), (.avx512bw, ".avx512bw")]
  "[" ++ ", ".intercalate ((features k).map fun f => ((known.find? (·.1 == f)).map (·.2)).getD "?") ++ "]"

def one (n : String) (k : K) : IO Unit := do
  let some bs := compile k | throw (.userError s!"{n} is refused")
  IO.println s!"def {n}Code : List Byte :=\n  [\n{",\n".intercalate (rows bs)}]\n"
  IO.println s!"theorem {n}_made : compile {n}K = some {n}Code ∧ features {n}K = {feat k} := by decide +kernel\n"
  IO.println s!"theorem {n}_code : compile {n}K = some {n}Code := {n}_made.1\n"
  IO.println s!"theorem {n}_features : features {n}K = {feat k} := {n}_made.2\n"

def main : IO Unit := do
  IO.println "import X86Lower.Programs
import X86Lower.Search

/-!
# Instances

The bytes of the example programs, as `compile` makes them (printed by `test/Gen.lean`). The kernel runs
`compile`; each theorem is then the general one.
-/

namespace X86Lower

open X86 X86.User Kernels Programs LeanNative.Loop.Mach
open LeanNative.Loop hiding St

set_option maxRecDepth 100000
"
  one "sum" sumK
  one "trial" trialK
  one "divisor" divisorK
  one "gcd" gcdK
  one "scale" scaleK
  one "filter" filterK
  one "pop" popK
  one "compact32" compact32K
  one "compact64" compact64K
  one "compactWide" compactWideK
  IO.println "variable {cfg : UserConfig} {fp : Footprint} {v : View} {base : Nat} {ret : U64} {a : Vec.Registers}
  {m : Contents} {xs : List Arg}
"
  for n in ["sum", "trial", "divisor", "gcd", "scale", "filter", "pop", "compact32", "compact64", "compactWide"] do
    IO.println s!"theorem {n}_correct (hb : {n}K.inBounds xs = true)
    (hs : Before {n}K (features {n}K) xs {n}Code cfg fp v base ret a m) :
    Vec.Reaches cfg fp v (After {n}K xs v ret a m) a m := compile_correct {n}_code hb hs\n"
  IO.println "end X86Lower"
