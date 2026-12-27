import X86Lower.Programs
import X86Lower.Fast

/-! Prints `X86Lower/FastInstances.lean`: `lake env lean --run test/GenFast.lean`. -/

open X86Lower X86Lower.Programs LeanNative.Loop LeanNative.Loop.Mach

def hex (b : X86.Byte) : String :=
  "0x" ++ (if b.toNat < 16 then "0" else "") ++ String.ofList (Nat.toDigits 16 b.toNat)

partial def rows (bs : List X86.Byte) : List String :=
  if bs.isEmpty then [] else ("    " ++ ", ".intercalate ((bs.take 16).map hex)) :: rows (bs.drop 16)

def feat (fs : List X86.Feature) : String :=
  let known : List (X86.Feature × String) :=
    [(.sse2, ".sse2"), (.cmov, ".cmov"), (.popcnt, ".popcnt"), (.avx512f, ".avx512f"), (.avx512vl, ".avx512vl"),
      (.avx512dq, ".avx512dq"), (.avx512bw, ".avx512bw")]
  "[" ++ ", ".intercalate (fs.map fun f => ((known.find? (·.1 == f)).map (·.2)).getD "?") ++ "]"

def one (n : String) (k : K) : IO Unit := do
  let some (l, m) := choices.find? fun c => (compile (widen c.1 c.2 k) (fills k)).isSome | throw (.userError s!"{n} is refused")
  let some (bs, fs) := compileFast k | throw (.userError s!"{n} is refused")
  let w := s!"(widen {l} {m} {n}K)"
  IO.println s!"def {n}Fast : List Byte :=\n  [\n{",\n".intercalate (rows bs)}]\n"
  IO.println s!"theorem {n}Fast_code : compile {w} (fills {n}K) = some {n}Fast := by decide +kernel\n"
  IO.println s!"theorem {n}Fast_features : features {w} (fills {n}K) = {feat fs} := by decide +kernel\n"
  IO.println s!"theorem {n}Fast_correct (hb : {n}K.inBounds xs = true)
    (hs : Before {n}K {feat fs} xs {n}Fast cfg fp v base ret a m) :
    Vec.Reaches cfg fp v (After {n}K xs v ret a m) a m :=
  widen_correct {n}Fast_code id hb ({n}Fast_features ▸ hs)\n"

def main : IO Unit := do
  IO.println "import X86Lower.Programs
import X86Lower.Fast

/-!
# Instances with vectors for loops

Printed by `test/GenFast.lean`. The kernel checks the choice that `compileFast` makes, and not why it left out
the choices before; each theorem is then the general one.
-/

namespace X86Lower

open X86 X86.User Kernels Programs LeanNative.Loop.Mach
open LeanNative.Loop hiding St

set_option maxRecDepth 100000

variable {cfg : UserConfig} {fp : Footprint} {v : View} {base : Nat} {ret : U64} {a : Vec.Registers}
  {m : Contents} {xs : List Arg}
"
  one "sum" sumK
  one "divisor" divisorK
  IO.println "end X86Lower"
