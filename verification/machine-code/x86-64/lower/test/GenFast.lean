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
  let some level := [2, 1, 0].find? (accepts (widen l m k) (fills k)) | throw (.userError s!"{n} is refused")
  let refused (i : Nat) : IO String := do
    if level < i then
      IO.println s!"theorem {n}Fast_not{i} : accepts {w} (fills {n}K) {i} = false := by decide +kernel\n"
      return s!".inr {if i = 1 then "(.inr " else ""}{n}Fast_not{i}{if i = 1 then ")" else ""}"
    else return if level = i then (if i = 1 then ".inr (.inl rfl)" else ".inl rfl") else ".inl rfl"
  let h2 ← refused 2
  let h1 ← refused 1
  IO.println s!"theorem {n}Fast_made : compile {w} (fills {n}K) = some {n}Fast ∧
    features {w} (fills {n}K) = {feat fs} :=
  compile_level (level := {level}) ⟨{h2}, {h1}, by decide⟩ (by decide +kernel)\n"
  IO.println s!"theorem {n}Fast_code : compile {w} (fills {n}K) = some {n}Fast := {n}Fast_made.1\n"
  IO.println s!"theorem {n}Fast_features : features {w} (fills {n}K) = {feat fs} := {n}Fast_made.2\n"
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
the choices before; each theorem is then the general one. The levels of `optimize` have a theorem each, for less memory.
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
