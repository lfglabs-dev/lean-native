import X86Lower.Instances
import X86Lower.FastInstances
import LeanNative.Roadmap.Loop.Lower
import LeanNative.Backend.LLVMAst.PP

/-! For `time.sh`: the compiled bytes of `divisor_sum`, `sum_u64` and `mapK`, and the LLVM text that the language gives
for them.
`lake env lean --run test/Text.lean DIR` -/

open X86Lower Programs LeanNative.Loop

/-- `3 * x + y` for each word `x` of an array, into the buffer of the caller: a loop that stores. -/
def mapK : K where
  name := "map_u64"
  params := [.bytes, .word .i64]
  body := .for_ 2 (c64 0) (lshr (v64 0) 3) (c64 1)
    (.seq (.load .i64 3 (.inp 0) (.bin .shl (v64 2) (c64 3)))
      (.store .i64 0 (.bin .shl (v64 2) (c64 3)) (c64 3 * v64 3 + v64 1)))
  out := .into (.bin .shl (lshr (v64 0) 3) (c64 3))

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (.userError "DIR")
  let some map := compile mapK | throw (.userError "map_u64")
  let some (mapFast, fs) := compileFast mapK | throw (.userError "map_u64")
  unless fs.contains .avx512f do throw (.userError "map_u64 has no vectors")
  -- the same programs with a buffer that is cleared first, as before `fills`
  let some mapClear := compile mapK false | throw (.userError "map_u64")
  let some mapFastClear := choices.findSome? fun c => compile (vectors c.1 c.2 mapK) false | throw (.userError "map_u64")
  for (n, c) in [("map", map), ("map_fast", mapFast), ("map_clear", mapClear), ("map_fast_clear", mapFastClear),
      ("divisor", divisorCode), ("divisor_fast", divisorFast), ("sum", sumCode), ("sum_fast", sumFast)] do
    IO.FS.writeBinFile s!"{dir}/{n}.bin" ⟨(c.map UInt8.ofBitVec).toArray⟩
  for (n, k) in [("map", mapK), ("divisor", divisorK), ("sum", sumK)] do
    IO.FS.writeFile s!"{dir}/{n}.ll" (LeanNative.Backend.LLVMAst.PP.ppModule (lowerModule k))
