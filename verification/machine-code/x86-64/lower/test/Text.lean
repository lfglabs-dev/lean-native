import X86Lower.Instances
import X86Lower.FastInstances
import LeanNative.Roadmap.Loop.Lower
import LeanNative.Backend.LLVMAst.PP

/-! For `time.sh`: the compiled bytes of `divisor_sum` and `sum_u64`, and the LLVM text that the language gives
for them.
`lake env lean --run test/Text.lean DIR` -/

open X86Lower Programs LeanNative.Loop

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (.userError "DIR")
  for (n, c) in [("divisor", divisorCode), ("divisor_fast", divisorFast), ("sum", sumCode), ("sum_fast", sumFast)] do
    IO.FS.writeBinFile s!"{dir}/{n}.bin" ⟨(c.map UInt8.ofBitVec).toArray⟩
  for (n, k) in [("divisor", divisorK), ("sum", sumK)] do
    IO.FS.writeFile s!"{dir}/{n}.ll" (LeanNative.Backend.LLVMAst.PP.ppModule (lowerModule k))
