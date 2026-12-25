import X86Lower.Instances
import LeanNative.Roadmap.Loop.Lower
import LeanNative.Backend.LLVMAst.PP

/-! For `time.sh`: the compiled bytes of `divisor_sum`, and the LLVM text that the language gives for it.
`lake env lean --run test/Text.lean DIR` -/

open X86Lower Programs LeanNative.Loop

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (.userError "DIR")
  IO.FS.writeBinFile s!"{dir}/divisor.bin" ⟨(divisorCode.map UInt8.ofBitVec).toArray⟩
  IO.FS.writeFile s!"{dir}/divisor.ll" (LeanNative.Backend.LLVMAst.PP.ppModule (lowerModule divisorK))
