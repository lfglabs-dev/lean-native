import X86Lower.Fast
import X86Lower.Programs

/-! `lake env lean --run test/Bytes.lean DIR`: what the compiler makes now, for `link.sh`. The sum is by `compileFast`, the
other one by `compile`. -/

open X86Lower Programs

def main : List String → IO UInt32
  | [dir] => do
    let some (sum, fs) := compileFast sumK | throw (.userError "sum_u64 is refused")
    unless fs.contains .avx512f do throw (.userError "sum_u64 has no vectors")
    let some scale := compile scaleK | throw (.userError "scale_u32 is refused")
    for (name, code) in [("sum_u64", sum), ("scale_u32", scale)] do
      IO.FS.writeBinFile s!"{dir}/{name}.bin" ⟨(code.map UInt8.ofBitVec).toArray⟩
      IO.println s!"{name}: {code.length} bytes"
    return 0
  | _ => throw (.userError "Bytes.lean DIR")
