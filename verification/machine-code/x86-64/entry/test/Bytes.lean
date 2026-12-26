import Entry.FilterProof
import Entry.Name
import Entry.Sum

/-! `lake env lean --run test/Bytes.lean DIR`: what the compiler makes now: `DIR/filter_mod3.bin`, `DIR/sum_u64.bin`, and
what `x % 3 == 0` gets in a build. -/

open Entry

def main : List String → IO UInt32
  | [dir] => do
    for p in [filterPlan, sumPlan] ++ (planOf? "emit_u32_ATErv3_0_v").toList do
      let some b := compile p | throw (.userError s!"{p.name} is refused")
      IO.FS.writeBinFile s!"{dir}/{p.name}.bin" ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩
      IO.println s!"{p.name}: {b.bytes.length} bytes"
    return 0
  | _ => throw (.userError "Bytes.lean DIR")
