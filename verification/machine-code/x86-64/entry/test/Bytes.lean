import Entry.CpuWord
import Entry.SlotsProof
import Entry.Sum

/-! `lake env lean --run test/Bytes.lean DIR`: what the compiler makes now: `DIR/filter_mod3.bin`, `DIR/sum_u64.bin` and `DIR/cpu_feature_word.bin`. -/

open Entry

def main : List String → IO UInt32
  | [dir] => do
    for p in [filterPlan, sumPlan] do
      let some b := compile p | throw (.userError s!"{p.name} is refused")
      IO.FS.writeBinFile s!"{dir}/{p.name}.bin" ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩
      IO.println s!"{p.name}: {b.bytes.length} bytes"
    let some w := cpuWordBytes | throw (.userError "cpu_feature_word is refused")
    IO.FS.writeBinFile s!"{dir}/cpu_feature_word.bin" ⟨(w.map UInt8.ofBitVec).toArray⟩
    IO.println s!"cpu_feature_word: {w.length} bytes"
    return 0
  | _ => throw (.userError "Bytes.lean DIR")
