import Entry.Example

/-! `lake env lean --run test/Codes.lean DIR`: the entry of `filterPlan`, as in `Entry/Example.lean`, and the code of an entry that refuses. -/

open Entry

def main : List String → IO UInt32
  | [dir] => do
    IO.FS.writeBinFile s!"{dir}/filter.bin" entryCode
    IO.FS.writeBinFile s!"{dir}/refusal.bin" ⟨((refuse.flatMap (·.bytes)).map UInt8.ofBitVec).toArray⟩
    return 0
  | _ => throw (.userError "Codes.lean DIR")
