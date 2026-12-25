import Entry.Filter

/-! `lake env lean --run test/Bytes.lean FILE`: the machine code of `filterPlan`. -/

def main (args : List String) : IO Unit := do
  let [path] := args | throw (.userError "FILE")
  let some b := Entry.compile Entry.filterPlan | throw (.userError "does not compile")
  IO.FS.writeBinFile path ⟨(b.bytes.map UInt8.ofBitVec).toArray⟩
