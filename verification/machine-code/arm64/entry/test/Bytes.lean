import Entry.Filter
import Entry.Other
import Entry.Boxed

/-! `lake env lean --run test/Bytes.lean FILE [other | boxed]`: the machine code of `filterPlan`; with `other`, the entry around
the kernels of `Entry/Other.lean`; with `boxed`, that of `boxed3Plan`. -/

open Entry

def main (args : List String) : IO Unit := do
  let path :: rest := args | throw (.userError "FILE [other | boxed]")
  let some b := compile (if rest = ["boxed"] then boxed3Plan else filterPlan) | throw (.userError "does not compile")
  let bytes ← if rest ≠ ["other"] then pure b.bytes else do
    let some (k, s) := filterPlan.bodies b.base b.sve | throw (.userError "no kernels")
    let some ws := (filterPlan.task.instrs (padded k) (s.map padded)).mapM ArmLower.encode | throw (.userError "no encoding")
    let bytes := ws.flatMap ArmLower.bytesOf
    unless checkOther filterPlan b.base b.sve bytes && !check filterPlan b.base b.sve bytes do throw (.userError "wrong check")
    pure bytes
  IO.FS.writeBinFile path ⟨(bytes.map UInt8.ofBitVec).toArray⟩
