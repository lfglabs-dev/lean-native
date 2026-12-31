import Entry.Receipt
import Entry.Rule
import Entry.Filter

/-! `lake env lean --run test/Receipt.lean PROGRAM CODE FUNCTION,.. CALLER.o..`: the receipt for `filter_mod3` in a linked program.
Then every byte of the entry in the program is changed, and `Image.check` must refuse each change. -/

open Entry

def main (args : List String) : IO UInt32 := do
  let program :: code :: allowed :: callers := args | throw (.userError "PROGRAM CODE FUNCTION,.. CALLER.o..")
  let file ← IO.FS.readBinFile program
  let code ← IO.FS.readBinFile code
  let allowed := (allowed.splitOn ",").map (·.toUTF8)
  let callers ← callers.mapM fun (c : String) => IO.FS.readBinFile c
  let some b := compile filterPlan | throw (.userError "does not compile")
  let r := receipt filterPlan.name (check filterPlan b.base b.sve) file code allowed callers
  IO.println s!"name {r.name}, size {r.size}, address {r.address}, always {r.always}, if the bit is set {r.ifSet}, entry {r.entry}"
  match r.image with
  | .ok (a, sites) => IO.println s!"image accepted: {a}, calls at {sites}"
  | .error e => IO.println s!"image refused: {e}"
  IO.println s!"sha256 {r.sha256}"
  let some o := (List.range (file.size - code.size)).find? fun o => Image.sameBytes file o code
    | throw (.userError "the code is not in the file")
  let bad := (List.range code.size).filter fun i =>
    (receipt filterPlan.name (check filterPlan b.base b.sve) (file.set! (o + i) (file.get! (o + i) ^^^ UInt8.ofNat (1 <<< (i % 8)))) code allowed callers).accepted
  IO.println s!"{code.size} changed programs, {bad.length} accepted"
  return if r.accepted && bad.isEmpty then 0 else 1
