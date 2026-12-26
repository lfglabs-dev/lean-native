import Entry.SlotUser
import Entry.Receipt
import Image.Object
import Lean.Data.Json

/-!
# The files for a linker, and the check of what it made

`object` holds the images, one for each plan. `checked` looks at the final program. Its answer is the one of `receipt`, so
`receipt_checked` says what an accepted program satisfies: the hypotheses of `program_correct` about the files.
-/

namespace Entry.Files

open Lean (Json toJson)

/-- The plans that a program may use. Each reads and writes Lean array objects, through `objectMoves`. -/
def plans : List Plan := [objectPlan]

/-- The name of the function that reads the word for the CPU. The driver defines it: it is `getauxval(AT_HWCAP)`. -/
def cpuWordName : String := "cpu_feature_word"

def raw (bytes : List (BitVec 8)) : ByteArray := ⟨(bytes.map UInt8.ofBitVec).toArray⟩

/-- An object file for AArch64 with the images of these plans. -/
def object (ps : List Plan) : Except String ByteArray := do
  let ks ← ps.mapM fun p => match compileMoved objectMoves p with
    | some b => pure { name := p.name, bytes := raw b.bytes : Image.Kernel }
    | none => throw s!"{p.name} does not compile"
  return Image.object .aarch64 ks

/-- One plan in the final file `file`; `callers` are the other objects of the program. An error is the reason of the refusal. -/
def planChecked (file : ByteArray) (callers : List ByteArray) (p : Plan) : Except String Json := do
  let some b := compileMoved objectMoves p | throw s!"{p.name} does not compile"
  let r := receipt p.name (checkMoved objectMoves (check p b.base b.sve)) file (raw b.bytes) callers
  unless r.entry do throw s!"{p.name}: the checker of the entry refuses the bytes"
  match r.image with
  | .error e => throw s!"{p.name}: {e}"
  | .ok (address, calls) => return Json.mkObj [("name", toJson r.name), ("sha256", toJson r.sha256), ("size", toJson r.size),
      ("address", toJson address), ("calls", toJson calls), ("needs", toJson r.always), ("faster_with", toJson r.ifSet)]

def checked (file : ByteArray) (callers : List ByteArray) (ps : List Plan) : Except String (List Json) :=
  ps.mapM (planChecked file callers)

end Entry.Files
