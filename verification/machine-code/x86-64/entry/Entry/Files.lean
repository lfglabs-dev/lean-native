import Entry.CpuWord
import Entry.Plans
import Entry.Receipt
import Image.Object
import Lean.Data.Json

/-!
# The files for a linker, and the check of what it made

`object` holds the images: one for each plan, and the code that makes the feature word. `checked` looks at the final program. Its
answer is the one of `receipt`, so `receipt_checked` says what an accepted program satisfies.
-/

namespace Entry.Files

open Lean (Json toJson)

/-- The plans that a program may use. -/
def plans : List Plan := PlanName.all.map (·.plan)

def cpuWordName : String := "cpu_feature_word"

def raw (bytes : List X86.Byte) : ByteArray := ⟨(bytes.map UInt8.ofBitVec).toArray⟩

/-- An object file for x86-64 with the images of these plans. -/
def object (ps : List Plan) : Except String ByteArray := do
  let some w := cpuWordBytes | throw "no bytes for the feature word"
  let ks ← ps.mapM fun p => match compile p with
    | some b => pure { name := p.name, bytes := raw b.bytes : Image.Kernel }
    | none => throw s!"{p.name} does not compile"
  return Image.object .x86_64 (ks ++ [{ name := cpuWordName, bytes := raw w }])

/-- What the receipt of a build says of one image in the final file. -/
def fields (name : String) (code : ByteArray) (at_ : Nat × List Nat) (more : List (String × Json)) : Json :=
  Json.mkObj ([("name", toJson name), ("sha256", toJson (Sha256.hex code)), ("size", toJson code.size),
    ("address", toJson at_.1), ("calls", toJson at_.2)] ++ more)

/-- One plan in the final file `file`; `callers` are the objects with the callers. The functions there that call the machine code must be
`symbols`, all and no other: `Image.check` finds each under its name in `file`, with the code of the object. An error is the reason of
the refusal. -/
def planChecked (file : ByteArray) (callers : List ByteArray) (p : Plan) (symbols : List String) : Except String Json := do
  let found := (← callers.mapM (Image.uses .x86_64 p.name.toUTF8)).flatten.map fun u => (String.fromUTF8? u.name).getD "?"
  unless found.all symbols.contains && symbols.all found.contains do
    throw s!"{p.name}: called by {found.eraseDups}, not by {symbols}"
  let some b := compile p | throw s!"{p.name} does not compile"
  let code := raw b.bytes
  let r := receipt p b.base b.fast file code callers
  unless r.entry do throw s!"{p.name}: the checker of the entry refuses the bytes"
  match r.image with
  | .error e => throw s!"{p.name}: {e}"
  | .ok a => return fields p.name code a [("wrappers", toJson symbols), ("needs", toJson r.always), ("faster_with", toJson r.ifSet)]

/-- The images of the plans in `uses`, a list of plans and symbols of functions, then the code that makes the feature word. -/
def checked (file : ByteArray) (callers : List ByteArray) (uses : List (String × String)) : Except String (List Json) := do
  let some w := cpuWordBytes | throw "no bytes for the feature word"
  let js ← (plans.filter fun p => uses.any (·.1 == p.name)).mapM fun p =>
    planChecked file callers p ((uses.filter (·.1 == p.name)).map (·.2))
  match imageAnswer file cpuWordName.toUTF8 (raw w) callers with
  | .error e => throw s!"{cpuWordName}: {e}"
  | .ok a => return js ++ [fields cpuWordName (raw w) a []]

end Entry.Files
