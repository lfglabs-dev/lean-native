import Entry.GatherUser
import Entry.Narrow
import Entry.Receipt
import Image.Object
import Lean.Data.Json

/-!
# The files for a linker, and the check of what it made

`object` holds the images, one for each plan. `checked` looks at the final program. Its answer is the one of `receipt`, so
`receipt_checked` says what an accepted program satisfies: the hypotheses of `emit_correct` and `mixed_correct` about the files. Each plan
reads and writes Lean array objects, through `movesOf`.
-/

namespace Entry.Files

open Lean (Json toJson)

/-- The name of the function that reads the word for the CPU. The driver defines it: it is `getauxval(AT_HWCAP)`. -/
def cpuWordName : String := "cpu_feature_word"

/-- From the objects to what the entry reads and writes. An entry that gives a word gets no second object. -/
def movesOf (p : Plan) : Moves := match p.base.out with
  | .word .. => wordMoves
  | _ => objectMoves

theorem moves_mix {m : Nat} {name : String} {n i : Nat} {op : Mix} {g : Term m .word} {cs : Option (List Nat)} {p : Plan}
    (hp : mixPlan name n op g i cs = some p) : movesOf p = wordMoves := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hp
  rw [movesOf, (gatherKernel_run hk).2.1]

theorem moves_emit {name : String} {c : Term 32 .cond} {g : Term 32 .word} {cs : Option (List Nat)} {p : Plan}
    (hp : emitPlan name c g cs = some p) : movesOf p = objectMoves := by
  unfold emitPlan at hp
  dsimp only at hp
  split at hp <;> split at hp
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hp; rfl
  · cases hp; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hp; rfl
  · cases hp; rfl

def raw (bytes : List (BitVec 8)) : ByteArray := ⟨(bytes.map UInt8.ofBitVec).toArray⟩

/-- An object file for AArch64 with the images of these plans. -/
def object (ps : List Plan) : Except String ByteArray := do
  let ks ← ps.mapM fun p => match compileMoved (movesOf p) p with
    | some b => pure { name := p.name, bytes := raw b.bytes : Image.Kernel }
    | none => throw s!"{p.name} does not compile"
  return Image.object .aarch64 ks

/-- One plan in the final file `file`; `callers` are the other objects of the program. An error is the reason of the refusal. -/
def planChecked (file : ByteArray) (callers : List ByteArray) (p : Plan) : Except String Json := do
  let some b := compileMoved (movesOf p) p | throw s!"{p.name} does not compile"
  let r := receipt p.name (checkMoved (movesOf p) (check p b.base b.sve)) file (raw b.bytes) callers
  unless r.entry do throw s!"{p.name}: the checker of the entry refuses the bytes"
  match r.image with
  | .error e => throw s!"{p.name}: {e}"
  | .ok (address, calls) => return Json.mkObj [("name", toJson r.name), ("sha256", toJson r.sha256), ("size", toJson r.size),
      ("address", toJson address), ("calls", toJson calls), ("needs", toJson r.always), ("faster_with", toJson r.ifSet)]

def checked (file : ByteArray) (callers : List ByteArray) (ps : List Plan) : Except String (List Json) :=
  ps.mapM (planChecked file callers)

end Entry.Files
