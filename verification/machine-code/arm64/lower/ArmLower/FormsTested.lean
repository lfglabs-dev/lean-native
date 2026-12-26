import ArmLower.Forms
import ArmLower.Encode

/-!
# The list of forms is the one that ran on hardware

`test/forms-spark.tsv` is the table of the run on the DGX Spark, one line for each form. The build of this package fails
if `Forms.tested` gives other instruction words, or gives them in another order, if a line does not say that the form ran and
agreed (at least one equal case, no different one, no error), or if the text is anything but the heading and these lines.
This is a check that the compiler evaluates, not a theorem. Replace the table only by one from a run on hardware (`HARDWARE.md`).
-/

namespace ArmLower

/-- The table as `emitted.py` wrote it. -/
def Forms.table : String := include_str "../test/forms-spark.tsv"

def Forms.heading : String :=
  "number\tword\tform\tconstants\tsnippets of cases.py\tnew snippets\tequal\tdifferent\terror\tverdict\tnote"

/-- The line says that the form with this number and this instruction word ran and agreed: eleven columns, at least one
    equal case, no different one, no error, the verdict, no note. -/
def Forms.agrees (number : Nat) (word line : String) : Bool :=
  match line.splitOn "\t" with
  | [n, w, _, _, _, _, equal, different, error, verdict, note] => n == toString number && w == word &&
      equal.toNat?.any (0 < ·) && different == "0" && error == "0" && verdict == "agrees" && note == ""
  | _ => false

/-- The text is the heading, then one line that agrees for each of the words, in their order, and nothing else. -/
def Forms.allAgree (words : List String) (text : String) : Bool :=
  match text.splitOn "\n" with
  | [] => false
  | first :: lines => first == Forms.heading && lines.length == words.length + 1 && lines.getLast? == some "" &&
      ((words.zip lines).zipIdx.all fun ((w, l), n) => Forms.agrees n w l)

/-- The words of the list. -/
def Forms.words : List String := (Forms.tested encode).map fun i => ((encode i).map (·.toHex)).getD "none"

#guard Forms.words.length = 229 && Forms.allAgree Forms.words Forms.table

/-- A line of the table with these results. -/
def Forms.row (n w results : String) : String := s!"{n}\t{w}\tf\t\t\t\t{results}"

/- Two words: the good table passes, each of the others fails. -/
#guard
  let table (ls : List String) := "\n".intercalate (Forms.heading :: ls ++ [""])
  let ok := "5\t0\t0\tagrees\t"
  let (a, b) := (Forms.row "0" "aa" ok, Forms.row "1" "bb" ok)
  let bad := Forms.row "0" "aa" "5\t1\t0\tBLOCKED\t"
  Forms.allAgree ["aa", "bb"] (table [a, b]) && [
    -- not run, a difference, an error, blocked, a note, no number
    table [Forms.row "0" "aa" "0\t0\t0\tagrees\t", b], table [Forms.row "0" "aa" "5\t1\t0\tagrees\t", b],
    table [Forms.row "0" "aa" "5\t0\t1\tagrees\t", b], table [Forms.row "0" "aa" "5\t0\t0\tBLOCKED\t", b],
    table [Forms.row "0" "aa" "5\t0\t0\tagrees\tx", b], table [Forms.row "0" "aa" "x\t0\t0\tagrees\t", b],
    -- a bad line in place of the heading, at the end of a good line, as one more line, between empty ones
    "\n".intercalate [bad, a, b, ""], table [a ++ bad, b], table [a, b, bad], table [bad, a, b], table [a, b, "", bad],
    -- columns missing, one more, lines missing, exchanged, twice, no end of the last line, a carriage return, nothing
    table ["0\taa\tf", b], table [Forms.row "0" "aa" "5\t0\t0\tagrees", b], table [a ++ "\t", b], table [a], table [b, a], table [a, a],
    "\n".intercalate [Forms.heading, a, b], table [a ++ "\r", b], table [], ""].all (!Forms.allAgree ["aa", "bb"] ·)

/-- Pairs of instructions that differ in what they do, though they look alike. `emit` gives at most the second of each. -/
def Forms.apart : List (Arm64.Instr × Arm64.Instr) := [
  -- x31 is no general register
  (.addSubImm .W64 .ADD (.gpr 31) (.gpr 1) 0 false, .addSubImm .W64 .ADD (.gpr 0) (.gpr 1) 0 false),
  -- offsets that the scaled field does not hold: no word has them
  (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 1) 1), .ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 1) 8)),
  (.str .W32 (.gpr 0) (.Offset (.gpr 1) (-4)), .str .W32 (.gpr 0) (.Offset (.gpr 1) 4)),
  (.ldrSimd .Q128 0 (.Offset (.gpr 1) 8), .ldrSimd .Q128 0 (.Offset (.gpr 1) 16)),
  -- LDUR and STUR
  (.ldr .W64 .X64 false (.gpr 0) (.UnscaledOffset (.gpr 1) 1), .ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 1) 8)),
  (.str .W32 (.gpr 0) (.UnscaledOffset (.gpr 1) (-4)), .str .W32 (.gpr 0) (.Offset (.gpr 1) 4)),
  (.ldrSimd .Q128 0 (.UnscaledOffset (.gpr 1) 8), .ldrSimd .Q128 0 (.Offset (.gpr 1) 16)),
  -- an address that changes its base register, which is also loaded or stored
  (.ldr .W64 .X64 false (.gpr 1) (.PreIndex (.gpr 1) 8), .ldr .W64 .X64 false (.gpr 2) (.PreIndex (.gpr 1) 8)),
  (.ldr .W64 .X64 false (.gpr 1) (.PostIndex (.gpr 1) 8), .ldr .W64 .X64 false (.gpr 2) (.PostIndex (.gpr 1) 8)),
  (.str .X64 (.gpr 1) (.PreIndex (.gpr 1) 8), .str .X64 (.gpr 2) (.PreIndex (.gpr 1) 8)),
  -- MVNI with two constants
  (.simdImmShift true true 0 0 0 0 0, .simdImmShift true true 0 0 0 1 0),
  -- SBFIZ, and bit fields on 32 bits
  (.bitfield .W64 .SBFM (.gpr 0) (.gpr 1) 60 59, .bitfield .W64 .UBFM (.gpr 0) (.gpr 1) 60 59),
  (.bitfield .W32 .UBFM (.gpr 0) (.gpr 1) 28 27, .bitfield .W32 .UBFM (.gpr 0) (.gpr 1) 27 26),
  -- SCVTF, `INS` and `UMOV` with the zero register
  (.fmovGprVec true 1 0 2 31 0, .fmovGprVec true 1 0 2 1 0),
  (.simdInsDup true false 8 3 31 0, .simdInsDup true false 8 3 1 0),
  (.simdInsDup true false 8 7 0 31, .simdInsDup true false 8 7 0 1),
  -- `EXT` on 64 bits has no position 8
  (.simdExt false 0 8 0 0, .simdExt false 0 1 0 0),
  -- shifts by the whole lane, for lanes of 8, 16, 32 and 64 bits
  (.simdImmShift true true 1 0 0 0 0, .simdImmShift true true 1 1 0 0 0),
  (.simdImmShift true true 2 0 0 0 0, .simdImmShift true true 2 1 0 0 0),
  (.simdImmShift true true 4 0 0 0 0, .simdImmShift true true 4 1 0 0 0),
  (.simdImmShift true true 8 0 0 0 0, .simdImmShift true true 8 1 0 0 0),
  -- a narrowing shift from lanes of 128 bits
  (.simdImmShift false false 8 1 0x10 0 0, .simdImmShift false false 4 1 0x10 0 0),
  -- pairs: one register loaded twice, offsets that the field does not hold, a base register that changes
  (.ldpSimd .Q128 2 2 (.Offset (.gpr 1) 0), .ldpSimd .Q128 2 3 (.Offset (.gpr 1) 0)),
  (.ldpSimd .Q128 2 3 (.Offset (.gpr 1) 8), .ldpSimd .Q128 2 3 (.Offset (.gpr 1) 16)),
  (.stpSimd .Q128 2 3 (.Offset (.gpr 1) 1024), .stpSimd .Q128 2 3 (.Offset (.gpr 1) 1008)),
  (.stpSimd .Q128 2 3 (.PostIndex (.gpr 1) 32), .stpSimd .Q128 2 3 (.Offset (.gpr 1) 32))]

/- `form` keeps them apart, and the first of each has no form in the list. -/
#guard Forms.apart.all fun (a, b) => form a ≠ form b && !(Forms.tested encode).contains (form a)

end ArmLower
