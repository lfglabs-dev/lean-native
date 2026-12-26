import ArmLower.Forms
import ArmLower.Encode

/-!
# The list of forms is the one that ran on hardware

`test/forms-spark.tsv` is the table of the run on the DGX Spark, one line for each form. The build of this package fails
if `forms` gives other instruction words, or gives them in another order, or if a line does not say that the form ran and
agreed: at least one equal case, no different one, no error. This is a check that the compiler evaluates,
not a theorem. Replace the table only by one from a run on hardware (`HARDWARE.md`).
-/

namespace ArmLower

/-- The lines of the table without its heading, split into columns. -/
def Forms.table : List (List String) :=
  ((include_str "../test/forms-spark.tsv").splitOn "\n").drop 1 |>.filter (· ≠ "") |>.map (·.splitOn "\t")

/-- The instruction words of the table: its second column. -/
def Forms.tested : List String := Forms.table.map (·.getD 1 "")

/-- The line says that the form ran and agreed: columns `equal`, `different`, `error` and `verdict`. -/
def Forms.agrees (line : List String) : Bool :=
  ((line.getD 6 "").toNat?.any (0 < ·)) && line.getD 7 "" == "0" && line.getD 8 "" == "0" && line.getD 9 "" == "agrees"

#guard Forms.tested.length = 188 && forms.map (fun i => ((encode i).map (·.toHex)).getD "none") = Forms.tested
#guard Forms.table.all Forms.agrees

/- Lines that must not pass: not run, a difference, an error, blocked, and a table without results. -/
#guard [["0", "aa0003e0", "", "", "", "", "0", "0", "0", "agrees"], ["0", "aa0003e0", "", "", "", "", "5", "1", "0", "agrees"],
  ["0", "aa0003e0", "", "", "", "", "5", "0", "1", "agrees"], ["0", "aa0003e0", "", "", "", "", "5", "0", "0", "BLOCKED"],
  ["0", "aa0003e0", "", "", "", ""]].all (!Forms.agrees ·)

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
  (.simdImmShift true true 8 0 0 0 0, .simdImmShift true true 8 1 0 0 0)]

/- `form` keeps them apart, and the first of each has no form in the list. -/
#guard Forms.apart.all fun (a, b) => form a ≠ form b && !forms.contains (form a)

end ArmLower
