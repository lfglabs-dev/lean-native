import ArmLower.Forms
import ArmLower.Encode

/-!
# The list of forms is the one that ran on hardware

`test/forms-spark.tsv` is the table of the run on the DGX Spark, one line for each form. The build of this package fails
if `forms` gives other instruction words, or gives them in another order. This is a check that the compiler evaluates,
not a theorem. Replace the table only by one from a run on hardware (`HARDWARE.md`).
-/

namespace ArmLower

/-- The instruction words of the table: its second column. -/
def Forms.tested : List String :=
  ((include_str "../test/forms-spark.tsv").splitOn "\n").drop 1 |>.filter (· ≠ "") |>.map fun l =>
    (l.splitOn "\t").getD 1 ""

#guard Forms.tested.length = 188 && forms.map (fun i => ((encode i).map (·.toHex)).getD "none") = Forms.tested

end ArmLower
