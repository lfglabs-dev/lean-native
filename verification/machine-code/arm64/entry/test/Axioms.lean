import Entry.EmitUser
import Entry.GatherUser
import Entry.Example
import Entry.Files
import Entry.Name
import Entry.Narrow
import Entry.Receipt
import Entry.Sum
import Entry.User
import Entry.Witness
import Rules.Boxes
/-! `lake env lean test/Axioms.lean`: only propext, Classical.choice and Quot.sound may appear. -/
open Entry
#print axioms check_fits
#print axioms check_unique
#print axioms emit_fits
#print axioms emit_correct
#print axioms filterRule
#print axioms sumRule
#print axioms summed_total
#print axioms met_joined
#print axioms gather_fits
#print axioms gathered_mixed
#print axioms mixed_correct
#print axioms sends_correct
#print axioms Files.moves_mix
#print axioms Files.moves_emit
