import Plans.EmitUser
import Plans.Forms
import Plans.GatherUser
import Plans.Name
import Plans.Narrow

/-! `lake env lean test/Axioms.lean`: only propext, Classical.choice and Quot.sound may appear. -/
open Entry
#print axioms check_fits
#print axioms check_unique
#print axioms checkMoved_unique
#print axioms body_forms
#print axioms emit_fits
#print axioms emit_correct
#print axioms gather_fits
#print axioms gathered_mixed
#print axioms mixed_correct
#print axioms sends_correct
#print axioms planOf_emit
#print axioms planOf_total
#print axioms planOf_joined
#print axioms planOf_fits
