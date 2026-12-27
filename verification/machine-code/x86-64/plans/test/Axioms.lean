import Plans.EmitUser
import Plans.JoinUser
import Plans.Name
import Plans.Narrow

/-! `lake env lean test/Axioms.lean`: only propext, Classical.choice and Quot.sound may appear. -/
open Entry
#print axioms check_correct
#print axioms check_unique
#print axioms emitRule
#print axioms emit_correct
#print axioms sends_correct
#print axioms late_fast
#print axioms foldRule
#print axioms fold_correct
#print axioms join_correct
#print axioms Entry.planOf_emit
#print axioms Entry.planOf_total
#print axioms Entry.planOf_joined
#print axioms Entry.planOf_fits
