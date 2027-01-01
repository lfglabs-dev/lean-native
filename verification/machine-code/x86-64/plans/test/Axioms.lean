import Plans.EmitUser
import Plans.JoinUser
import Plans.Name
import Plans.Narrow
import Plans.Witness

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
#print axioms goes_iff
#print axioms computes_array
#print axioms computes_multiplesOf3
#print axioms ComputesArray.mono
#print axioms reaches_meet
#print axioms filter_program
#print axioms refusal_program
#print axioms filter_computes
#print axioms refusal_computes_nothing
#print axioms premises_met
#print axioms filter_unique
#print axioms filter_not
