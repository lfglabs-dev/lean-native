import Installed.Witness
/-! `lake env lean test/Axioms.lean`: only propext, Classical.choice and Quot.sound may appear. -/
open Installed
#print axioms branch_decodes
#print axioms installed_correct
#print axioms call_correct
#print axioms callFast_correct
#print axioms call_total
#print axioms callFast_total
#print axioms isCall_of_object
#print axioms object_call_correct
#print axioms object_callFast_correct
#print axioms object_call_total
#print axioms object_callFast_total
#print axioms Witness.accepted
#print axioms Witness.object_branches
#print axioms Witness.is_loaded
#print axioms Witness.not_apart
#print axioms Witness.machine_valid
#print axioms Witness.call_witness
#print axioms Witness.jmp_witness
