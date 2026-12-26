import Entry.CpuWordProof
import Entry.EmitUser
import Entry.Example
import Entry.Feature
import Entry.FoldUser
import Entry.Forms
import Entry.JoinUser
import Entry.Narrow
import Entry.Receipt
import Entry.Sum
import Entry.User
import Entry.Witness
/-! `lake env lean test/Axioms.lean`: only propext, Classical.choice and Quot.sound may appear. -/
open Entry
#print axioms check_correct
#print axioms check_unique
#print axioms call_correct
#print axioms call_total
#print axioms multiplesOf3_correct
#print axioms program_correct
#print axioms Answer.ran
#print axioms filterRule
#print axioms emit_correct
#print axioms emitRule
#print axioms sends_correct
#print axioms fold_correct
#print axioms foldRule
#print axioms late_fast
#print axioms join_correct
#print axioms joined_wide
#print axioms Term.inSlot_den
#print axioms Entry.count_total
#print axioms sumRule
#print axioms feature_word_true
#print axioms cpuWord_true
#print axioms entry_forms
#print axioms receipt_checked
#print axioms entry_accepted
#print axioms program_accepted
#print axioms five_wide
#print axioms five_base
#print axioms machines_valid
#print axioms large_refused
