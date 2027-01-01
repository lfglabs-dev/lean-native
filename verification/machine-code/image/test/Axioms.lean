import Image.Bytes
import Image.Caller
import Image.Check
import Image.Complete
import Image.Elf
import Image.Format
import Image.Loader
import Image.Object
import Image.Proof
import Image.Spec
import Image.View

/-! `lake env lean test/Axioms.lean`: only propext, Classical.choice and Quot.sound may appear. -/
open Image
#print axioms check_sound
#print axioms callers_sound
#print axioms uses_complete
#print axioms check_complete
#print axioms uses_apart
#print axioms caller_defined_once
#print axioms calls_allowed
#print axioms kernel_undefined
#print axioms kernel_named_once
#print axioms loaded_exists
#print axioms Bytes.get_eq
#print axioms Bytes.byteAt_eq
