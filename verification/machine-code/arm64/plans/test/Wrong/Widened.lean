import Wrong.Terms

/-! Wrong plans for a chain from bytes to larger words. -/

open Lean Meta Entry Entry.Gate

def raised (xs : Array UInt8) : Array UInt32 := (xs.map fun x => (x + 200).toUInt32 * 3).filter (· != 9)

set_option maxHeartbeats 0 in
run_meta do
  planted ``raised (.emit (.and (.bool true) (.not (.cmp .eq (.bin .mul (.bin .and (.bin .add .x (.lit 200)) (.lit 255)) (.lit 3)) (.lit 9))))
    (.bin .mul (.bin .and (.bin .add .x (.lit 200)) (.lit 255)) (.lit 3)))
