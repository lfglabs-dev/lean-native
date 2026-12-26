import Wrong.Sends

/-! Wrong plans for a chain from bytes to larger words. -/

open Lean Meta Entry Entry.Gate

def raised (xs : Array UInt8) : Array UInt32 := (xs.map fun x => (x + 200).toUInt32 * 1000).filter (· % 7 != 1)

set_option maxHeartbeats 0 in
run_meta do
  planted ``raised
    (.and (.bool true) (.not (.cmp .eq (.bin .mod (.bin .mul (.bin .and (.bin .add .x (.lit 200)) (.lit 255)) (.lit 1000)) (.lit 7)) (.lit 1))))
    (.bin .mul (.bin .and (.bin .add .x (.lit 200)) (.lit 255)) (.lit 1000))
