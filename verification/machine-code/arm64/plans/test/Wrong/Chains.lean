import Wrong.Terms

/-! Wrong plans for a chain from words to smaller ones. -/

open Lean Meta Entry Entry.Gate

def cut (xs : Array UInt32) : Array UInt8 := (xs.filter (· > 9)).map fun x => (x.toUInt16 * 5 / 3).toUInt8

set_option maxHeartbeats 0 in
run_meta do
  planted ``cut (.emit
    (.and (.bool true) (.cmp .lt (.lit 9) .x))
    (.bin .and (.bin .div (.bin .and (.bin .mul .x (.lit 5)) (.lit 65535)) (.lit 3)) (.lit 255)))
