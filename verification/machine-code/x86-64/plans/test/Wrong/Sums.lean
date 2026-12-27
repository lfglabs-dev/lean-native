import Wrong.Terms

open Lean Meta Entry Entry.Gate

/-! Wrong plans for sums: a wrong body and a wrong first value. -/

def added (xs : Array UInt32) : UInt64 := xs.foldl (fun s x => if x % 3 == 0 then s + x.toUInt64 * 5 else s) 9
def looped (xs : Array UInt8) : UInt32 := Id.run do
  let mut s := 0
  for x in xs do
    if x > 7 then s := s + (x.toUInt32 ^^^ 3)
  return s

set_option maxHeartbeats 0 in
run_meta do
  planted ``added (.total 32 (m := 64)
    (.ite (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0)) (.bin .add (.lit 0) (.bin .mul .x (.lit 5))) (.lit 0)) 9)
  planted ``looped (.total 8 (m := 32) (.ite (.cmp .lt (.lit 7) .x) (.bin .add (.lit 0) (.bin .xor .x (.lit 3))) (.lit 0)) 0)
