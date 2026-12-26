import Wrong.Terms

open Lean Meta Entry Entry.Gate

/-! Wrong plans for the other loops; the wrong plans have another operation too. -/

def largest_ (xs : Array UInt32) : UInt32 := xs.foldl (fun s x => if x % 3 == 0 && x * 5 > s then x * 5 else s) 9
def mixed_ (xs : Array UInt8) : UInt32 := Id.run do
  let mut s := 0
  for x in xs do
    if x > 7 then s := s ^^^ (x.toUInt32 + 3)
  return s
def numbered (xs : Array UInt32) : UInt32 := (xs.countP (· % 3 == 0)).toUInt32

set_option maxHeartbeats 0 in
run_meta do
  planted ``largest_ (.joined 32 .max (m := 32) (.ite (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0)) (.bin .mul .x (.lit 5)) (.lit 0)) 9)
  planted ``mixed_ (.joined 8 .xor (m := 32) (.ite (.cmp .lt (.lit 7) .x) (.bin .add .x (.lit 3)) (.lit 0)) 0)
  planted ``numbered (.total 32 (m := 32) (.ite (.and (.bool true) (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0))) (.lit 1) (.lit 0)) 0)
