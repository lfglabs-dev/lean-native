import Wrong.Terms

/-! Wrong plans for filters and maps. -/

open Lean Meta Entry Entry.Gate

def thirds (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0 && x < 1000
def lines (xs : Array UInt32) : Array UInt32 := xs.map fun x => if x > 7 then x * 5 + 2 else x
def chained (xs : Array UInt32) : Array UInt32 := (xs.map (· + 1)).filter (· &&& 6 != 2)

set_option maxHeartbeats 0 in
run_meta do
  planted ``thirds (.emit (.and (.bool true) (.and (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0)) (.cmp .lt .x (.lit 1000)))) .x)
  planted ``lines (.emit (.bool true) (.ite (.cmp .lt (.lit 7) .x) (.bin .add (.bin .mul .x (.lit 5)) (.lit 2)) .x))
  planted ``chained (.emit (.and (.bool true) (.not (.cmp .eq (.bin .and (.bin .add .x (.lit 1)) (.lit 6)) (.lit 2)))) (.bin .add .x (.lit 1)))
