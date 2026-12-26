import Wrong.Terms

/-! Wrong plans for filters and maps. -/

open Lean Meta Entry Entry.Gate

def thirds (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0 && x < 1000
def lines (xs : Array UInt32) : Array UInt32 := xs.map fun x => if x > 7 then x * 5 + 2 else x
def chained (xs : Array UInt32) : Array UInt32 := (xs.map (· + 1)).filter (· &&& 6 != 2)

/-- Whether the kernel takes the statement with this proof. -/
def accepts (c : Term 32 .cond) (g : Term 32 .word) (f : Name) (proof : Expr) : MetaM Bool := do
  let side ← mkAppOptM ``emit #[mkConst ``UInt32, none, none, quote c, quote g]
  let before ← getEnv
  try
    addAgain.add (.thmDecl { name := `t, levelParams := [], type := ← mkEq (mkConst f) side, value := proof })
    return true
  catch _ => return false
  finally setEnv before

/-- The functions with the terms that the search must find. -/
def cases : List (Name × Term 32 .cond × Term 32 .word) := [
  (``thirds, .and (.bool true) (.and (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0)) (.cmp .lt .x (.lit 1000))), .x),
  (``lines, .bool true, .ite (.cmp .lt (.lit 7) .x) (.bin .add (.bin .mul .x (.lit 5)) (.lit 2)) .x),
  (``chained, .and (.bool true) (.not (.cmp .eq (.bin .and (.bin .add .x (.lit 1)) (.lit 6)) (.lit 2))), .bin .add .x (.lit 1))]

set_option maxHeartbeats 0 in
run_meta do
  for (f, c, g) in cases do
    let (_, proof, _) ← equation makers (fun _ => false) f
    unless ← accepts c g f proof do throwError "{f}: the right plan was refused"
    let mut n : Nat := 0
    for (c, g) in (wrong c).map (·, g) ++ (wrong g).map (c, ·) do
      if ← accepts c g f proof then throwError "{f}: a wrong plan was accepted: {repr c} {repr g}"
      if ← accepts c g f (← mkEqRefl (mkConst f)) then throwError "{f}: a wrong plan was accepted by rfl"
      n := n + 1
    logInfo m!"{f}: the right plan accepted, {n} wrong plans refused"
