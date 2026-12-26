import Wrong.Terms

open Lean Meta Entry Entry.Gate

/-! Wrong plans for sums: a wrong body, a wrong first value, and elements of another size. -/

def added (xs : Array UInt32) : UInt64 := xs.foldl (fun s x => if x % 3 == 0 then s + x.toUInt64 * 5 else s) 9
def looped (xs : Array UInt8) : UInt32 := Id.run do
  let mut s := 0
  for x in xs do
    if x > 7 then s := s + (x.toUInt32 ^^^ 3)
  return s

set_option maxHeartbeats 0 in
run_meta do
  let plan {m : Nat} (elem sum : Name) (g : Term m .word) (i : Nat) (f : Name) : MetaM Unit := do
    let (_, proof, _) ← equation makers (fun _ => false) f
    unless ← acceptsSum elem sum g i f proof do throwError "{f}: the right plan was refused"
    let mut n : Nat := 0
    for (g, i) in (wrong g).map (·, i) ++ [(g, i + 1), (g, 2 ^ 32 + i + 1)] do
      if ← acceptsSum elem sum g i f proof then throwError "{f}: a wrong plan was accepted: {repr g} {i}"
      if ← acceptsSum elem sum g i f (← mkEqRefl (mkConst f)) then throwError "{f}: a wrong plan was accepted by rfl"
      n := n + 1
    logInfo m!"{f}: the right plan accepted, {n} wrong plans refused"
  plan ``UInt32 ``UInt64 (m := 64)
    (.ite (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0)) (.bin .add (.lit 0) (.bin .mul .x (.lit 5))) (.lit 0)) 9 ``added
  plan ``UInt8 ``UInt32 (m := 32) (.ite (.cmp .lt (.lit 7) .x) (.bin .add (.lit 0) (.bin .xor .x (.lit 3))) (.lit 0)) 0 ``looped
