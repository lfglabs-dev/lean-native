import Wrong.Terms

open Lean Meta Entry Entry.Gate

/-! Wrong plans for chains with words of several sizes. -/

def cut (xs : Array UInt32) : Array UInt8 := (xs.filter (· > 9)).map fun x => (x.toUInt16 * 5 / 3).toUInt8
def raised (xs : Array UInt8) : Array UInt32 := (xs.map fun x => (x + 200).toUInt32 * 1000).filter (· % 7 != 1)

def acceptsSends (c : Term 32 .cond) (g : Term 32 .word) (f : Name) (proof : Expr) : MetaM Bool := do
  let before ← getEnv
  try
    let .forallE _ array _ _ ← inferType (mkConst f) | return false
    let type ← withLocalDeclD `xs array fun xs => do
      mkForallFVars #[xs] (← mkAppM ``Sends #[xs, mkApp (mkConst f) xs, quote c, quote g])
    addAgain.add (.thmDecl { name := `t, levelParams := [], type, value := proof })
    return true
  catch _ => return false
  finally setEnv before

def casesSends : List (Name × Term 32 .cond × Term 32 .word) := [
  (``cut, .and (.bool true) (.cmp .lt (.lit 9) .x),
    .bin .and (.bin .div (.bin .and (.bin .mul .x (.lit 5)) (.lit 65535)) (.lit 3)) (.lit 255)),
  (``raised, .and (.bool true) (.not (.cmp .eq (.bin .mod (.bin .mul (.bin .and (.bin .add .x (.lit 200)) (.lit 255)) (.lit 1000)) (.lit 7)) (.lit 1))),
    .bin .mul (.bin .and (.bin .add .x (.lit 200)) (.lit 255)) (.lit 1000))]

set_option maxHeartbeats 0 in
run_meta do
  for (f, c, g) in casesSends do
    let (_, proof, a) ← equation makers (fun _ => false) f
    unless ← acceptsSends c g f proof do throwError "{f}: the right plan was refused; the search has {a.statement}"
    let mut n : Nat := 0
    for (c, g) in (wrong c).map (·, g) ++ (wrong g).map (c, ·) do
      if ← acceptsSends c g f proof then throwError "{f}: a wrong plan was accepted: {repr c} {repr g}"
      n := n + 1
    logInfo m!"{f}: the right plan accepted, {n} wrong plans refused"
