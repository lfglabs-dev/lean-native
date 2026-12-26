import Wrong.Terms

/-! What `Chains.lean` and `Widened.lean` run: wrong plans for chains with words of several sizes. -/

open Lean Meta Entry Entry.Gate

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

/-- The plan is accepted, and none with one place changed. -/
def planted (f : Name) (c : Term 32 .cond) (g : Term 32 .word) : MetaM Unit := do
  let (_, proof, a) ← equation makers (fun _ => false) f
  unless ← acceptsSends c g f proof do throwError "{f}: the right plan was refused; the search has {a.statement}"
  let mut n : Nat := 0
  for (c, g) in (wrong c).map (·, g) ++ (wrong g).map (c, ·) do
    if ← acceptsSends c g f proof then throwError "{f}: a wrong plan was accepted: {repr c} {repr g}"
    n := n + 1
  logInfo m!"{f}: the right plan accepted, {n} wrong plans refused"
