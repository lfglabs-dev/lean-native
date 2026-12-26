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

def acceptsJoin {m : Nat} (elem sum : Name) (op : Join) (g : Term m .word) (i : Nat) (f : Name) (proof : Expr) : MetaM Bool := do
  let before ← getEnv
  try
    let side ← mkAppOptM ``joined #[mkConst elem, mkConst sum, none, none, none, none, quoteJoin op, quote g, mkRawNatLit i]
    addAgain.add (.thmDecl { name := `t, levelParams := [], type := ← mkEq (mkConst f) side, value := proof })
    return true
  catch _ => return false
  finally setEnv before

set_option maxHeartbeats 0 in
run_meta do
  let plan {m : Nat} (elem sum : Name) (op : Join) (g : Term m .word) (i : Nat) (f : Name) : MetaM Unit := do
    let (_, proof, a) ← equation makers (fun _ => false) f
    unless ← acceptsJoin elem sum op g i f proof do throwError "{f}: the right plan was refused; the search has {a.statement}"
    let mut n : Nat := 0
    for (op, g, i) in (wrong g).map (op, ·, i) ++ [(op, g, i + 1), (op, g, 2 ^ 32 + i + 1)] ++
        ([Join.xor, .and, .or, .min, .max].filter (· != op)).map (·, g, i) do
      if ← acceptsJoin elem sum op g i f proof then throwError "{f}: a wrong plan was accepted: {repr op} {repr g} {i}"
      if ← acceptsJoin elem sum op g i f (← mkEqRefl (mkConst f)) then throwError "{f}: a wrong plan was accepted by rfl"
      n := n + 1
    logInfo m!"{f}: the right plan accepted, {n} wrong plans refused"
  plan ``UInt32 ``UInt32 (m := 32) .max
    (.ite (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0)) (.bin .mul .x (.lit 5)) (.lit 0)) 9 ``largest_
  plan ``UInt8 ``UInt32 (m := 32) .xor (.ite (.cmp .lt (.lit 7) .x) (.bin .add .x (.lit 3)) (.lit 0)) 0 ``mixed_
  let (g, i) := ((.ite (.and (.bool true) (.cmp .eq (.bin .mod .x (.lit 3)) (.lit 0))) (.lit 1) (.lit 0) : Term 32 .word), 0)
  let (_, proof, a) ← equation makers (fun _ => false) ``numbered
  unless ← acceptsSum ``UInt32 ``UInt32 g i ``numbered proof do throwError "numbered: the right plan was refused; the search has {a.statement}"
  let others := (wrong g).map (·, i) ++ [(g, 1)]
  for (g, i) in others do
    if ← acceptsSum ``UInt32 ``UInt32 g i ``numbered proof then throwError "numbered: a wrong plan was accepted: {repr g} {i}"
  logInfo m!"numbered: the right plan accepted, {others.length} wrong plans refused"
