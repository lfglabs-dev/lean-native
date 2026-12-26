import Entry.Gate

/-! Planted wrong plans: `lake env lean test/Wrong.lean`. A search that gives another term, with the proof of the right one or with a proof
that is no proof, gets nothing accepted: the kernel decides. Each right statement is accepted, so the test sees the difference. -/

open Lean Meta Entry Entry.Gate

def thirds (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 == 0 && x < 1000
def lines (xs : Array UInt32) : Array UInt32 := xs.map fun x => if x > 7 then x * 5 + 2 else x
def chained (xs : Array UInt32) : Array UInt32 := (xs.map (· + 1)).filter (· &&& 6 != 2)

/-- Every term with one place changed: a number, an operation, or the sides exchanged. -/
def wrong {n : Nat} : {k : Kind} → Term n k → List (Term n k)
  | _, .x => [.lit 0]
  | _, .lit v => [.lit (v + 1), .x]
  | _, .bool b => [.bool !b]
  | _, .bin op a b => ([Op.add, .sub, .mul, .div, .mod, .and, .or, .xor, .shl, .shr].filter (· != op)).map (.bin · a b) ++
      (wrong a).map (.bin op · b) ++ (wrong b).map (.bin op a ·)
  | _, .cmp op a b => ([Cmp.eq, .ne, .lt, .le].filter (· != op)).map (.cmp · a b) ++
      (wrong a).map (.cmp op · b) ++ (wrong b).map (.cmp op a ·)
  | _, .and a b => .or a b :: (wrong a).map (.and · b) ++ (wrong b).map (.and a ·)
  | _, .or a b => .and a b :: (wrong a).map (.or · b) ++ (wrong b).map (.or a ·)
  | _, .not a => a :: (wrong a).map .not
  | _, .ite c a b => .ite c b a :: (wrong c).map (.ite · a b) ++ (wrong a).map (.ite c · b) ++ (wrong b).map (.ite c a ·)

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
    let (_, proof, _, _) ← equation (fun _ => false) f
    unless ← accepts c g f proof do throwError "{f}: the right plan was refused"
    let mut n : Nat := 0
    for (c, g) in (wrong c).map (·, g) ++ (wrong g).map (c, ·) do
      if ← accepts c g f proof then throwError "{f}: a wrong plan was accepted: {repr c} {repr g}"
      if ← accepts c g f (← mkEqRefl (mkConst f)) then throwError "{f}: a wrong plan was accepted by rfl"
      n := n + 1
    logInfo m!"{f}: the right plan accepted, {n} wrong plans refused"
