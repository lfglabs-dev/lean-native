import Plans.Name
import Rules.Gate

/-! Planted wrong plans: `lake build Wrong`. A search that gives another term, with the proof of the right one or with a proof
that is no proof, gets nothing accepted: the kernel decides. Each right statement is accepted, so the test sees the difference. -/

open Lean Meta Entry Entry.Gate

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

/-- The same as `accepts` in `Wrong/Filters.lean`, for a sum. -/
def acceptsSum {m : Nat} (elem sum : Name) (g : Term m .word) (i : Nat) (f : Name) (proof : Expr) : MetaM Bool := do
  let before ← getEnv
  try
    let side ← mkAppOptM ``total #[mkConst elem, mkConst sum, none, none, none, none, quote g, mkRawNatLit i]
    addAgain.add (.thmDecl { name := `t, levelParams := [], type := ← mkEq (mkConst f) side, value := proof })
    return true
  catch _ => return false
  finally setEnv before

/-- Whether the kernel takes `proof` as a proof of `type`. Only the answer that it proves something else is a no; every other error, as a
statement without a type or a proof that takes too long, ends the test. -/
def kernelTakes (type proof : Expr) : MetaM Bool := do
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats {}).toUSize defaultMaxRecDepth.toUSize
      (.thmDecl { name := `planted, levelParams := [], type, value := proof }) none with
  | .ok _ => return true
  | .error (.declTypeMismatch ..) => return false
  | .error e => throwError "no answer of the kernel: {e.toMessageData (← getOptions)}"
