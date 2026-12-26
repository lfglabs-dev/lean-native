import Entry.Gate

/-! Planted wrong plans: `lake env lean test/Wrong.lean`. A search that gives another term, with the proof of the right one or with a proof
that is no proof, gets nothing accepted: the kernel decides. Each right statement is accepted, so the test sees the difference. -/

open Lean Meta Entry Entry.Gate

/-- The plan is not looked at here: the code comes later, and `check` decides about it. -/
def noSearch (_ : Unit → Option Plan) : Except String Plan := .ok filterPlan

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
    let (_, proof, _) ← equation (fun _ => false) f noSearch
    unless ← accepts c g f proof do throwError "{f}: the right plan was refused"
    let mut n : Nat := 0
    for (c, g) in (wrong c).map (·, g) ++ (wrong g).map (c, ·) do
      if ← accepts c g f proof then throwError "{f}: a wrong plan was accepted: {repr c} {repr g}"
      if ← accepts c g f (← mkEqRefl (mkConst f)) then throwError "{f}: a wrong plan was accepted by rfl"
      n := n + 1
    logInfo m!"{f}: the right plan accepted, {n} wrong plans refused"

/-! The same for sums: a wrong body, a wrong first value, and elements of another size. -/

def added (xs : Array UInt32) : UInt64 := xs.foldl (fun s x => if x % 3 == 0 then s + x.toUInt64 * 5 else s) 9
def looped (xs : Array UInt8) : UInt32 := Id.run do
  let mut s := 0
  for x in xs do
    if x > 7 then s := s + (x.toUInt32 ^^^ 3)
  return s

def acceptsSum {m : Nat} (elem sum : Name) (g : Term m .word) (i : Nat) (f : Name) (proof : Expr) : MetaM Bool := do
  let before ← getEnv
  try
    let side ← mkAppOptM ``total #[mkConst elem, mkConst sum, none, none, none, none, quote g, mkRawNatLit i]
    addAgain.add (.thmDecl { name := `t, levelParams := [], type := ← mkEq (mkConst f) side, value := proof })
    return true
  catch _ => return false
  finally setEnv before

set_option maxHeartbeats 0 in
run_meta do
  let plan {m : Nat} (elem sum : Name) (g : Term m .word) (i : Nat) (f : Name) : MetaM Unit := do
    let (_, proof, _) ← equation (fun _ => false) f noSearch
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

/-! The same for chains with words of several sizes. -/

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
    let (_, proof, a) ← equation (fun _ => false) f noSearch
    unless ← acceptsSends c g f proof do throwError "{f}: the right plan was refused; the search has {a.statement}"
    let mut n : Nat := 0
    for (c, g) in (wrong c).map (·, g) ++ (wrong g).map (c, ·) do
      if ← acceptsSends c g f proof then throwError "{f}: a wrong plan was accepted: {repr c} {repr g}"
      n := n + 1
    logInfo m!"{f}: the right plan accepted, {n} wrong plans refused"

/-! The same for the other loops; the wrong plans have another operation too. -/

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
    let (_, proof, a) ← equation (fun _ => false) f noSearch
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
  let (_, proof, a) ← equation (fun _ => false) ``numbered noSearch
  unless ← acceptsSum ``UInt32 ``UInt32 g i ``numbered proof do throwError "numbered: the right plan was refused; the search has {a.statement}"
  let others := (wrong g).map (·, i) ++ [(g, 1)]
  for (g, i) in others do
    if ← acceptsSum ``UInt32 ``UInt32 g i ``numbered proof then throwError "numbered: a wrong plan was accepted: {repr g} {i}"
  logInfo m!"numbered: the right plan accepted, {others.length} wrong plans refused"
