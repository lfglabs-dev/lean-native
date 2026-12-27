import LeanNative.IR.LNIR0

/-!
# Hand a freed cell to the next allocation (`LeanNative.Transform.DropToken`)

`ExpandDel` turns `del t; k` into a join that drops either a cell with `n` object fields, all `box(0)`, or `box(0)`:

    jp j p := (dec p; k);  if isShared = 0 then (t[0] := box(0); ...; jmp j t) else jmp j box(0)

If a path of `k` allocates `n` object fields, a blank cell `c` waits for that allocation:

    dec p; k   ==>   dec p; c := ctor_0 [box(0), ...]; k'      with  d := ctor_i os  ==>  d := reuse c ctor_i os  in k'

A path of `k` without such an allocation drops `c` at its start, so that no drop lands behind a tail call.
`PerceusReuse` then makes `c` out of the cell of `p`. A join that allocates gets one more parameter for the cell;
a jump that has none to give passes `box(0)`, with which `reuse` allocates.

The moves above are a plan that nothing is proved about. `check` compares the code before and after, and `runDecl` keeps
the old code if it says no. That `check` suffices is `Proofs/Passes/DropTokenProofs.lean`.
-/

namespace LeanNative.Transform.DropToken
open LeanNative.IR LeanNative.IR.LNIR0

/-! ## The plan -/

mutual
/-- Every jump to `j` with `m` arguments passes `z` as one more. -/
def addArg (j : JoinPointId) (m : Nat) (z : VarId) : Code → Code
  | .letLit d t l k => .letLit d t l (addArg j m z k)
  | .letOp d t op args k => .letOp d t op args (addArg j m z k)
  | .alloc d t os ss k => .alloc d t os ss (addArg j m z k)
  | .reuse d s t os ss k => .reuse d s t os ss (addArg j m z k)
  | .rcInc x n k => .rcInc x n (addArg j m z k)
  | .rcDec x n k => .rcDec x n (addArg j m z k)
  | .call d t f args k => .call d t f args (addArg j m z k)
  | .cases x as df => .cases x (addArgAlts j m z as) (addArgOpt j m z df)
  | .jp i ps b k => .jp i ps (addArg j m z b) (addArg j m z k)
  | .jmp i args => .jmp i (if i == j && args.length == m then args ++ [z] else args)
  | .guard c f r => .guard c (addArg j m z f) (addArg j m z r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def addArgAlts (j : JoinPointId) (m : Nat) (z : VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (addArg j m z b) :: addArgAlts j m z as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (addArg j m z b) :: addArgAlts j m z as
def addArgOpt (j : JoinPointId) (m : Nat) (z : VarId) : Option Code → Option Code
  | none => none
  | some b => some (addArg j m z b)
end

mutual
/-- `code` with the waiting cell `c` given, on each path, to the first allocation of the old code with `n` object fields or to the first
    jump to one of `js`, joins that take a cell after so many arguments. `none` if no path has one. The state is the next
    free variable. -/
def take (z c : VarId) (n : Nat) (js : List (JoinPointId × Nat)) : Code → StateM Nat (Option Code)
  | .letLit d t l k => return (← take z c n js k).map (.letLit d t l)
  | .letOp d t op args k => return (← take z c n js k).map (.letOp d t op args)
  | .alloc d t os ss k => do
    if d < z && os.length == n && ss.isEmpty then return some (.reuse d c t os ss k)
    return (← take z c n js k).map (.alloc d t os ss)
  | .reuse d s t os ss k => return (← take z c n js k).map (.reuse d s t os ss)
  | .rcInc x m k => return (← take z c n js k).map (.rcInc x m)
  | .rcDec x m k => return (← take z c n js k).map (.rcDec x m)
  | .call d t f args k => return (← take z c n js k).map (.call d t f args)
  | .cases x as df => do
    let (as', a) ← takeAlts z c n js as
    let (df', b) ← takeOpt z c n js df
    return if a || b then some (.cases x as' df') else none
  | .jp j ps b k => do
    let q ← getModify (· + 1)
    match ← take z q n js b with
    | some b' => return (← take z c n ((j, ps.length) :: js) k).map fun k => .jp j (ps ++ [{ id := q, ty := .obj }]) b' (addArg j ps.length z k)
    | none => return (← take z c n js k).map (.jp j ps b)
  | .jmp j args => return if js.contains (j, args.length) then some (.jmp j (args ++ [c])) else none
  | .guard g f r => do
    match ← take z c n js f, ← take z c n js r with
    | none, none => return none
    | f', r' => return some (.guard g (f'.getD (.rcDec c 1 f)) (r'.getD (.rcDec c 1 r)))
  | .ret _ | .unreachable => return none
def takeAlts (z c : VarId) (n : Nat) (js : List (JoinPointId × Nat)) : List (Alt Code) → StateM Nat (List (Alt Code) × Bool)
  | [] => return ([], false)
  | .litAlt l b :: as => do
    let r ← take z c n js b
    let q ← takeAlts z c n js as
    return (.litAlt l (r.getD (.rcDec c 1 b)) :: q.1, r.isSome || q.2)
  | .ctorAlt t os ss b :: as => do
    let r ← take z c n js b
    let q ← takeAlts z c n js as
    return (.ctorAlt t os ss (r.getD (.rcDec c 1 b)) :: q.1, r.isSome || q.2)
def takeOpt (z c : VarId) (n : Nat) (js : List (JoinPointId × Nat)) : Option Code → StateM Nat (Option Code × Bool)
  | none => return (none, false)
  | some b => do
    let r ← take z c n js b
    return (some (r.getD (.rcDec c 1 b)), r.isSome)
end

/-- `t[0] := box(0); …; jmp j t`, with `n` fields. -/
def cleared? (j : JoinPointId) (n : Nat) : Code → Option Nat
  | .letLit _ _ _ k => cleared? j n k
  | .call _ _ "lean_native_rt_ctor_set" _ k => cleared? j (n + 1) k
  | .jmp j' _ => if j' == j then some n else none
  | _ => none

/-- The jumps that `ExpandDel` makes, and the number of object fields. -/
def token? (j : JoinPointId) : Code → Option Nat
  | .cases _ (.ctorAlt _ _ _ hot :: _) _ | .cases _ (.litAlt _ hot :: _) _ => cleared? j 0 hot
  | _ => none

/-- Drops worth moving: the variable, the object fields of its cell, and whether it is a waiting cell already. -/
abbrev Drops := List (VarId × Nat × Bool)

/-- The next free variable, and the drops found so far. -/
abbrev PlanM := StateM (Nat × Drops)

def fresh : PlanM VarId := modifyGet fun (nv, ds) => (nv, nv + 1, ds)

/-- `take` for the code after the drop `dec x`. -/
def give (z : VarId) (js : List (JoinPointId × Nat)) (x : VarId) (n : Nat) (waiting : Bool) (k : Code) : PlanM (Option Code) := do
  let c ← if waiting then pure x else fresh
  match (take z c n js k).run (← get).1 with
  | (none, _) => return none
  | (some k', nv) =>
    if waiting then
      modify fun (_, ds) => (nv, ds)
      return some k'
    modify fun (_, ds) => (nv, (c, n, true) :: ds)
    return some (.rcDec x 1 (.alloc c 0 (List.replicate n z) [] k'))

mutual
/-- Apply `give` at the drops of cells with `n` fields. The flag tells whether one moved. -/
def pass (z : VarId) (n : Nat) (j : JoinPointId × Nat) : Code → PlanM (Code × Bool)
  | .letLit d t l k => do let r ← pass z n j k; return (.letLit d t l r.1, r.2)
  | .letOp d t op args k => do let r ← pass z n j k; return (.letOp d t op args r.1, r.2)
  | .alloc d t os ss k => do let r ← pass z n j k; return (.alloc d t os ss r.1, r.2)
  | .reuse d s t os ss k => do let r ← pass z n j k; return (.reuse d s t os ss r.1, r.2)
  | .rcInc x m k => do let r ← pass z n j k; return (.rcInc x m r.1, r.2)
  | .rcDec x m k => do
    let r ← pass z n j k
    match (← get).2.find? (·.1 == x) with
    | some (_, n', w) =>
      if m == 1 && n' == n then
        match ← give z [j] x n w r.1 with
        | some k' => return (k', true)
        | none => return (.rcDec x m r.1, r.2)
      else return (.rcDec x m r.1, r.2)
    | none => return (.rcDec x m r.1, r.2)
  | .call d t f args k => do let r ← pass z n j k; return (.call d t f args r.1, r.2)
  | .cases x as df => do
    let r ← passAlts z n j as
    let q ← passOpt z n j df
    return (.cases x r.1 q.1, r.2 || q.2)
  | .jp i ps b k => do
    let r ← pass z n j b
    let q ← pass z n j k
    return (.jp i ps r.1 q.1, r.2 || q.2)
  | .jmp i args => return (.jmp i args, false)
  | .guard c f r => do
    let a ← pass z n j f
    let b ← pass z n j r
    return (.guard c a.1 b.1, a.2 || b.2)
  | .ret x => return (.ret x, false)
  | .unreachable => return (.unreachable, false)
def passAlts (z : VarId) (n : Nat) (j : JoinPointId × Nat) : List (Alt Code) → PlanM (List (Alt Code) × Bool)
  | [] => return ([], false)
  | .litAlt l b :: as => do
    let r ← pass z n j b
    let q ← passAlts z n j as
    return (.litAlt l r.1 :: q.1, r.2 || q.2)
  | .ctorAlt t os ss b :: as => do
    let r ← pass z n j b
    let q ← passAlts z n j as
    return (.ctorAlt t os ss r.1 :: q.1, r.2 || q.2)
def passOpt (z : VarId) (n : Nat) (j : JoinPointId × Nat) : Option Code → PlanM (Option Code × Bool)
  | none => return (none, false)
  | some b => do let r ← pass z n j b; return (some r.1, r.2)
end

/-- Up to `fuel` more parameters for the join `j`, for cells with `n` fields. -/
def feed (z : VarId) (j : JoinPointId) (n : Nat) : Nat → List Param → Code → Code → PlanM Code
  | 0, ps, b, k => return .jp j ps b k
  | fuel + 1, ps, b, k => do
    let old ← get
    let q ← fresh
    match (take z q n [] b).run (← get).1 with
    | (some b', nv) =>
      modify fun (_, ds) => (nv, (q, n, true) :: ds)
      let (k', moved) ← pass z n (j, ps.length) k
      if moved then feed z j n fuel (ps ++ [{ id := q, ty := .obj }]) b' (addArg j ps.length z k')
      else
        set old
        return .jp j ps b k
    | (none, _) => return .jp j ps b k

mutual
def plan (z : VarId) : Code → PlanM Code
  | .letLit d t l k => return .letLit d t l (← plan z k)
  | .letOp d t op args k => return .letOp d t op args (← plan z k)
  | .alloc d t os ss k => return .alloc d t os ss (← plan z k)
  | .reuse d s t os ss k => return .reuse d s t os ss (← plan z k)
  | .rcInc x n k => return .rcInc x n (← plan z k)
  | .rcDec x n k => return .rcDec x n (← plan z k)
  | .call d t f args k => return .call d t f args (← plan z k)
  | .cases x as df => return .cases x (← planAlts z as) (← planOpt z df)
  | .jp j ps b k => do
    let b ← plan z b
    let b ← match token? j k, ps, b with
      | some n, [p], .rcDec x 1 r =>
        if x == p.id && n != 0 then
          match ← give z [] x n false r with
          | some b' => pure b'
          | none =>
            modify fun (nv, ds) => (nv, (x, n, false) :: ds)
            pure b
        else pure b
      | _, _, _ => pure b
    let k ← plan z k
    let (nv, ds) ← get
    match (ds.map (·.2.1)).eraseDups.find? (fun n => ((take z 0 n [] b).run nv).1.isSome) with
    | some n => feed z j n 4 ps b k
    | none => return .jp j ps b k
  | .jmp j args => return .jmp j args
  | .guard c f r => return .guard c (← plan z f) (← plan z r)
  | .ret x => return .ret x
  | .unreachable => return .unreachable
def planAlts (z : VarId) : List (Alt Code) → PlanM (List (Alt Code))
  | [] => return []
  | .litAlt l b :: as => return .litAlt l (← plan z b) :: (← planAlts z as)
  | .ctorAlt t os ss b :: as => return .ctorAlt t os ss (← plan z b) :: (← planAlts z as)
def planOpt (z : VarId) : Option Code → PlanM (Option Code)
  | none => return none
  | some b => return some (← plan z b)
end

/-! ## The check -/

/-- Joins in scope, with the number of parameters added. -/
abbrev Joins := List (JoinPointId × Nat)

/-- The jump gives away the waiting cells `ws`, each once, and `box(0)` in the other new places. -/
def gives (zs ws ts : List VarId) : Bool :=
  let cs := ts.filter fun t => !zs.contains t
  cs.length == ws.length && ws.all cs.contains && cs.all ws.contains && decide cs.Nodup

mutual
/-- `new` does what `old` does. Variables from `nv` on are new: `zs` hold `box(0)`, and `ws` hold a cell without references
    to the heap that nothing else points to, or `box(0)`. Each of `ws` has to be dropped, reused or passed on. -/
def check (nv : Nat) (zs ws : List VarId) (js : Joins) (old : Code) : Code → Bool
  | .letLit d t l k =>
    if nv ≤ d then
      (match l with | .imm 0 => true | _ => false) && !ws.contains d && check nv (d :: zs) ws js old k
    else match old with
      | .letLit d' t' l' k' => d == d' && t == t' && l == l' && check nv zs ws js k' k
      | _ => false
  | .letOp d t op args k =>
    match old with
    | .letOp d' t' op' args' k' =>
      decide (d < nv) && d == d' && t == t' && op == op' && args == args' && args.all (· < nv) && check nv zs ws js k' k
    | _ => false
  | .alloc d t os ss k =>
    if nv ≤ d then
      ss.isEmpty && os.all zs.contains && !zs.contains d && !ws.contains d && check nv zs (d :: ws) js old k
    else match old with
      | .alloc d' t' os' ss' k' =>
        d == d' && t == t' && os == os' && ss == ss' && os.all (· < nv) && ss.all (·.1 < nv) && check nv zs ws js k' k
      | _ => false
  | .reuse d s t os ss k =>
    if nv ≤ s then
      match old with
      | .alloc d' t' os' ss' k' =>
        decide (d < nv) && d == d' && t == t' && os == os' && ss == ss' && os.all (· < nv) && ss.all (·.1 < nv) &&
          ws.contains s && check nv zs (ws.erase s) js k' k
      | _ => false
    else match old with
      | .reuse d' s' t' os' ss' k' =>
        decide (d < nv) && d == d' && s == s' && t == t' && os == os' && ss == ss' && os.all (· < nv) &&
          ss.all (·.1 < nv) && check nv zs ws js k' k
      | _ => false
  | .rcInc x n k =>
    match old with
    | .rcInc x' n' k' => decide (x < nv) && x == x' && n == n' && check nv zs ws js k' k
    | _ => false
  | .rcDec x n k =>
    if nv ≤ x then n == 1 && ws.contains x && check nv zs (ws.erase x) js old k
    else match old with
      | .rcDec x' n' k' => x == x' && n == n' && check nv zs ws js k' k
      | _ => false
  | .call d t f args k =>
    match old with
    | .call d' t' f' args' k' =>
      decide (d < nv) && d == d' && t == t' && f == f' && args == args' && args.all (· < nv) && check nv zs ws js k' k
    | _ => false
  | .cases x as df =>
    match old with
    | .cases x' as' df' => decide (x < nv) && x == x' && checkAlts nv zs ws js as' as && checkOpt nv zs ws js df' df
    | _ => false
  | .jp j ps b k =>
    match old with
    | .jp j' ps' b' k' =>
      let qs := (ps.drop ps'.length).map (·.id)
      let js := (j, qs.length) :: js.filter (·.1 != j)
      j == j' && ps.take ps'.length == ps' && ps'.all (·.id < nv) && qs.all (nv ≤ ·) && qs.all (!zs.contains ·) &&
        decide qs.Nodup && check nv zs qs js b' b && check nv zs ws js k' k
    | _ => false
  | .jmp j args =>
    match old, js.find? (·.1 == j) with
    | .jmp j' args', some (_, m) =>
      let ts := args.drop args'.length
      j == j' && args.take args'.length == args' && args'.all (· < nv) && ts.length == m && gives zs ws ts
    | _, _ => false
  | .guard c f r =>
    match old with
    | .guard c' f' r' => c == c' && c.readVars.all (· < nv) && check nv zs ws js f' f && check nv zs ws js r' r
    | _ => false
  | .ret x =>
    match old with
    | .ret x' => decide (x < nv) && x == x' && ws.isEmpty
    | _ => false
  | .unreachable =>
    match old with
    | .unreachable => true
    | _ => false
def checkAlts (nv : Nat) (zs ws : List VarId) (js : Joins) (old : List (Alt Code)) : List (Alt Code) → Bool
  | [] => old.isEmpty
  | .litAlt l b :: as =>
    match old with
    | .litAlt l' b' :: as' => l == l' && check nv zs ws js b' b && checkAlts nv zs ws js as' as
    | _ => false
  | .ctorAlt t os ss b :: as =>
    match old with
    | .ctorAlt t' os' ss' b' :: as' =>
      t == t' && os == os' && ss == ss' && os.all (· < nv) && ss.all (·.1 < nv) && check nv zs ws js b' b &&
        checkAlts nv zs ws js as' as
    | _ => false
def checkOpt (nv : Nat) (zs ws : List VarId) (js : Joins) (old : Option Code) : Option Code → Bool
  | none => old.isNone
  | some b =>
    match old with
    | some b' => check nv zs ws js b' b
    | none => false
end

/-- Plan, then check. `z` is the first new variable. A declaration without a drop to move stays as it is. -/
def runDecl (d : Decl) : Decl :=
  let nv := d.maxVar + 1
  let (body, _, ds) := (plan nv d.body).run (nv + 1, [])
  if ds.isEmpty then d else
    let body := .letLit nv .obj (.imm 0) body
    if d.params.all (·.id < nv) && check nv [] [] [] d.body body then { d with body } else d

def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.DropToken
