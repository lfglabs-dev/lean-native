import LeanNative.IR.LNIR0

/-!
# Hand a cleared cell to the next allocation (`LeanNative.Transform.DropToken`)

`ExpandDel` turns `del t; k` into a join that drops either a cell whose object fields are all `box(0)`, or `box(0)`:

    jp j p := (dec p; k);  if isShared = 0 then (t[0] := box(0); ...; jmp j t) else jmp j box(0)

The drop frees at most that one cell, so it can wait: on each path of `k` it moves to the first allocation with
as many object fields, which becomes `reuse p`. A path without such an allocation keeps the drop at its start, so
that no drop lands behind a tail call. `reuse` tests count and size at run time.

A join `i` that allocates but lies outside gets one more parameter for the cell. A jump with a pending drop passes
its cell there in place of the drop, and every other jump passes `box(0)`, with which `reuse` allocates:

    dec p; jmp i xs     ==>   jmp i (xs, p)
    jp i ps := b        ==>   jp i (ps, q) := b with the drop of q moved as above
-/

namespace LeanNative.Transform.DropToken
open LeanNative.IR LeanNative.IR.LNIR0

mutual
def jumps (js : List JoinPointId) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => jumps js k
  | .cases _ as df => jumpsAlts js as || jumpsOpt js df
  | .jp _ _ b k => jumps js b || jumps js k
  | .jmp j _ => js.contains j
  | .guard _ f r => jumps js f || jumps js r
  | .ret _ | .unreachable => false
def jumpsAlts (js : List JoinPointId) : List (Alt Code) → Bool
  | [] => false
  | .litAlt _ b :: as | .ctorAlt _ _ _ b :: as => jumps js b || jumpsAlts js as
def jumpsOpt (js : List JoinPointId) : Option Code → Bool
  | none => false
  | some b => jumps js b
end

mutual
/-- `code` with the drop of `p` moved to an allocation with `n` object fields on each path, or `none` if no path
    has one. `js` are the joins whose bodies already take `p`. -/
def take (p : VarId) (n : Nat) (js : List JoinPointId) : Code → Option Code
  | .letLit d t l k => (take p n js k).map (.letLit d t l)
  | .letOp d t op args k => (take p n js k).map (.letOp d t op args)
  | .alloc d t os ss k =>
    if os.length == n && ss.isEmpty && !jumps js k then some (.reuse d p t os ss k)
    else (take p n js k).map (.alloc d t os ss)
  | .reuse d s t os ss k => (take p n js k).map (.reuse d s t os ss)
  | .rcInc x c k => (take p n js k).map (.rcInc x c)
  | .rcDec x c k => (take p n js k).map (.rcDec x c)
  | .call d t f args k => (take p n js k).map (.call d t f args)
  | .cases x as df =>
    match takeAlts p n js as, takeOpt p n js df with
    | (_, false), (_, false) => none
    | (as', _), (df', _) => some (.cases x as' df')
  | .jp j ps b k =>
    match take p n js b with
    | some b' => (take p n (j :: js) k).map (.jp j ps b')
    | none => (take p n js k).map (.jp j ps b)
  | .jmp j args => if js.contains j then some (.jmp j args) else none
  | .guard c f r =>
    match take p n js f, take p n js r with
    | none, none => none
    | f', r' => some (.guard c (f'.getD (.rcDec p 1 f)) (r'.getD (.rcDec p 1 r)))
  | .ret _ | .unreachable => none
def takeAlts (p : VarId) (n : Nat) (js : List JoinPointId) : List (Alt Code) → List (Alt Code) × Bool
  | [] => ([], false)
  | .litAlt l b :: as =>
    let r := take p n js b
    let q := takeAlts p n js as
    (.litAlt l (r.getD (.rcDec p 1 b)) :: q.1, r.isSome || q.2)
  | .ctorAlt t os ss b :: as =>
    let r := take p n js b
    let q := takeAlts p n js as
    (.ctorAlt t os ss (r.getD (.rcDec p 1 b)) :: q.1, r.isSome || q.2)
def takeOpt (p : VarId) (n : Nat) (js : List JoinPointId) : Option Code → Option Code × Bool
  | none => (none, false)
  | some b => let r := take p n js b; (some (r.getD (.rcDec p 1 b)), r.isSome)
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

/-! ## Through an outer join -/

mutual
/-- Every jump to `j` passes `z` as one more argument. -/
def addArg (j : JoinPointId) (z : VarId) : Code → Code
  | .letLit d t l k => .letLit d t l (addArg j z k)
  | .letOp d t op args k => .letOp d t op args (addArg j z k)
  | .alloc d t os ss k => .alloc d t os ss (addArg j z k)
  | .reuse d s t os ss k => .reuse d s t os ss (addArg j z k)
  | .rcInc x n k => .rcInc x n (addArg j z k)
  | .rcDec x n k => .rcDec x n (addArg j z k)
  | .call d t f args k => .call d t f args (addArg j z k)
  | .cases x as df => .cases x (addArgAlts j z as) (addArgOpt j z df)
  | .jp i ps b k => .jp i ps (addArg j z b) (addArg j z k)
  | .jmp i args => .jmp i (if i == j then args ++ [z] else args)
  | .guard c f r => .guard c (addArg j z f) (addArg j z r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def addArgAlts (j : JoinPointId) (z : VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (addArg j z b) :: addArgAlts j z as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (addArg j z b) :: addArgAlts j z as
def addArgOpt (j : JoinPointId) (z : VarId) : Option Code → Option Code
  | none => none
  | some b => some (addArg j z b)
end

mutual
/-- `code` with the drop of `p` moved to the jumps to `j` that still pass `z` last, or `none` if there is none.
    `js` as in `take`. -/
def pass (p : VarId) (j : JoinPointId) (z : VarId) (js : List JoinPointId) : Code → Option Code
  | .letLit d t l k => (pass p j z js k).map (.letLit d t l)
  | .letOp d t op args k => (pass p j z js k).map (.letOp d t op args)
  | .alloc d t os ss k => (pass p j z js k).map (.alloc d t os ss)
  | .reuse d s t os ss k => (pass p j z js k).map (.reuse d s t os ss)
  | .rcInc x c k => (pass p j z js k).map (.rcInc x c)
  | .rcDec x c k => (pass p j z js k).map (.rcDec x c)
  | .call d t f args k => (pass p j z js k).map (.call d t f args)
  | .cases x as df =>
    match passAlts p j z js as, passOpt p j z js df with
    | (_, false), (_, false) => none
    | (as', _), (df', _) => some (.cases x as' df')
  | .jp i ps b k =>
    match pass p j z js b with
    | some b' => (pass p j z (i :: js) k).map (.jp i ps b')
    | none => (pass p j z js k).map (.jp i ps b)
  | .jmp i args =>
    if i == j && args.getLast? == some z then some (.jmp i (args.dropLast ++ [p]))
    else if js.contains i then some (.jmp i args) else none
  | .guard c f r =>
    match pass p j z js f, pass p j z js r with
    | none, none => none
    | f', r' => some (.guard c (f'.getD (.rcDec p 1 f)) (r'.getD (.rcDec p 1 r)))
  | .ret _ | .unreachable => none
def passAlts (p : VarId) (j : JoinPointId) (z : VarId) (js : List JoinPointId) :
    List (Alt Code) → List (Alt Code) × Bool
  | [] => ([], false)
  | .litAlt l b :: as =>
    let r := pass p j z js b
    let q := passAlts p j z js as
    (.litAlt l (r.getD (.rcDec p 1 b)) :: q.1, r.isSome || q.2)
  | .ctorAlt t os ss b :: as =>
    let r := pass p j z js b
    let q := passAlts p j z js as
    (.ctorAlt t os ss (r.getD (.rcDec p 1 b)) :: q.1, r.isSome || q.2)
def passOpt (p : VarId) (j : JoinPointId) (z : VarId) (js : List JoinPointId) : Option Code → Option Code × Bool
  | none => (none, false)
  | some b => let r := pass p j z js b; (some (r.getD (.rcDec p 1 b)), r.isSome)
end

/-- The cells known to be cleared, with their number of object fields. -/
abbrev Tokens := List (VarId × Nat)

mutual
/-- Apply `pass` at the drops of the tokens `ts` with `n` fields. The flag tells whether one moved. -/
def passAll (ts : Tokens) (n : Nat) (j : JoinPointId) (z : VarId) : Code → Code × Bool
  | .letLit d t l k => let r := passAll ts n j z k; (.letLit d t l r.1, r.2)
  | .letOp d t op args k => let r := passAll ts n j z k; (.letOp d t op args r.1, r.2)
  | .alloc d t os ss k => let r := passAll ts n j z k; (.alloc d t os ss r.1, r.2)
  | .reuse d s t os ss k => let r := passAll ts n j z k; (.reuse d s t os ss r.1, r.2)
  | .rcInc x c k => let r := passAll ts n j z k; (.rcInc x c r.1, r.2)
  | .rcDec x c k =>
    let r := passAll ts n j z k
    if c == 1 && ts.contains (x, n) then
      match pass x j z [] r.1 with
      | some k' => (k', true)
      | none => (.rcDec x c r.1, r.2)
    else (.rcDec x c r.1, r.2)
  | .call d t f args k => let r := passAll ts n j z k; (.call d t f args r.1, r.2)
  | .cases x as df =>
    let r := passAllAlts ts n j z as
    let q := passAllOpt ts n j z df
    (.cases x r.1 q.1, r.2 || q.2)
  | .jp i ps b k =>
    let r := passAll ts n j z b
    let q := passAll ts n j z k
    (.jp i ps r.1 q.1, r.2 || q.2)
  | .jmp i args => (.jmp i args, false)
  | .guard c f r =>
    let a := passAll ts n j z f
    let b := passAll ts n j z r
    (.guard c a.1 b.1, a.2 || b.2)
  | .ret x => (.ret x, false)
  | .unreachable => (.unreachable, false)
def passAllAlts (ts : Tokens) (n : Nat) (j : JoinPointId) (z : VarId) : List (Alt Code) → List (Alt Code) × Bool
  | [] => ([], false)
  | .litAlt l b :: as =>
    let r := passAll ts n j z b
    let q := passAllAlts ts n j z as
    (.litAlt l r.1 :: q.1, r.2 || q.2)
  | .ctorAlt t os ss b :: as =>
    let r := passAll ts n j z b
    let q := passAllAlts ts n j z as
    (.ctorAlt t os ss r.1 :: q.1, r.2 || q.2)
def passAllOpt (ts : Tokens) (n : Nat) (j : JoinPointId) (z : VarId) : Option Code → Option Code × Bool
  | none => (none, false)
  | some b => let r := passAll ts n j z b; (some r.1, r.2)
end

/-- Up to `fuel` more parameters for the join `j`, for tokens with `n` fields. `wrap` binds the `box(0)`s. -/
def feed (j : JoinPointId) (n : Nat) : Nat → List Param → Code → Code → (Nat × Tokens) → Code × Nat × Tokens
  | 0, ps, b, k, s => (.jp j ps b k, s)
  | fuel + 1, ps, b, k, (nv, ts) =>
    let z := nv
    let q := nv + 1
    match take q n [] b, passAll ts n j z (addArg j z k) with
    | some b', (k', true) =>
      let r := feed j n fuel (ps ++ [{ id := q, ty := .obj }]) b' k' (nv + 2, (q, n) :: ts)
      (.letLit z .obj (.imm 0) r.1, r.2)
    | _, _ => (.jp j ps b k, nv, ts)

mutual
def code : Code → StateM (Nat × Tokens) Code
  | .letLit d t l k => return .letLit d t l (← code k)
  | .letOp d t op args k => return .letOp d t op args (← code k)
  | .alloc d t os ss k => return .alloc d t os ss (← code k)
  | .reuse d s t os ss k => return .reuse d s t os ss (← code k)
  | .rcInc x n k => return .rcInc x n (← code k)
  | .rcDec x n k => return .rcDec x n (← code k)
  | .call d t f args k => return .call d t f args (← code k)
  | .cases x as df => return .cases x (← codeAlts as) (← codeOpt df)
  | .jp j ps b k => do
    let b ← code b
    let b ← match token? j k, ps, b with
      | some n, [p], .rcDec x 1 r =>
        if x == p.id && n != 0 then
          modify fun (nv, ts) => (nv, (x, n) :: ts)
          pure ((take x n [] r).getD b)
        else pure b
      | _, _, _ => pure b
    let k ← code k
    let ts := (← get).2
    match (ts.map Prod.snd).eraseDups.find? (fun n => (take 0 n [] b).isSome) with
    | some n => modifyGet (feed j n 4 ps b k)
    | none => return .jp j ps b k
  | .jmp j args => return .jmp j args
  | .guard c f r => return .guard c (← code f) (← code r)
  | .ret x => return .ret x
  | .unreachable => return .unreachable
def codeAlts : List (Alt Code) → StateM (Nat × Tokens) (List (Alt Code))
  | [] => return []
  | .litAlt l b :: as => return .litAlt l (← code b) :: (← codeAlts as)
  | .ctorAlt t os ss b :: as => return .ctorAlt t os ss (← code b) :: (← codeAlts as)
def codeOpt : Option Code → StateM (Nat × Tokens) (Option Code)
  | none => return none
  | some b => return some (← code b)
end

def runDecl (d : Decl) : Decl := { d with body := (code d.body).run' (d.maxVar + 1, []) }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.DropToken
