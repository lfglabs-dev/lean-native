import LeanNative.IR.LNIR0

/-!
# Hand a cleared cell to the next allocation (`LeanNative.Transform.DropToken`)

`ExpandDel` turns `del t; k` into a join that drops either a cell whose object fields are all `box(0)`, or `box(0)`:

    jp j p := (dec p; k);  if isShared = 0 then (t[0] := box(0); ...; jmp j t) else jmp j box(0)

The drop frees at most that one cell, so it can wait: on each path of `k` it moves to the first allocation with
as many object fields, which becomes `reuse p`. A path without such an allocation keeps the drop at its start, so
that no drop lands behind a tail call. `reuse` tests count and size at run time.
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

mutual
def code : Code → Code
  | .letLit d t l k => .letLit d t l (code k)
  | .letOp d t op args k => .letOp d t op args (code k)
  | .alloc d t os ss k => .alloc d t os ss (code k)
  | .reuse d s t os ss k => .reuse d s t os ss (code k)
  | .rcInc x n k => .rcInc x n (code k)
  | .rcDec x n k => .rcDec x n (code k)
  | .call d t f args k => .call d t f args (code k)
  | .cases x as df => .cases x (codeAlts as) (codeOpt df)
  | .jp j ps b k =>
    let b' := code b
    let b' := match token? j k, ps, b' with
      | some n, [p], .rcDec x 1 r => if x == p.id && n != 0 then (take x n [] r).getD b' else b'
      | _, _, _ => b'
    .jp j ps b' (code k)
  | .jmp j args => .jmp j args
  | .guard c f r => .guard c (code f) (code r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def codeAlts : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (code b) :: codeAlts as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (code b) :: codeAlts as
def codeOpt : Option Code → Option Code
  | none => none
  | some b => some (code b)
end

def runDecl (d : Decl) : Decl := { d with body := code d.body }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.DropToken
