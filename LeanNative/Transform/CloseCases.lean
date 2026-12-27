import LeanNative.IR.LNIR0

/-!
# The last alternative is the default (`LeanNative.Transform.CloseCases`)

A `cases` without a default is undefined for a value that no alternative names, and LLVM gets `unreachable` there. An
`unsafeCast` can make such a value: `7` read as an enumeration of three. Stock C gives a definite answer, since it
prints the last alternative as `default:`. This pass does the same, so both compilers give the same one.
A comparison gives `0` or `1`, so a `cases` that names both is total already. It stays as it is, and LLVM keeps the fact.
Where the `cases` is defined nothing changes (`Proofs/Passes/CloseCasesProofs.lean`).
-/

namespace LeanNative.Transform.CloseCases
open LeanNative.IR LeanNative.IR.LNIR0

/-- Take the last alternative off as the default, if it binds no fields. -/
def close : List (Alt Code) → List (Alt Code) × Option Code
  | [] => ([], none)
  | [.litAlt _ b] | [.ctorAlt _ [] [] b] => ([], some b)
  | a :: as => let r := close as; (a :: r.1, r.2)

def isCmp : PrimOp → Bool
  | .eq _ | .ne _ | .ult _ | .ule _ | .slt _ | .sle _ | .isShared => true
  | _ => false

mutual
/-- Every variable that the code binds, and whether a comparison gives its value. -/
def binds : Code → List (VarId × Bool)
  | .letLit d _ _ k | .alloc d _ _ _ k | .reuse d _ _ _ _ k | .call d _ _ _ k => (d, false) :: binds k
  | .letOp d _ op _ k => (d, isCmp op) :: binds k
  | .rcInc _ _ k | .rcDec _ _ k => binds k
  | .cases _ as none => bindsAlts as
  | .cases _ as (some b) => bindsAlts as ++ binds b
  | .jp _ ps b k => ps.map (·.id, false) ++ binds b ++ binds k
  | .guard _ f r => binds f ++ binds r
  | .jmp _ _ | .ret _ | .unreachable => []
def bindsAlts : List (Alt Code) → List (VarId × Bool)
  | [] => []
  | .litAlt _ b :: as => binds b ++ bindsAlts as
  | .ctorAlt _ os ss b :: as => os.map (·, false) ++ ss.map (·.1, false) ++ binds b ++ bindsAlts as
end

/-- `x` is bound, and by comparisons only. -/
def isBool (bs : List (VarId × Bool)) (x : VarId) : Bool :=
  bs.any (·.1 == x) && bs.all fun b => b.1 != x || b.2

/-- The alternatives are `0` and `1`. -/
def both : List (Alt Code) → Bool
  | [.litAlt (.word _ a) _, .litAlt (.word _ b) _] => a.toNat + b.toNat == 1
  | _ => false

mutual
def code (B : VarId → Bool) : Code → Code
  | .letLit d t l k => .letLit d t l (code B k)
  | .letOp d t op args k => .letOp d t op args (code B k)
  | .alloc d t os ss k => .alloc d t os ss (code B k)
  | .reuse d s t os ss k => .reuse d s t os ss (code B k)
  | .rcInc x n k => .rcInc x n (code B k)
  | .rcDec x n k => .rcDec x n (code B k)
  | .call d t f args k => .call d t f args (code B k)
  | .cases x as none =>
    if B x && both as then .cases x (codeAlts B as) none
    else let r := close (codeAlts B as); .cases x r.1 r.2
  | .cases x as (some b) => .cases x (codeAlts B as) (some (code B b))
  | .jp j ps b k => .jp j ps (code B b) (code B k)
  | .jmp j args => .jmp j args
  | .guard c f r => .guard c (code B f) (code B r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def codeAlts (B : VarId → Bool) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (code B b) :: codeAlts B as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (code B b) :: codeAlts B as
end

def runDecl (d : Decl) : Decl := { d with body := code (isBool (d.params.map (·.id, false) ++ binds d.body)) d.body }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.CloseCases
