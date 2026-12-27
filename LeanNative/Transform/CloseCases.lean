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

/-- The result is `0` or `1`: a comparison, or one widened from `i1`. -/
def isCmp : PrimOp → Bool
  | .eq _ | .ne _ | .ult _ | .ule _ | .slt _ | .sle _ | .isShared | .zext .i1 _ => true
  | _ => false

def without (B : List VarId) (ds : List VarId) : List VarId := B.filter fun x => !ds.contains x

/-- The alternatives are `0` and `1`. -/
def both : List (Alt Code) → Bool
  | [.litAlt (.word _ a) _, .litAlt (.word _ b) _] => a.toNat + b.toNat == 1
  | _ => false

mutual
/-- `B` are the variables in scope that a comparison gave its value. -/
def code (B : List VarId) : Code → Code
  | .letLit d t l k => .letLit d t l (code (without B [d]) k)
  | .letOp d t op args k => .letOp d t op args (code (if isCmp op then d :: B else without B [d]) k)
  | .alloc d t os ss k => .alloc d t os ss (code (without B [d]) k)
  | .reuse d s t os ss k => .reuse d s t os ss (code (without B [d]) k)
  | .rcInc x n k => .rcInc x n (code B k)
  | .rcDec x n k => .rcDec x n (code B k)
  | .call d t f args k => .call d t f args (code (without B [d]) k)
  | .cases x as none =>
    if B.contains x && both as then .cases x (codeAlts B as) none
    else let r := close (codeAlts B as); .cases x r.1 r.2
  | .cases x as (some b) => .cases x (codeAlts B as) (some (code B b))
  | .jp j ps b k => .jp j ps (code (without B (ps.map (·.id))) b) (code B k)
  | .jmp j args => .jmp j args
  | .guard c f r => .guard c (code B f) (code B r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def codeAlts (B : List VarId) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (code B b) :: codeAlts B as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (code (without B (os ++ ss.map (·.1))) b) :: codeAlts B as
end

def runDecl (d : Decl) : Decl := { d with body := code [] d.body }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.CloseCases
