import LeanNative.IR.LNIR0

/-!
# The last alternative is the default (`LeanNative.Transform.CloseCases`)

A `cases` without a default is undefined for a value that no alternative names, and LLVM gets `unreachable` there. An
`unsafeCast` can make such a value: `7` read as an enumeration of three. Stock C gives a definite answer, since it
prints the last alternative as `default:`. This pass does the same, so both compilers give the same one.
Where the `cases` is defined nothing changes (`Proofs/Passes/CloseCasesProofs.lean`).
-/

namespace LeanNative.Transform.CloseCases
open LeanNative.IR LeanNative.IR.LNIR0

/-- Take the last alternative off as the default, if it binds no fields. -/
def close : List (Alt Code) → List (Alt Code) × Option Code
  | [] => ([], none)
  | [.litAlt _ b] | [.ctorAlt _ [] [] b] => ([], some b)
  | a :: as => let r := close as; (a :: r.1, r.2)

mutual
def code : Code → Code
  | .letLit d t l k => .letLit d t l (code k)
  | .letOp d t op args k => .letOp d t op args (code k)
  | .alloc d t os ss k => .alloc d t os ss (code k)
  | .reuse d s t os ss k => .reuse d s t os ss (code k)
  | .rcInc x n k => .rcInc x n (code k)
  | .rcDec x n k => .rcDec x n (code k)
  | .call d t f args k => .call d t f args (code k)
  | .cases x as none => let r := close (codeAlts as); .cases x r.1 r.2
  | .cases x as (some b) => .cases x (codeAlts as) (some (code b))
  | .jp j ps b k => .jp j ps (code b) (code k)
  | .jmp j args => .jmp j args
  | .guard c f r => .guard c (code f) (code r)
  | .ret x => .ret x
  | .unreachable => .unreachable
def codeAlts : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (code b) :: codeAlts as
  | .ctorAlt t os ss b :: as => .ctorAlt t os ss (code b) :: codeAlts as
end

def runDecl (d : Decl) : Decl := { d with body := code d.body }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.CloseCases
