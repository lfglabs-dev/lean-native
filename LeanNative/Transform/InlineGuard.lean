import LeanNative.Transform.InlineCases
import LeanNative.Transform.CopyForward

/-!
# `InlineCases` behind a check of its own result (`LeanNative.Transform.InlineGuard`)

`InlineCases` binds the arguments of an inlined call by `copy`, and `CopyForward`, the next stage, deletes
these copies. The two stages together keep the meaning of every module that passes `inlineForwardOK`
(`Proofs.Passes.InlineForward`), and there are modules outside the check whose meaning they change
(`Proofs.Passes.InlineUpReject`). The first pipeline stage is therefore `InlineGuard.runModule`: it inlines
once, checks the result, and returns the input unchanged when the check fails.
-/

namespace LeanNative.Transform.InlineGuard

open LeanNative.IR.LNIR0
open LeanNative.Transform.InlineCases (inlineCode foldCasesCode)

mutual
def reuseFreeAlt : Alt Code → Bool
  | .ctorAlt _ _ _ b => reuseFreeCode b
  | .litAlt _ b => reuseFreeCode b

def reuseFreeAltList : List (Alt Code) → Bool
  | [] => true
  | a :: r => reuseFreeAlt a && reuseFreeAltList r

def reuseFreeOpt : Option Code → Bool
  | none => true
  | some c => reuseFreeCode c

/-- No `reuse` anywhere in the code (`rcDec` and `rcInc` are allowed). -/
def reuseFreeCode : Code → Bool
  | .letLit _ _ _ k => reuseFreeCode k
  | .letOp _ _ _ _ k => reuseFreeCode k
  | .alloc _ _ _ _ k => reuseFreeCode k
  | .reuse .. => false
  | .rcInc _ _ k => reuseFreeCode k
  | .rcDec _ _ k => reuseFreeCode k
  | .call _ _ _ _ k => reuseFreeCode k
  | .cases _ alts d => reuseFreeAltList alts && reuseFreeOpt d
  | .jp _ _ b k => reuseFreeCode b && reuseFreeCode k
  | .jmp _ _ => true
  | .guard _ f r => reuseFreeCode f && reuseFreeCode r
  | .ret _ => true
  | .unreachable => true
end

mutual
/-- No `copy` occurs in the code. -/
def noCopy : Code → Bool
  | .letOp _ _ op _ k => op != .copy && noCopy k
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => noCopy k
  | .cases _ alts d => noCopyAlts alts && noCopyOpt d
  | .jp _ _ b k => noCopy b && noCopy k
  | .guard _ f r => noCopy f && noCopy r
  | .jmp _ _ | .ret _ | .unreachable => true

def noCopyAlts : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ _ _ b :: rest => noCopy b && noCopyAlts rest
  | .litAlt _ b :: rest => noCopy b && noCopyAlts rest

def noCopyOpt : Option Code → Bool
  | none => true
  | some d => noCopy d
end

/-- The inlining half of `InlineCases.runDecl`. -/
def inlineDecl (allDecls : List Decl) (d : Decl) : Decl :=
  { d with body := (inlineCode 3 (allDecls.filter (fun c => c.name != d.name && !c.recursive))
      (d.maxVar + 1) (d.body.maxJp + 1) d.body).1 }

def inlineModule (m : Module) : Module := { m with decls := m.decls.map (inlineDecl m.decls) }

/-- The folding half of `InlineCases.runDecl`. -/
def foldDecl (d : Decl) : Decl := { d with body := foldCasesCode [] d.body }

def foldModule (m : Module) : Module := { m with decls := m.decls.map foldDecl }

/-- The check, on a module, its `inlineModule` and the `foldModule` of that: distinct declaration names,
    no `reuse` after inlining, and no `copy` left by `CopyForward`. -/
def accepts (m inlined folded : Module) : Bool :=
  decide (m.decls.map (·.name)).Nodup && inlined.decls.all (reuseFreeCode ·.body) &&
    (CopyForward.runModule folded).decls.all (noCopy ·.body)

/-- The two stages `InlineCases` and `CopyForward` may run on `m`. -/
def inlineForwardOK (m : Module) : Bool := accepts m (inlineModule m) (foldModule (inlineModule m))

/-- `InlineCases.runModule m` if `inlineForwardOK m`, else `m` (`InlineForward.guard_eq`). -/
def runModule (m : Module) : Module :=
  let inlined := inlineModule m
  let folded := foldModule inlined
  { m with decls := if accepts m inlined folded then folded.decls else m.decls }

end LeanNative.Transform.InlineGuard
