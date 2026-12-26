import LeanNative.IR.LNIR0

/-!
# The Scan of the Eligibility Tests (`LeanNative.Transform.Eligible.Scan`)

A pass rewrites only at certain shapes. An eligibility test looks for such a shape anywhere in a body; the files
beside this one prove for each pass that a body without one comes back unchanged.
-/

namespace LeanNative.Transform.Eligible
open LeanNative.IR LeanNative.IR.LNIR0

mutual
/-- `p` holds at some node of the code. -/
def hit (p : Code → Bool) (c : Code) : Bool :=
  p c || match c with
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => hit p k
  | .cases _ as df => hitAlts p as || hitOpt p df
  | .jp _ _ a b | .guard _ a b => hit p a || hit p b
  | .jmp .. | .ret _ | .unreachable => false
def hitAlt (p : Code → Bool) : Alt Code → Bool
  | .ctorAlt _ _ _ b | .litAlt _ b => hit p b
def hitAlts (p : Code → Bool) : List (Alt Code) → Bool
  | [] => false
  | a :: as => hitAlt p a || hitAlts p as
def hitOpt (p : Code → Bool) : Option Code → Bool
  | none => false
  | some b => hit p b
end

end LeanNative.Transform.Eligible
