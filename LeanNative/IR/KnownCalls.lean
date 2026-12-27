import LeanNative.Analysis.ObjTypes

/-!
# Which declarations may be compiled (`LeanNative.IR.KnownCalls`)

The mark `unsafe` says nothing about the code: a safe declaration can run an unsafe body through `implemented_by`.
So the ingest does not ask for the mark. It asks what the passes need: `ObjTypes.check` accepts the body, which
includes that every callee has a known signature. The address of an object (`lean_ptr_addr`) has none, so code that
looks at one stays with C. `Proofs/Passes/KnownCallsProofs.lean` proves what a module that passes may call.
-/

namespace LeanNative.IR.KnownCalls
open LeanNative.IR.LNIR0 LeanNative.Analysis

def declOk (m : Module) (d : Decl) : Bool :=
  ObjTypes.check (ObjTypes.sigOf m) (d.retTy == .obj) [] (ObjTypes.objParams d.params) d.body

/-- Drop declarations until all that are left pass. Dropping one may take the signature from another. -/
def keep : Nat → Module → Module
  | 0, m => { m with decls := [] }
  | fuel + 1, m =>
    if ObjTypes.typed m then m else keep fuel { m with decls := m.decls.filter (declOk m) }

/-- The declarations that stay, and the names of the others. -/
def split (m : Module) : Module × List String :=
  let r := keep (m.decls.length + 1) m
  (r, (m.decls.map (·.name)).filter fun n => !r.decls.any (·.name == n))

end LeanNative.IR.KnownCalls
