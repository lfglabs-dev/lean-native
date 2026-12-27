import LeanNative.Proofs.Passes.FoldScalarInitProofs
import LeanNative.Proofs.Passes.ThreadCaseProofs
import LeanNative.Proofs.Passes.UnboxPass

/-!
# Join arguments become fields (`LeanNative.Proofs.Passes.ScalarJoinArgsProofs`)

`factorModule` sinks the constructor of every arm into the join body (`ThreadCaseProofs`, `JoinSinkProofs`) and
folds the initializers that this exposes (`FoldScalarInitProofs`). `runModule` adds the pass that
deletes the constructor.
-/

namespace LeanNative.Proofs.Passes.ScalarJoinArgsProofs
open LeanNative.IR LeanNative.Semantics LeanNative.Transform.ScalarJoinArgs
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ScalarSetter

variable {ext : ExtOracle}

theorem factor_passSound (law : SetterSpec ext) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) factorModule := fun m _ =>
  ⟨trivial, (ThreadCaseProofs.rounds_refine Adm rounds m).trans
    (FoldScalarInitProofs.foldScalarInit_passSound law Adm _ trivial).2⟩

/-- The factorization preserves the exact heap. Only the subsequent verified
unboxing needs normalization and address-insensitivity. -/
theorem scalarJoinArgs_passSound (law : SetterSpec ext)
    (hX : ∀ n₀ m, HeapRename.ExtRename n₀ (progOf ext m))
    (hN : ∀ m, ValNorm.ExtNorm (progOf ext m)) :
    PassSound ext UnboxSim.unboxAdm (fun _ => True) runModule := fun m _ =>
  ⟨trivial, (factor_passSound law _ m trivial).2.trans
    (UnboxSim.unbox_passSound hX hN _ trivial).2⟩

end LeanNative.Proofs.Passes.ScalarJoinArgsProofs
