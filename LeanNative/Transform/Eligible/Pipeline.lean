import LeanNative.Transform.Pipeline
import LeanNative.Transform.Eligible.CopyForward
import LeanNative.Transform.Eligible.FoldRules
import LeanNative.Transform.Eligible.InlineCases
import LeanNative.Transform.Eligible.KWayLoopReassoc
import LeanNative.Transform.Eligible.NatCountdownSpec
import LeanNative.Transform.Eligible.PerceusReuse
import LeanNative.Transform.Eligible.RangeSpec
import LeanNative.Transform.Eligible.SelectConvert
import LeanNative.Transform.Eligible.SignedDivBranch
import LeanNative.Transform.Eligible.SimdLoopSpecialize
import LeanNative.Transform.Eligible.UnboxScalarTuple
import LeanNative.Transform.Eligible.UnboxScalarArray
import LeanNative.Transform.Eligible.BitpackArray
import LeanNative.Transform.Eligible.WordPeephole

/-!
# The Skipping Pipeline (`LeanNative.Transform.Eligible.Pipeline`)

The default passes, each run only on the declarations that its test accepts. `optimizeSkipping_eq`: the program is
that of `optimizeModuleCore`. Nothing here is trusted: a test that is too narrow has no `complete`.

This is a result about eligibility: each test accepts every declaration that its pass changes (it may accept more).
It is not used by the driver, and no gain in build time is claimed.
-/

namespace LeanNative.Transform.Eligible
open LeanNative.IR.LNIR0

/-- A pass and a version that leaves out the declarations its test refuses, with the proof that the result is the same. -/
structure GatedPass where
  pass : LNIRPass
  eligible : Module → Decl → Bool
  run : Module → Module
  run_eq : ∀ m, run m = pass.runModule m

/-- Run a pass only on the eligible declarations, if the test refuses none that the pass changes. -/
def gated (pass : LNIRPass) (eligible : Module → Decl → Bool) (runDecl : Module → Decl → Decl)
    (splits : ∀ m, pass.runModule m = { m with decls := m.decls.map (runDecl m) })
    (complete : ∀ m d, eligible m d = false → runDecl m d = d) : GatedPass where
  pass := pass
  eligible := eligible
  run m := { m with decls := m.decls.map fun d => if eligible m d then runDecl m d else d }
  run_eq m := by
    rw [splits]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    cases h : eligible m d
    · exact (complete m d h).symm
    · rfl

def inlineCases : GatedPass := gated { name := "inline-cases", runModule := InlineGuard.runModule }
  (fun m => InlineCases.eligible m.decls) InlineCases.guardedDecl InlineCases.runModule_eq InlineCases.complete

def copyForward : GatedPass := gated { name := "copy-forward", runModule := Transform.CopyForward.runModule }
  (fun _ => CopyForward.eligible) (fun _ => Transform.CopyForward.runDecl)
  (fun _ => rfl) (fun _ => CopyForward.complete)

def foldScalarInit : GatedPass := gated { name := "fold-scalar-init", runModule := Transform.FoldScalarInit.runModule }
  (fun _ => FoldScalarInit.eligible) (fun m => Transform.FoldScalarInit.runDecl (Transform.FoldScalarInit.runtimeSetters m.decls))
  (fun _ => rfl) (fun _ => FoldScalarInit.complete _)

def scalarJoinArgs : GatedPass := gated { name := "scalar-join-args", runModule := Transform.ScalarJoinArgs.factorModule }
  (fun _ => ScalarJoinArgs.eligible)
  (fun m d => Transform.FoldScalarInit.runDecl (Transform.FoldScalarInit.runtimeSetters m.decls)
    (Transform.ScalarJoinArgs.sinkDecls Transform.ScalarJoinArgs.rounds d))
  ScalarJoinArgs.factorModule_eq (fun _ => ScalarJoinArgs.complete _)

def unboxScalarTuple : GatedPass := gated { name := "unbox-scalar-tuple", runModule := Transform.UnboxScalarTuple.runModule }
  (fun _ => UnboxScalarTuple.eligible) (fun _ => Transform.UnboxScalarTuple.runDecl)
  (fun _ => rfl) (fun _ => UnboxScalarTuple.complete)

def unboxScalarArray : GatedPass := gated
  { name := "unbox-scalar-array", runModule := Transform.UnboxScalarArray.runModule }
  UnboxScalarArray.eligible
  (fun m => Transform.UnboxScalarArray.runDecl (Transform.UnboxScalarArray.shimsClear m.decls))
  (fun _ => rfl)
  UnboxScalarArray.complete

def bitpackArray : GatedPass := gated
  { name := "bitpack-array", runModule := Transform.BitpackArray.runModule }
  BitpackArray.eligible
  (fun m => Transform.BitpackArray.runDecl (Transform.BitpackArray.shimsClear m.decls))
  (fun _ => rfl)
  BitpackArray.complete

def perceusReuse : GatedPass := gated { name := "perceus-reuse", runModule := Transform.PerceusReuse.runModule }
  (fun _ => PerceusReuse.eligible) (fun _ d => Transform.PerceusReuse.runDecl (Transform.SinkBoxDrop.runDecl d))
  PerceusReuse.runModule_eq (fun _ => PerceusReuse.complete)

def kWayLoopReassoc : GatedPass := gated { name := "kway-loop-reassoc", runModule := Transform.KWayLoopReassoc.runModule }
  (fun _ => KWayLoopReassoc.eligible) (fun _ => Transform.KWayLoopReassoc.runDecl)
  (fun _ => rfl) (fun _ => KWayLoopReassoc.complete)

def simdLoopSpecialize : GatedPass := gated { name := "simd-loop-specialize", runModule := Transform.SimdLoopSpecialize.runModule }
  (fun _ => SimdLoopSpecialize.eligible) (fun _ => Transform.SimdLoopSpecialize.runDecl)
  (fun m => by cases m; rfl) (fun _ => SimdLoopSpecialize.complete)

def selectConvert : GatedPass := gated { name := "select-convert", runModule := Transform.SelectConvert.runModule }
  (fun _ => SelectConvert.eligible) (fun _ => Transform.SelectConvert.runDecl)
  (fun _ => rfl) (fun _ => SelectConvert.complete)

def wordPeephole : GatedPass := gated { name := "word-peephole", runModule := Transform.WordPeephole.runModule }
  (fun _ => WordPeephole.eligible) (fun _ => Transform.WordPeephole.runDecl)
  (fun _ => rfl) (fun _ => WordPeephole.complete)

/-- `runModule` already stops before the first declaration in a module without a candidate. The test in front of
each declaration costs more, so it is only stated. -/
def natCountdownSpec : GatedPass where
  pass := { name := "nat-countdown-spec", runModule := Transform.NatCountdownSpec.runModule }
  eligible _ := NatCountdownSpec.eligible
  run := Transform.NatCountdownSpec.runModule
  run_eq _ := rfl

/-- The planner decides and does most of the work, so a test in front of it costs what it saves. It is only stated. -/
def rangeSpec : GatedPass where
  pass := { name := "range-spec", runModule := Transform.RangeSpec.runModule Analysis.RangePlan.plan }
  eligible m d := Transform.RangeSpec.clear m && Analysis.ObjTypes.typed m &&
    RangeSpec.eligible Analysis.RangePlan.plan d
  run := Transform.RangeSpec.runModule Analysis.RangePlan.plan
  run_eq _ := rfl

def signedDivBranch : GatedPass := gated { name := "signed-div-branch", runModule := Transform.SignedDivBranch.runModule }
  (fun _ => SignedDivBranch.eligible) (fun _ => Transform.SignedDivBranch.runDecl)
  (fun _ => rfl) (fun _ => SignedDivBranch.complete)

/-- The passes of `defaultPasses`, in their order. -/
def gatedPasses : List GatedPass :=
  [ inlineCases, copyForward, foldScalarInit, scalarJoinArgs, unboxScalarTuple
  , unboxScalarArray, bitpackArray, copyForward, unboxScalarTuple, perceusReuse
  , rangeSpec, kWayLoopReassoc, simdLoopSpecialize, selectConvert, wordPeephole
  , signedDivBranch ]

/-- A pass that is added, removed or moved in `defaultPasses` breaks this. -/
theorem gatedPasses_eq : gatedPasses.map (·.pass) = defaultPasses := rfl

/-- `optimizeModuleCore`, each pass only on the declarations that it may change. -/
def optimizeSkipping (m : Module) : Module := gatedPasses.foldl (fun cur g => g.run cur) m

theorem runGated_eq (gs : List GatedPass) (m : Module) :
    gs.foldl (fun cur g => g.run cur) m = (gs.map (·.pass)).foldl (fun cur p => p.runModule cur) m := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.foldl_cons, g.run_eq, ih]

/-- The program is the same with and without skipping. -/
theorem optimizeSkipping_eq (m : Module) : optimizeSkipping m = optimizeModuleCore m := by
  rw [optimizeSkipping, runGated_eq, gatedPasses_eq]; rfl

end LeanNative.Transform.Eligible
