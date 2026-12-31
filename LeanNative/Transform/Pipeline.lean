import LeanNative.IR.LNIR0
import LeanNative.Transform.InlineGuard
import LeanNative.Transform.ScalarJoinArgs
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.UnboxScalarArray
import LeanNative.Transform.BitpackArray
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.KWayLoopReassoc
import LeanNative.Transform.SimdLoopSpecialize
import LeanNative.Transform.SelectConvert
import LeanNative.Transform.WordPeephole
import LeanNative.Transform.NatCountdownSpec
import LeanNative.Analysis.RangePlan
import LeanNative.Analysis.UnpackPlan
import LeanNative.Transform.SignedDivBranch

/-!
# Deterministic `LNIR0` Pass Pipeline (`LeanNative.Transform.Pipeline`)

The first stage keeps its inlining only if a check succeeds (`InlineGuard`). Then forward copies before each
unboxing round. The first round can expose another layer of tuple fields through copies of its own. The
branches around signed divisions come last, because the stages before them match the straight-line form.
-/

namespace LeanNative.Transform

open LeanNative.IR.LNIR0

structure PassStepReceipt where
  passName   : String
  declName   : String
  inputHash  : UInt64
  outputHash : UInt64
  changed    : Bool
  deriving Repr, DecidableEq, Inhabited, BEq

structure LNIRPass where
  name      : String
  runModule : Module → Module
  deriving Inhabited

def runPassWithReceipts (p : LNIRPass) (m : Module) : Module × List PassStepReceipt :=
  let m' := p.runModule m
  let receipts := m'.decls.map fun d' =>
    let orig? := m.findDecl? d'.name
    let inHash := match orig? with | some d => d.structuralHash | none => 0
    let outHash := d'.structuralHash
    let changed := match orig? with | some d => !Decl.exactEq d d' | none => true
    { passName := p.name, declName := d'.name, inputHash := inHash, outputHash := outHash, changed := changed }
  (m', receipts)

def runPipeline (passes : List LNIRPass) (m : Module) : Module × List PassStepReceipt :=
  passes.foldl (init := (m, [])) fun (cur, acc) p =>
    let (next, recs) := runPassWithReceipts p cur
    (next, acc ++ recs)

/-- Sixteen stages, each producing one receipt per declaration. -/
def defaultPasses : List LNIRPass :=
  [ { name := "inline-cases", runModule := InlineGuard.runModule }
  , { name := "copy-forward", runModule := CopyForward.runModule }
  , { name := "fold-scalar-init", runModule := FoldScalarInit.runModule }
  , { name := "scalar-join-args", runModule := ScalarJoinArgs.factorModule }
  , { name := "unbox-scalar-tuple", runModule := UnboxScalarTuple.runModule }
  , { name := "unbox-scalar-array", runModule := UnboxScalarArray.runModule }
  , { name := "bitpack-array", runModule := BitpackArray.runModule }
  , { name := "copy-forward", runModule := CopyForward.runModule }
  , { name := "unbox-scalar-tuple", runModule := UnboxScalarTuple.runModule }
  , { name := "perceus-reuse", runModule := PerceusReuse.runModule }
  , { name := "range-spec", runModule := RangeSpec.runModule Analysis.RangePlan.plan }
  , { name := "kway-loop-reassoc", runModule := KWayLoopReassoc.runModule }
  , { name := "simd-loop-specialize", runModule := SimdLoopSpecialize.runModule }
  , { name := "select-convert", runModule := SelectConvert.runModule }
  , { name := "word-peephole", runModule := WordPeephole.runModule }
  , { name := "signed-div-branch", runModule := SignedDivBranch.runModule }
  ]

def optimizeModule (m : Module) : Module × List PassStepReceipt :=
  runPipeline defaultPasses m

/-- `optimizeModule` without per-declaration receipts, whose structural hashing dominates on large
    modules. Equal to `(optimizeModule m).1` by `optimizeModuleCore_eq`. -/
def optimizeModuleCore (m : Module) : Module :=
  defaultPasses.foldl (fun cur p => p.runModule cur) m

theorem runPipeline_fst (passes : List LNIRPass) (m : Module) (acc : List PassStepReceipt) :
    (passes.foldl (init := (m, acc)) fun (cur, acc) p =>
        let (next, recs) := runPassWithReceipts p cur
        (next, acc ++ recs)).1 =
      passes.foldl (fun cur p => p.runModule cur) m := by
  induction passes generalizing m acc with
  | nil => rfl
  | cons p ps ih => exact ih _ _

theorem optimizeModuleCore_eq (m : Module) : optimizeModuleCore m = (optimizeModule m).1 :=
  (runPipeline_fst defaultPasses m []).symm

/-- Loops keep their state in registers instead of objects. The plan is untrusted: `UnpackLoops.runModule` checks
    it, and leaves the module as it is when it does not fit. -/
def unpackLoops (m : Module) : Module := UnpackLoops.runModule (Analysis.UnpackPlan.plan optimizeModuleCore) m

/-- What a build runs: `unpackLoops`, then the stages of `defaultPasses`. -/
def optimizeAll (m : Module) : Module := optimizeModuleCore (unpackLoops m)

end LeanNative.Transform
