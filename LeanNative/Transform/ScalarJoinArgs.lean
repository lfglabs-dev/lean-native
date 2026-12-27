import LeanNative.Transform.FoldScalarInit
import LeanNative.Transform.JoinSink
import LeanNative.Transform.UnboxScalarTuple

/-! `JoinSink` moves the reads of a join to its jumps, so that a fresh object is taken apart there. -/
namespace LeanNative.Transform.ScalarJoinArgs
open LeanNative.IR LeanNative.IR.LNIR0

/-- Fields that are written after the allocation become ordinary fields again at
the jumps, now that the reads stand there too. -/
def factorModule (m : Module) := FoldScalarInit.runModule (sinkRounds rounds m)
def runModule (m : Module) := UnboxScalarTuple.runModule (factorModule m)

end LeanNative.Transform.ScalarJoinArgs
