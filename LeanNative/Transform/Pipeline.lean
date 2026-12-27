import LeanNative.IR.LNIR0
import LeanNative.Transform.InlineCases
import LeanNative.Transform.ScalarJoinArgs
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.KnownCases
import LeanNative.Transform.ThreadSink
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole
import LeanNative.Transform.NatCountdownSpec

/-!
# Deterministic `LNIR0` Pass Pipeline (`LeanNative.Transform.Pipeline`)

After inlining, forward copies before each unboxing round. The first round can
expose another layer of tuple fields through copies of its own.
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

/-- Ten stages, each producing one receipt per declaration. -/
def defaultPasses : List LNIRPass :=
  [ { name := "inline-cases", runModule := InlineCases.runModule }
  , { name := "copy-forward", runModule := CopyForward.runModule }
  , { name := "fold-scalar-init", runModule := FoldScalarInit.runModule }
  , { name := "scalar-join-args", runModule := ScalarJoinArgs.factorModule }
  , { name := "unbox-scalar-tuple", runModule := UnboxScalarTuple.runModule }
  , { name := "copy-forward", runModule := CopyForward.runModule }
  , { name := "unbox-scalar-tuple", runModule := UnboxScalarTuple.runModule }
  , { name := "perceus-reuse", runModule := PerceusReuse.runModule }
  , { name := "word-peephole", runModule := WordPeephole.runModule }
  , { name := "nat-countdown-spec", runModule := NatCountdownSpec.runModule }
  ]

def optimizeModule (m : Module) : Module × List PassStepReceipt :=
  runPipeline defaultPasses m

/-- `optimizeModule` without per-declaration receipts, whose structural hashing dominates on large
    modules. Equal to `(optimizeModule m).1` by `optimizeModuleCore_eq`. -/
def optimizeModuleCore (m : Module) : Module :=
  defaultPasses.foldl (fun cur p => p.runModule cur) m

/-- EXPERIMENTAL: `optimizeModuleCore` with the unproved `KnownCases` after the first copy forwarding.
`pre` runs F5's `ThreadCase` before it, `thread` runs it in the rounds of the join sinking as F5 does,
and `known = false` leaves `KnownCases` out. -/
def optimizeModuleKnown (cfg : KnownCases.Config) (pre thread known : Bool) (m : Module) : Module :=
  let m := (defaultPasses.take 2).foldl (fun cur p => p.runModule cur) m
  let m := if pre then { m with decls := m.decls.map (ThreadSink.threadRounds ThreadSink.rounds) } else m
  let m := if known then KnownCases.runModule cfg m else m
  (defaultPasses.drop 2).foldl (fun cur p =>
    if thread && p.name == "scalar-join-args" then FoldScalarInit.runModule (ThreadSink.sinkRounds ThreadSink.rounds cur)
    else p.runModule cur) m

/-- EXPERIMENTAL: read the parts to run from `KNOWN_CASES`, for the measurements only. -/
def optimizeModuleExp (m : Module) : BaseIO Module := do
  match ← IO.getEnv "KNOWN_CASES" with
  | some "off" => return optimizeModuleCore m
  | v =>
    let ws := ((v.getD "").splitOn ",")
    let num (k : String) (d : Nat) : Nat :=
      (ws.findSome? fun w => if w.startsWith (k ++ "=") then (w.drop (k.length + 1)).toNat? else none).getD d
    return optimizeModuleKnown {
      shared := !ws.contains "noshared", cases := !ws.contains "nocases", joins := !ws.contains "nojoins"
      objSet := !ws.contains "noobjset", tested := !ws.contains "notested", virtual := !ws.contains "novirtual"
      litJoins := !ws.contains "nolitjoins", objJoins := !ws.contains "noobjjoins"
      maxBody := num "body" 128, maxGrowth := num "growth" 1024, rounds := num "rounds" 3 } (ws.contains "pre") (ws.contains "thread") (!ws.contains "noknown") m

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

end LeanNative.Transform
