import LeanNative.IR.LNIR0
import LeanNative.Dataflow.LowerSimd

/-!
# Pass: Certified SWAR / AND-Nibble / CSA Loop Specialization (`LeanNative.Transform.SimdLoopSpecialize`)

Live production `LNIR0` pass in `Pipeline.defaultPasses` (`BuildExe.optimizeModule` /
`BuildExe.optimizeModuleCore`) invoking all three Wave-3 certified SIMD/SWAR loop lowerers in
`LeanNative.Dataflow.LowerSimd`:
1. `lowerSwarZeroSimd`: rewrites 8-lane unrolled per-byte zero-MSB scan loops (`swarZeroRefBody`)
   into borrow-free parallel SWAR loops (`swarZeroOptBody`, 61 → 9 taken-arm scalar `LNIR0` bindings)
   paired with `<4 x i64>` `SimdLower.swarZeroByteInstrs`.
2. `lowerNibbleClassifySimd`: synthesizes 128-bit `(loTbl, hiTbl)` bitplane tables (`≤ 8` high-nibble
   planes), certifies them across all 256 byte inputs via `f2NibblePredCert`, and produces
   constant-time 2-table AND-nibble loops (`nibbleClassifyOptBody`) paired with `<32 x i8>` / `<16 x i8>`
   `SimdLower.nibbleClassifyInstrs` (full `<16 x i8>` table lookup in emitted `LLVMInstr`s).
   On the scalar `LNIR0 → LLVMLower` path (`runModule`), scalar body replacement is additionally
   gated by `scalarNibbleProfitable` (`9 ≤ |allowedBytes|`, where `6 + 3 * |allowedBytes| > 30`
   taken-arm scalar `LNIR0` bindings, or `7 + 3 * |allowedBytes| > 31` including the pre-guard `hi`
   literal) so small 3..8-byte predicates never bloat scalar IR while still
   yielding certified `<N x i8>` `VectorLoop` plans in `specializeDeclWithPlan` / `collectSimdPlans`.
3. `lowerTriAddSimd`: certifies cost-gated 3-operand vector accumulator loops (`triAddRefBody`,
   which remains unchanged on the scalar `LNIR0` path) selecting 7-op Harley–Seal `csaFoldAddInstrs`
   (`vectorBlocks ≥ 8`) vs `twoAddInstrs` via `SimdChoose.preferHarleySealCsa`.

Scope note: `BuildExe` runs `runModule` on the live `LNIR0 → LLVMLower` scalar pipeline (installing
`swarZeroOptBody` and `nibbleClassifyOptBody` when `9 ≤ |allowedBytes|`); `LLVMLower` does not yet
emit `VectorLoop` `LLVMInstr.vbin` blocks directly into compiled binaries (`collectSimdPlans` exposes
the kernel-certified `VectorLoop` plans for vector codegen consumers).
-/

namespace LeanNative.Transform.SimdLoopSpecialize

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow

/-- Baseline 4-lane portable 256-bit SIMD hardware profile (`v4i64` / `v32i8`). -/
def defaultSimdProfile : HardwareProfile :=
  { cpuCores := 4, simdLanes := 4 }

/-- Scalar `LNIR0` instruction-count profitability gate for `nibbleClassifyOptBody`:
`nibbleClassifyRefLoop` executes `6 + 3 * |allowedBytes|` taken-arm `LNIR0` bindings per
iteration (`7 + 3 * |allowedBytes|` total loop-step bindings including the pre-guard `hi` literal)
versus `30` taken-arm bindings (`31` total including `hi`) in `nibbleClassifyOptLoop` (break-even
`|allowedBytes| = 8`), so live scalar `LNIR0` replacement requires `9 ≤ |allowedBytes|`. -/
def scalarNibbleProfitable (df : Code) : Bool :=
  match matchNibbleClassifyRef? df with
  | some (_, _, bs) => decide (9 ≤ bs.length)
  | none => false

/-- Attempt Wave-3 certified SIMD/SWAR specialization on a closed `UInt64` declaration `d`,
returning both the specialized scalar `Decl` and its certified `Dataflow.Lowered` plan. -/
def specializeDeclWithPlan (h : HardwareProfile := defaultSimdProfile) (d : Decl) :
    Decl × Lowered :=
  if d.params.isEmpty && d.retTy == .scalar .i64 then
    match lowerSwarZeroSimd d.body h 4 with
    | .simd body' v => ({ d with body := body' }, .simd body' v)
    | _ =>
      match lowerNibbleClassifySimd d.body true with
      | .simd body' v =>
        let d' := if scalarNibbleProfitable d.body then { d with body := body' } else d
        (d', .simd body' v)
      | _ =>
        match lowerNibbleClassifySimd d.body false with
        | .simd body' v =>
          let d' := if scalarNibbleProfitable d.body then { d with body := body' } else d
          (d', .simd body' v)
        | _ =>
          match lowerTriAddSimd d.body h 4 with
          | .simd body' v => ({ d with body := body' }, .simd body' v)
          | _ => (d, .sequential d.body)
  else
    (d, .sequential d.body)

def runDecl (d : Decl) : Decl :=
  (specializeDeclWithPlan defaultSimdProfile d).1

def runModule (m : Module) : Module :=
  { moduleName := m.moduleName
    decls := m.decls.map runDecl
    externSigs := m.externSigs
    constReads := m.constReads }

/-- Collect all certified `VectorLoop` plans emitted across `m` by `SimdLoopSpecialize`. -/
def collectSimdPlans (m : Module) (h : HardwareProfile := defaultSimdProfile) :
    List (String × VectorLoop) :=
  m.decls.filterMap fun d =>
    match (specializeDeclWithPlan h d).2 with
    | .simd _ v => some (d.name, v)
    | _ => none

end LeanNative.Transform.SimdLoopSpecialize
