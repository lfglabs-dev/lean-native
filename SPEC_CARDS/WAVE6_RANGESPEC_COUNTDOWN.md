# Spec Card — Wave 6: Zero-Box `RangeSpec` Loops, Flat/Internal-`jp` `RangePlan` & Parametric LCNF `NatCountdownSpec`

- **Repository**: `lfglabs-dev/lean-native`
- **Sync Base Commit**: `9cde88d70da807a008f68ec08808447dc1b7207c`
- **Track**: Campaign 3 — Wave 6 (`feat/wave6-rangespec-flat-while-nobox`)
- **Covered Files**:
  - `LeanNative/Proofs/Passes/OmniEvalUnused.lean`
  - `LeanNative/Transform/RangeSpec.lean`, `LeanNative/Analysis/RangePlan.lean`
  - `LeanNative/Proofs/Passes/RangeSpecRules.lean`, `LeanNative/Proofs/Passes/RangeSpecJumps.lean`, `LeanNative/Proofs/Passes/RangeSpecProofs.lean`
  - `LeanNative/Transform/NatCountdownSpec.lean`, `LeanNative/Transform/Eligible/NatCountdownSpec.lean`, `LeanNative/Proofs/Passes/NatCountdownSpecProofs.lean`, `LeanNative/Proofs/Passes/PipelineUp.lean`
  - `LeanNative/Proofs/AxiomAudit.lean`, `LeanNative/Tests/Wave6RangeCountdownTests.lean`, `LeanNativeProofs.lean`, `LeanNativeTests.lean`, `verification/continuity/report.py`

## 1. Plain-Lean Domain Requirements

| Requirement | Lean Declaration | Guarantee |
| :--- | :--- | :--- |
| **Equal-heap dead-variable elimination (`0` oracle renaming premises)** | `omniEval_drop_unused`, `omniEval_drop_bind_unused`, `omniEval_drop_list_unused` (`OmniEvalUnused.lean`) | Dropping or altering unused variable bindings (`∀ x ∈ D, c.usesVar x = false`) preserves `OmniEval prog env jps h c Q` on the same heap `h` for *every* `ExtOracle` (three distinct consumers: `RangeSpec.finish`, `RangeSpec.loopOf`/`jumpLoop`, and `NatCountdownSpecProofs.entry`). |
| **Dead `lean_native_rt_box` elision & pure-word loop headers** | `RangeSpec.finish`, `Loop.dropped`, `jumpLoop`, `loopOf`, `RangePlan.dropDeadLoopObjs`, `RangeSpecRules.runModule_passSound` | Intermediate `Nat` results unused as `.obj` in `k` emit `0` `lean_native_rt_box` calls; certified `.obj` loop parameters unused inside the fast loop body are dropped from `.jp L.id` (`keptParams L`), boxing `.obj` returns once at loop exit (`.ret`) rather than on every iteration. |
| **Zero-test flat / internal-`jp` `RangePlan` & UTF-8 cursor calibration** | `RangePlan.plans`, `RangePlan.guess`, `RangePlan.cheapUtf8`, `RangePlan.costly` (`RangePlan.lean`) | Declarations without self-tail-calls receive zero-test `loop := none` plans whenever certified local bounds eliminate `≥ 1` `Nat` shim call; `guess` includes `2^63 - 1`; read-only O(1) UTF-8 cursor/size shims (`cheapUtf8`: `get`, `get_fast`, `next`, `next_fast`, `prev`, `at_end`, `byte_size`) are not penalized as O(n) string scans, while `utf8_set` and `utf8_extract` remain `costly = true`. |
| **Variable-agnostic LCNF `NatCountdownSpec` (`countdown_fixed_pattern: true → false`)** | `NatCountdownSpec.Shape`, `ArmOrder`, `extractAt`, `stepAt`, `guardedAt`, `natCountdownSpec_passSound` | Shares `RangeSpec.cmpSym` / `RangeSpec.Arith.sub.sym` (retiring raw `"lean_native_rt_nat_sub"` duplication), matches arbitrary distinct `(nId, accId)` + local `VarId`s across all 4 LCNF `Bool` `cases` layouts (`oneZero`, `zeroOne`, `zeroDefault`, `oneDefault`) and optional `uint64_of_nat` cast, lowers canonical `(0, 1)`-parameter countdowns with `LLVMLower` `.brNoUnroll` latch metadata intact, and lowers non-canonical `(nId, accId)` parameter signatures cleanly as standard `.jp 0` fast loops via `guardSlots`. |

## 2. Reachable Concrete Positive Traces

1. **Zero-Box Counting Loops (`Wave6RangeCountdownTests`)**: `RangePlan.plan countIdxDecl` sets `L.dropped = [0, 1]` (`keptParams L = []`), producing a pure `i64` fast loop body with `0` `lean_native_rt_nat_*` calls and `0` backedge `lean_native_rt_box` calls (`1` exit box at `.ret`); `RangePlan.plan RangeSpecWitness.count` likewise drops `[0, 1]` and emits `0` `lean_native_rt_box` calls inside the fast loop body.
2. **Flat Zero-Test `Nat` Chain (`flatArithDecl`)**: `RangePlan.plan flatArithDecl` produces `loop = none, tests = []` with `0` `lean_native_rt_nat_*` and `0` `lean_native_rt_box` calls.
3. **LCNF `.zeroDefault` Countdown -> `brNoUnroll` (`mkLcnfCountdownDecl`)**: `NatCountdownSpec.runDecl` rewrites non-canonical local `VarId`s (`20..27`, `predW = none`, `.zeroDefault` LCNF `cases`) into a guarded fast loop that lowers through `LLVMLower.lowerDeclChecked` with `.brNoUnroll` latch metadata.

## 3. Epistemic Partition

### Proved (`kernel-checked`, pure Lean kernel `[propext, Classical.choice, Quot.sound]`, registered in `AxiomAudit.lean`)
- `OmniEvalUnused.omniEval_drop_unused`, `omniEval_drop_bind_unused`, `omniEval_drop_list_unused`, `RangeSpecRules.finish_ok`, `kept_bind_ok`, `jumpLoop_ok`, `loopOf_ok`, `RangeSpecRules.runModule_passSound`, `NatCountdownSpec.jumpAt_eq`, `NatCountdownSpec.candidate_eq`, `NatCountdownSpecProofs.natCountdownSpec_passSound`, `noncanon_countdown_fires`.

### Counterexample / Mutant-Refuted (`FALSE_GOAL` two-sided regressions)
- `OmniEvalUnused.omniEval_drop_used_false`: proves `¬ (∀ prog o d v h c Q, OmniEval prog (o.bind d v) [] h c Q → OmniEval prog o [] h c Q)` when `c.usesVar d = false` is omitted (`c = .ret 0`).
- `NatCountdownSpecProofs.unguarded_not_modRefines` & `aliased_params_rejected`: proves omitting the `is_scalar` entry guard violates `ModRefines` on heap-allocated `Nat` pointers, and aliased `[10, 10]` parameter IDs are rejected (`candidate = none`).
- `RangeSpecWitness.unchecked_not_modRefines`: proves `2^32 * 2^32` overflows unchecked `i64` arithmetic.

### Unchecked (Caller Obligations & TCB — unchanged in `TRUSTED.md` at `4/6` entries, `4,147` LOC)
- `NatShimSpec`, `RangeShimSpec`, and `ObjExt` remain explicit theorem hypotheses as listed in `TRUSTED.md`.

### Outside Scope
- General heap-allocating `BigNat` (`≥ 2^63`) fast paths, which continue to execute the exact unspecialized fallback arm.
