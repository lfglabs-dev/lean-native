# Spec Card — Wave 10: Certified Representation Isomorphisms (`RepIso`), Unboxed Scalar `Array` Buffers & Finite-Domain Bit-Sliced Synthesis

- **Repository**: `lfglabs-dev/lean-native`
- **Sync Base Commit**: `b039b78b770e0aef67736ab4f7edc7f25067018c` (stacked on Wave 9 `#526`)
- **Track**: Campaign 4 — Wave 10 (`feat/wave10-repiso-unboxed-array-bitslice`)
- **Covered Files**:
  - `LeanNative/Semantics/RepIso.lean`
  - `runtime/lean_native_rt.c`, `LeanNative/Backend/RuntimeAbi.lean`, `LeanNative/Analysis/ObjTypes.lean`, `verification/continuity/ownership.json`, `verification/continuity/Measure.lean`
  - `LeanNative/Transform/UnboxScalarArray.lean`, `LeanNative/Transform/Decision/UnboxScalarArray.lean`, `LeanNative/Transform/Eligible/UnboxScalarArray.lean`, `LeanNative/Proofs/Passes/UnboxScalarArrayProofs.lean`
  - `LeanNative/Transform/BitpackArray.lean`, `LeanNative/Transform/Decision/BitpackArray.lean`, `LeanNative/Transform/Eligible/BitpackArray.lean`, `LeanNative/Proofs/Passes/BitpackArrayProofs.lean`
  - `LeanNative/Transform/Pipeline.lean`, `LeanNative/Transform/Decision/Pipeline.lean`, `LeanNative/Transform/Eligible/Pipeline.lean`
  - `LeanNative/Proofs/Passes/ModRefines.lean`, `LeanNative/Proofs/Passes/PipelineRefines.lean`, `LeanNative/Proofs/Passes/PipelineUp.lean`, `LeanNative/Proofs/Passes/InlComp.lean`, `LeanNative/Proofs/Passes/OptStep.lean`, `LeanNative/Proofs/AxiomAudit.lean`
  - `LeanNative/Tests/Wave10RepIsoTests.lean`, `LeanNative/Tests/RuntimeLawTests.lean`

## 1. Plain-Lean Domain Requirements & Rule-of-Two Consolidation

Wave 10 introduces a single reusable representation-refinement abstraction `RepIso A R` (`LeanNative/Semantics/RepIso.lean`) directly bridging mathematical state encodings to `LNIR0` `OmniEval` observational equivalence (`ObsEquiv` / `RefinesOn` in `LeanNative/Semantics/Equiv.lean`, zero new semantics island, `TRUSTED.md = 4 <= 6` invariant) and instantiates it across **two distinct live `PassContract`-wired `LNIR0` passes**:

| Requirement | Lean Declaration | Guarantee |
| :--- | :--- | :--- |
| **Domain-guarded representation isomorphism & combinators** | `RepIso`, `RepIso.encode_injective`, `RepIso.id`, `RepIso.comp`, `RepIso.prod`, `StepSim`, `QuerySim`, `StepSim.foldl_commutes`, `QuerySim.after_foldl` | Any concrete encoding `encode : A → R` with left inverse `decode` on `validA` commutes over arbitrary update sequences `ops : List Op` (`StepSim.foldl_commutes`) and recovers exact abstract query results `queryA q (ops.foldl stepA a₀)` directly from the concrete state `ops.foldl stepR (encode a₀)` without materializing `A` (`QuerySim.after_foldl`). |
| **Boundary-isolated `OmniEval` refinement bridge** | `NoPtrVal`, `BelowPreserved`, `obsEquiv_of_belowPreserved`, `refinesOn_of_repIso`, `equivOn_of_repIso` | When a local abstract state is confined to a non-escaping region (`BelowPreserved h.nextAddr h h'` on caller roots `< h.nextAddr`) and exits with a pointer-free observable result (`NoPtrVal`), concrete `StepSim`/`QuerySim` execution refines (`RefinesOn`) and is observationally equivalent (`EquivOn`) to abstract `OmniEval` execution. |
| **Live Consumer 1: Little-endian unboxed scalar buffer refinement (`leBytesIso`)** | `leBytesIso`, `leBytes_get_sim`, `leBytes_set_sim`, `UnboxScalarArray.runModule`, `UnboxScalarArrayProofs.runModule_passSound` | Refines local non-escaping homogeneous scalar `Array` buffers (`ScalarTy ∈ {.i8, .i16, .i32, .i64, .usize}`, allocated via `mk_array` / `mk_empty_array_with_capacity` and read/written via `array_uget`/`array_fget`/`array_get` + `array_uset`/`array_fset`/`array_set` + `array_size`/`array_get_size`) into flat unboxed `ByteArray` word buffers, eliminating per-element `box`/`unbox` traffic and `lean_array_*` pointer indirection. |
| **Live Consumer 2: Finite-domain register bit-packing & 8-input bit-sliced CSA tree (`bitpackIso`, `bitSlicedSum8`)** | `bitpackIso`, `bitpack_get_sim`, `bitpack_set_sim`, `bitSlicedSum8`, `bitSlicedSum8_lane_eq`, `lifeStepMask64_lane_eq`, `BitpackArray.runModule`, `BitpackArrayProofs.runModule_passSound` | Packs local non-escaping bounded `Bool` / `Fin k` (`b ∈ {1, 2, 3, 4}`, `n * b ≤ 64`) arrays into a single `BitVec 64` scalar register (`0` heap allocations!) using pure shift/mask `LNIR0` `PrimOp`s, paired with a pure-kernel (`0 bv_decide`) 4-plane 64-lane Carry-Save Adder (`bitSlicedSum8`) and cellular/threshold predicate synthesis (`lifeStepMask64_lane_eq`). |

## 2. Reachable Concrete Positive Traces

1. **Multi-width Unboxed Scalar Array Loop (`Wave10RepIsoTests` & `UnboxScalarArrayProofs`)**: A local non-escaping `Array UInt64` / `Array UInt32` table initialized with `mk_array`, updated in a cyclic `.jp` loop via `array_uset` + `box`, queried via `array_uget` + `unbox`, and dropped before `.ret` is rewritten to flat unboxed `ByteArray` word shims (`0` element `box`/`unbox` operations inside the loop) and proved sound via `PassContract`.
2. **Zero-Allocation 64-Lane Register Bitset (`Wave10RepIsoTests` & `BitpackArrayProofs`)**: A local non-escaping 64-entry `Bool` / 16-entry `Fin 16` flag array initialized to a constant, updated at dynamic indices `i < n`, and queried at `j < n` is rewritten into pure `i64` register shifts and masks (`0` runtime calls, `0` heap allocations) and proved sound for every oracle (`PassSound`).
3. **64-Way SWAR 8-Input Bit-Sliced CSA Step (`RepIso.bitSlicedSum8_trace_witness`)**: Evaluates 64 parallel 8-neighbor counts and `sum == 3 || (sum == 2 && center)` transitions in 19 bitwise word operations, matching lane-by-lane integer summation across all 64 bit positions.

## 3. Epistemic Partition

### Proved (`kernel-checked`, pure Lean kernel `[propext, Classical.choice, Quot.sound]`, `0 bv_decide`, registered in `AxiomAudit.lean`)
- `RepIso.encode_injective`, `RepIso.id`, `RepIso.comp`, `RepIso.prod`, `StepSim.foldl_commutes`, `QuerySim.after_foldl`, `obsEquiv_of_belowPreserved`, `refinesOn_of_repIso`, `equivOn_of_repIso`.
- `leBytesIso`, `leBytes_get_sim`, `leBytes_set_sim`.
- `bitpackIso`, `bitpack_get_sim`, `bitpack_set_sim`, `bitSlicedSum8_lane_eq`, `eq2Mask64_lane_eq`, `eq3Mask64_lane_eq`, `lifeStepMask64_lane_eq`.
- `UnboxScalarArrayProofs.runModule_passSound`, `Decision.UnboxScalarArray.traceDecl_fst`, `Eligible.UnboxScalarArray.complete`.
- `BitpackArrayProofs.runModule_passSound`, `Decision.BitpackArray.traceDecl_fst`, `Eligible.BitpackArray.complete`.
- `PipelineRefines.optimizeModule_refines`, `PipelineUp.optimizeModule_refinesUpFrom`, `InlOwn.optimizeModule_modRefinesOn_own_ranges`.

### Counterexample / Mutant-Refuted (`FALSE_GOAL` two-sided regressions & clause independence)
- `no_overlap_drop_encode_valid` & `no_overlap_drop_left_inv`: proves logical independence of `RepIso`'s two laws.
- `aliased_escape_breaks_rep_iso`: proves returning or retaining a local array pointer in caller `roots` breaks `ObsEquiv` under representation change (`¬ RefinesOn`).
- `threePlane_sum8_collides_zero_and_eight`: proves dropping the 4th carry bitplane (`mod 8` 3-plane adder) conflates `0` and `8` active inputs (`0 = 8 mod 8`).
- `bitpack_unmasked_write_corrupts_neighbor`: proves omitting the lane clear-mask `~~~(mask <<< (i * b))` on update corrupts existing bits instead of overwriting.

### Unchecked (Caller Obligations & TCB — `TRUSTED.md` `4/6` entries)
- Multi-width `ByteArray` C runtime shims in `runtime/lean_native_rt.c` (`ScalarArrayShimSpec`) remain part of the existing `runtime/lean_native_rt.c` TCB boundary (`4/6` entries), validated via live C-runtime differential property + mutant tests in `RuntimeLawTests.lean` and two-way ABI sync (`check_runtime_abi_sync.py`).

### Outside Scope
- Interprocedural representation polymorphism across exported module ABI boundaries (public parameters/returns keep canonical Lean ABI representation).
