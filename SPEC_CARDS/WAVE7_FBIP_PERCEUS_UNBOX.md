# Human Spec Card — Wave 7: General Constructor FBIP Perceus Reuse & Tuple Unboxing Across `.alloc`

- **Repository**: `lfglabs-dev/lean-native`
- **Sync Base Commit**: `9cde88d70da807a008f68ec08808447dc1b7207c` (`origin/main`)
- **Covered Files**:
  - `LeanNative/Transform/SinkBoxDrop.lean`
  - `LeanNative/Transform/PerceusReuse.lean`
  - `LeanNative/Transform/Decision/PerceusReuse.lean`
  - `LeanNative/Transform/Eligible/PerceusReuse.lean`
  - `LeanNative/Transform/UnboxScalarTuple.lean`
  - `LeanNative/Proofs/Passes/SinkBoxDropProofs.lean`
  - `LeanNative/Proofs/Passes/PerceusFrag.lean`
  - `LeanNative/Proofs/Passes/PerceusCancel.lean`
  - `LeanNative/Proofs/Passes/PerceusSimJP.lean`
  - `LeanNative/Proofs/Passes/PerceusSim.lean`
  - `LeanNative/Proofs/Passes/PerceusUniq.lean`
  - `LeanNative/Proofs/Passes/PerceusUniqJP.lean`
  - `LeanNative/Proofs/Passes/PerceusUniqStep.lean`
  - `LeanNative/Proofs/Passes/PerceusUniqSim.lean`
  - `LeanNative/Proofs/Passes/DeadSimJP.lean`
  - `LeanNative/Proofs/Passes/DeadSim.lean`
  - `LeanNative/Proofs/Passes/OwnInv.lean`
  - `LeanNative/Proofs/Passes/OwnCases3.lean`
  - `LeanNative/Proofs/Passes/OwnCases5.lean`
  - `LeanNative/Proofs/Passes/OwnCases7.lean`
  - `LeanNative/Proofs/Passes/PerceusReuseReject.lean`
  - `LeanNative/Proofs/Passes/UnboxElim.lean`
  - `LeanNative/Proofs/Passes/UnboxElimSound.lean`
  - `LeanNative/Proofs/Passes/UnboxSimAlloc.lean`
  - `LeanNative/Proofs/Passes/Wave7FbipUnboxWitness.lean`
  - `LeanNative/Proofs/AxiomAudit.lean`
  - `LeanNative/Tests/Wave7FbipUnboxTests.lean`, `LeanNative/Tests/Wave2BTests.lean`, `LeanNative/Tests/AllocRcBenchTests.lean`
  - `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`
  - `LeanNativeProofs.lean`, `LeanNativeTests.lean`, `verification/continuity/report.py`

---

## 1. Observable Contract & Architectural Consolidation (No New Island)

Wave 7 generalizes two existing verified heap-allocation passes directly in place without adding any new representation or modifying any `TRUSTED.md` file (`4/6` entries, `4,147` LOC invariant):

1. **General Algebraic Constructor FBIP `SinkBoxDrop` + `PerceusReuse` (`CellHint`)**:
   - Replaces `SinkBoxDrop` / `PerceusReuse`'s single-`i64`-box restriction (`isBox`) with layout-witnessed constructor tracking (`CellHint`: `minObjs`, `maxObjs?`, `minBytes`, `hasBox64At0`, `exact`).
   - `.projObj idx [x]` witnesses `x` as a live heap constructor pointer (`BoxInv`) with observed lower bounds `minObjs ≥ idx + 1` and `minBytes ≥ 8 * (idx + 1)`; `.projScalar byteOff s [x]` witnesses `maxObjs ≤ byteOff / 8`, `minBytes ≥ byteOff + s.byteSize`, and `hasBox64At0 := (byteOff == 0 && s == .i64)`; local `.alloc` / `.reuse` records exact `(objs.length, allocPayloadBytes objs scs)` (`exact = true`).
   - `CellHint.matchesAlloc` fuses `rcDec slot 1 + alloc dst tag objs scs` into `.reuse dst slot tag objs scs` iff `tag < 244`, `isCtorFields objs scs`, `!objs.contains slot`, and either `(h.hasBox64At0 && h.minBytes == 8 && isBox objs scs)` or `(objs.length == h.minObjs && allocPayloadBytes objs scs == h.minBytes && objs.length ≤ maxObjs)`.
   - Static matching checks **compatibility with observed bounds** (exact only when `h.exact = true`); constructor-tag range (`≤ LeanMaxCtorTag`, overwriting the old tag in place across distinct constructor tags) plus physical object-count and payload-byte equality remain checked at runtime by `heapReuse` / `lean_native_rt_reuse_or_alloc_ctor`, which safely fall back to decrement + fresh allocation when an unprojected tail field makes the old cell larger than observed.

2. **Non-Escaping Tuple Unboxing Across Independent `.alloc` (`GhostHoleRel`)**:
   - Extends `UnboxScalarTuple.dropTuple` and `UnboxElim.eliminateDeadTupleDrop?` to eliminate dead local tuples `alloc t tag objs scs` across intervening independent `.alloc dst2 tag2 objs2 scs2` instructions (`dst2 ≠ t`, `dst2 ∉ objs`, `t ∉ objs2`, `t ∉ scs2.map Prod.fst`), emitting compensating `rcDec oi 1` field drops at `rcDec t 1`.
   - Retires `UnboxElim`'s static-address `GhostRel` simulation lemmas in favor of the renaming-aware `GhostHoleRel n₀ σ g cell h1 h` (`HeapRel n₀ σ (h1.eraseCell g) h`), reusing `PerceusCancel.heapRel_congr_left` and `HeapRename`'s `RcStable` / `heapAlloc_rel` infrastructure.

---

## 2. Proved Core Contracts (Evidence Tier: `kernel-checked`, `[propext, Classical.choice, Quot.sound]`)

| Requirement | Declaration | Status |
|---|---|---|
| Layout-compatible reuse implies context-free `canReuseAny` and `slot ∉ objs` | `LeanNative.Transform.SinkBoxDrop.canReuseHint_implies_any`, `canReuseBox_implies_any`, `canReuseBox_not_mem_objs` | Proved (`kernel-checked`) |
| Context-free `sinkAnyDrop? = none` implies `sinkDrop? h = none` (`Eligible` completeness) | `LeanNative.Transform.SinkBoxDrop.sinkAnyDrop?_eqs`, `sinkAny_none_implies_sinkDrop_none`, `LeanNative.Transform.Eligible.PerceusReuse.complete` | Proved (`kernel-checked`) |
| `SinkBoxDrop` preserves `OmniEval` for every oracle and admission | `LeanNative.Proofs.Passes.SinkBoxDropProofs.sinkBoxDrop_passSound` | Proved (`kernel-checked`) |
| Both `.projObj` and `.projScalar` preserve pointer invariant `BoxInv` | `LeanNative.Proofs.Passes.DeadRel.containsBox_mem`, `boxInv_note`, `boxInv_noteOp`, `perceus_dsim` | Proved (`kernel-checked`) |
| Unique-slot & ownership simulations hold for general constructor FBIP reuse | `LeanNative.Proofs.Passes.PerceusUniq.perceus_usim`, `LeanNative.Proofs.Passes.Own.osim_rcDec`, `LeanNative.Proofs.Passes.InlOwn.optimizeModule_modRefinesOn_tag` | Proved (`kernel-checked`) |
| Bounded `dropTuple?` across `.alloc` implies `eliminateDeadTupleDrop?` | `LeanNative.Transform.UnboxScalarTuple.dropTuple_eqs`, `LeanNative.Proofs.Passes.UnboxElim.dropTuple_elim` | Proved (`kernel-checked`) |
| `GhostHoleRel` is `RcStable` and closed under independent `heapAlloc` | `LeanNative.Proofs.Passes.UnboxElim.ghostHole_init`, `ghostHole_look`, `ghostHole_rcStable`, `ghostHole_alloc` | Proved (`kernel-checked`) |
| Dead-tuple elimination across `.alloc` preserves `OmniEval` under `ExtRename` | `LeanNative.Proofs.Passes.UnboxElim.elim_sound_aux`, `elim_sound`, `LeanNative.Proofs.Passes.UnboxSim.sim_alloc` | Proved (`kernel-checked`) |
| Decision tracing produces the exact same transformed declaration `.1` as `runModule` | `LeanNative.Transform.Decision.PerceusReuse.traceDecl_fst`, `LeanNative.Transform.Decision.UnboxScalarTuple.traceDecl_fst` | Proved (`kernel-checked`) |

---

## 3. Ownership-Valid Positive Witnesses & Two-Sided `FALSE_GOAL` Regressions

### Positive Reachability Witnesses (`Wave7FbipUnboxWitness.lean`, `Wave7FbipUnboxTests.lean`)
- `fbip_cons2_fuses` & `fbip_cons2_preserves_readsKnown`: ownership-valid (`Own.okDecl = true`) 2-object constructor (`List.cons` / `Prod.mk`) projects both object fields, retains `tl` (`rcInc 3 1`), drops `x0`, runs pure scalar work, and fuses `rcDec 0 1 + alloc` into `.reuse 5 0 1 [1, 3] []`, passing `Own.okDecl`, `RtReads.readsKnown`, and `LLVMLower.lowerDeclChecked`.
- `fbip_rbnode_mixed_fuses`: ownership-valid (`Own.okDecl = true`) 4-object + 1-`UInt8` constructor (`RBNode.node`, 33 payload bytes) projects all 4 object pointers and byte offset `32`, retains the 4 child pointers, flips the color byte, and fuses into `.reuse 8 0 0 [1, 2, 3, 4] [(7, .i8)]`.
- `unbox_tuple_across_alloc_eliminates`: non-escaping 2-scalar tuple allocated before an independent constructor `.alloc` has both `.projScalar` reads forwarded to `.copy` and its `.alloc` + `.rcDec` eliminated across the intervening `.alloc`.

### Two-Sided `FALSE_GOAL` Regressions (`Wave7FbipUnboxWitness.lean`, `Wave7FbipUnboxTests.lean`)
- `rebound_word_not_reused` + `rebound_word_reuse_not_modRefines`: rebinding a known constructor variable `x0` to a scalar `.word` clears `x0` via `forget`; omitting `forget` fuses `rcDec 0 1 + alloc` into `.reuse`, violating `ModRefines` for every `ext : ExtOracle` because `heapRcDec` on `.word` succeeds while `heapReuse` on `.word` is stuck.
- `self_field_slot_not_reused`, `reserved_tag_not_reused`, `i1ScalarFieldRefModule`, and `pair64RefModule 2`: self-referential `slot ∈ objs`, reserved tags `tag ≥ 244`, `.i1` scalar fields, and 16-byte → 8-byte `isBox` shrinkage (`minBytes == 8` guard) are each independently refused.
- `escaping_tuple_in_alloc_not_eliminated` + `escaping_tuple_runModule_unchanged` + `elim_escaping_tuple_not_modRefines`: single-guard mutation linkage on `escapingTupleModule false` (`letLit 0 42; alloc 2 0 [] [(0, .i64)]; alloc 6 1 [2] []; rcDec 2 1; ret 0`, zero preceding `rcInc`): `UnboxScalarTuple.runModule` leaves the declaration unchanged **solely** because `objs2.contains 2 = true`, whereas omitting `!objs2.contains t` erases `alloc 2` and `rcDec 2 1` (`escapingTupleModule true`) and violates `ModRefines` for every `ext : ExtOracle`. The remaining three `.alloc`-crossing guards (`dst2 == t`, `objs.contains dst2`, `scs2.any (·.1 == t)`) are each exercised by independent `#guard`s in `Wave7FbipUnboxTests.lean`.

---

## 4. Scoped Completeness, Unchecked & Outside-Scope Items

- **Scoped completeness**: Soundness is proved relative to `LNIR0` `OmniEval` semantics (`ExtRename` / `ExtDead` / `RcFreeModule` in `PipelineRefines` and `PipelineUp`).
- **Unchecked**:
  - `Decision.*.traceDecl_fst` certifies transformed-declaration `.1` identity; reason-code attribution `.2` is executable-tested (`#guard`) rather than kernel-proved.
  - Projection-derived `!h.exact` hints establish compatibility with observed lower/upper bounds rather than exact runtime cell size; when an unprojected tail field makes the old cell larger than observed, `.reuse` counts as an applied IR rewrite while `lean_native_rt_reuse_or_alloc_ctor` safely falls back to allocation at runtime.
  - Preservation of `RtSim.readsKnown` (`tag < 244`) is enforced by `isCtorShape` and checked on concrete witnesses, not proved as a general theorem over `PerceusReuse.runModule`.
- **Outside scope**: Cross-`jp` cyclic loop-latch tuple unboxing (`stopped-at-join`) and interprocedural `call` escape analysis (`stopped-at-call`).
