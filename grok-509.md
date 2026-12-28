The PR adds runtime-call theorems under assumed C laws. I'll check those laws against lean.h and the ABI table.
Laws and ABI are in. Next I'll compare the assumed semantics with lean.h and the C shims.







The shim `is_exclusive_obj` disagrees with lean.h. I'll read the reuse path and the LNIR0 primitives next.
`is_exclusive_obj` returns 0 on a scalar, while `lean.h` returns 1. I'll check whether the law is stated over the shim or over `lean.h`.



The shim returns 0 for a scalar; `lean_is_exclusive_obj` returns 1. I'll check the lowering and whether the law is reachable.








The map's exclusive-object law looks stronger than the shim. I'll read that law and the C for the counted functions.









`nat_mod` and the array getters may increment a shared argument. I'll check the big-Nat paths and the string functions next.











The runtime C sources aren't in the toolchain. I'll check the repo and the witness that the premises can be met together.
The witness is concrete. I'll look up the big-Nat and string implementations that the bounds claim to cover.






`lean_array_get_panic` calls `lean_panic_fn`. I'll read that next — the bound of 1 may be wrong there.


The out-of-bounds path increments the default and then panics. I'll check whether panic can return, and what the other getters do.
`lean_array_get` increments the default before panicking, and panic can return. I'll confirm `lean_internal_panic` and the spec card.
`lean_array_get` increments the default and then panics, and panic can return. I'll confirm the spec card's claim about the bounds and check the remaining getters.
The bounds claim is the remaining risk. I'll check the three array getters and `nat_mod` against the C, and the `rt-counts` law against freeing.
The deletion path is the risk. I'll read the rest of `lean_del_core_other` for objects the model can't free.
Freeing a thunk, task, promise or external object runs code the heap model doesn't have. I'll check whether the law and the map actually say that.
The map already names the freeing cases. I'll check the two end theorems' premises against the map, and the scalar-field law.


## Objective
- Independent review of Lean proof PR #509 at head `b67ad5b3c38e6dffa954fc89054e49280fc4eb0f` (base #508 `0ef3604a`). First line of the review answer must be exactly `APPROVE b67ad5b3` or `REFUSE b67ad5b3`. Question: do the assumed runtime laws and end theorems match real C and the PR text?

## Important Details
- Worktree `/tmp/wt-rt`. Review only `git diff 0ef3604a b67ad5b3`. Reviewer name `grok`. Proof-only; did not write the PR.
- Brief `/tmp/rev509.txt` (truncated in the read). Decide: (1) `RtLaws` / `ExtRaises` / `ExtTags` true for every admitted argument vs toolchain `lean.h` and `LeanNative/Backend/RuntimeAbi.lean`; three laws already repaired (array field 0 is size, ctor tag 244, no array-cell reuse) — hunt a fourth among freed cells, persistent/MT objects, big Nats, borrowed params, scalar fields, tagged pointers; (2) premises jointly satisfiable (`say_emitted`, `pair_emitted`) or empty; (3) `pipeline_emit_llvm_rt_from` and `pipeline_emit_llvm_rt_counts` name every map premise, and text says no theorem applies to a linked program; (4) `rtEmitOK` / `countsOK` / `readsOK` match docstrings and `MeasureRuntimeCalls.lean` (`readBounds` was cut off in the brief).
- PR text: 24 `benchmarks/ordinary` programs, `main` reaches 81 fns; `rtEmitOK` 79, plus `countsOK` 11, plus `readsOK` 9. Without bounds for 39 C fns, 11 and 9 become 0. 58/79 raise a count in a loop/recursion so `countsOK` refuses them. Laws assumed, proved only for a model. `ReadsCtors` is a new premise; laws speak only about constructor objects.
- Toolchain `lean.h`: `/var/lib/sandboxed-node/caches/elan/toolchains/leanprover--lean4---v4.37.1/include/lean/lean.h`. No `object.cpp` in the toolchain. C bodies read from `/tmp/lean4371-rt/object.cpp` (also `/tmp/leansrc/src/runtime/object.cpp`). Confirm that tree is 4.37.1 before relying on it.
- `Safe` docstring (`RtLaws.lean`): counts `< 2^31` and persistent cells have rc ≥ 2. Real `lean.h` uses sticky rc: `LEAN_RC_STICKY = INT_MIN + 0x10000000`, `LEAN_RC_STICKY_DROP = INT_MIN + 0x20000000`; persistent objects are not counted; MT objects exist. `heapRcInc` (`HeapAndPrim.lean`) is unlimited `o.rc + n`.
- Shim vs header: `lean_native_rt_is_exclusive_obj` (`runtime/lean_native_rt.c:207`) is `(!lean_is_scalar(a0) && lean_is_exclusive(a0)) ? 1 : 0` (scalar → 0). Lowering emits that shim (`LLVMLower.lean` `emitRtCall ... "lean_native_rt_is_exclusive_obj"`), not `lean_is_exclusive_obj`. `lean_is_scalar` is LSB tag (`lean.h:366`).
- Panic can return: `lean_panic_fn` (`object.cpp:203-206`) calls `lean_panic_impl` then `lean_dec(msg)` and `return default_val`. `g_exit_on_panic` defaults false; abort only if `LEAN_ABORT_ON_PANIC`. `lean_internal_panic` is `LEAN_NORETURN` and always `exit`s; `lean_panic_fn` is not.
- `lean_array_get_panic` (`object.cpp:529-530`) is `lean_panic_fn(def_val, lean_mk_ascii_string_unchecked(...))`. `lean.h` `lean_array_get` / `lean_array_get_borrowed` call it on OOB (`~1118-1145`). In-bounds `lean_array_get` does `lean_array_get_core` then `lean_inc`. `lean_panic_fn_borrowed` (`:209-211`) `lean_inc`s the default then calls `lean_panic_fn`.
- `readBounds` (`MeasureRuntimeCalls.lean:98`) is the unproved table behind the 11/9 counts. Map trust row `counts-agree` says those 39 bounds were read from C, not proved. `pair_emitted` uses `grow = [("lean_native_rt_string_append", 0)]` and claims every premise of `pipeline_emit_llvm_rt_counts`.
- `lean_string_append` (`object.cpp:2234`) on non-exclusive `s1` calls `lean_copy_string_nonlinear` → `lean_copy_string` → `lean_dec_ref(s)` (dec, not inc). `lean_string_hash` does not inc. `lean_nat_big_*` / `lean_nat_log2` / `lean_uint64_of_big_nat` allocate or return scalars; they do not inc the mpz argument in the snippets read. `lean_nat_big_shiftl` / large `shiftr` call `lean_internal_panic` (noreturn).

## Work State
### Completed
- Diff stat and PR body read. Skills `formal-specs` and `lean-builds` loaded; no `turbo-lean check` / kernel gate run.
- Located end theorems: `pipeline_emit_llvm_rt_of` / `pipeline_emit_llvm_rt_from` in `LeanNative/Proofs/Continuity/RtEmit.lean`; `countsOK`, `readsOK`, `pipeline_emit_llvm_rt_counts` in `RtCount.lean`; `say_emitted` in `RtWitness.lean:469`; `pair_emitted` in `RtCountWitness.lean:78`. `rtEmitOK` at `RtEmit.lean:50`.
- `readsKnown` (`RtReads.lean`) refuses proj/reuse unless the var is in `X` (cases/alloc, tag `< 244`). `incs` (`RtCounts.lean`) sums `rcInc` and refuses loops/recursion that inc. Docstrings match those checks at the level read.
- Map rows `runtime-calls`, `counts-agree`, `object-kinds` and edge `heap` exist. PR body and spec card say C is not proved to meet `RtLaws` and no linked-program theorem. `RtCountWitness.pairDecl` is a concrete `string_append` + `rcInc` + `alloc` witness; `say` is refused by the count check because it returns a stream.
- Spec card `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md:27` states `pipeline_emit_llvm_rt_from` needs `Keeps Safe` and `ReadsCtors`, and `pipeline_emit_llvm_rt_counts` replaces them with `countsOK`, `readsOK`, `ExtRaises`, `ExtTags`.

### Active
- Verdict not written. Strongest open defect: `readBounds` / `ExtRaises` for array getters. OOB `lean_array_get` reaches `lean_panic_fn`, which can return after touching rc (`lean_inc` on the borrowed panic path; owned path returns `def_val` after dec of the message). A bound that treats OOB as `Stops` (no answer) or that under-counts incs is false for an admitted argument. In-bounds get incs the element once.
- Second open defect: scalar `is_exclusive`. Shim returns 0 for a tagged scalar; header `lean_is_exclusive_obj` treats scalars as exclusive. Need the actual `RtLaws` clause for `lean_native_rt_is_exclusive_obj` / `isShared` and whether it quantifies over scalars.
- `RtLaws.lean`, `RtModel.lean`, `readBounds` body, and `ExtRaises`/`ExtTags` statements were only partly read (files truncated in the tool output). Full law fields still need a line-by-line compare.

### Blocked
- (none) — no kernel failure. `object.cpp` is not in the Lean 4.37.1 toolchain tree; version of `/tmp/lean4371-rt/object.cpp` was not checked against that header.

## Next Move
1. Read `readBounds` in `verification/continuity/MeasureRuntimeCalls.lean:98` and the `RtLaws` / `ExtRaises` clauses for `lean_native_rt_array_get`, `array_get_borrowed`, `array_fget`, `array_uget_borrowed`, `is_exclusive_obj`. Compare each admitted argument with `lean.h` ~1040-1145 and `object.cpp` `lean_array_get_panic` / `lean_panic_fn`.
2. If a bound says OOB does not return, or caps incs below the inc-then-return path, or `is_exclusive` on a scalar disagrees with the emitted shim, answer `REFUSE b67ad5b3` and name that law. Otherwise finish items 2-4 (premise names vs `map.json` laws `rt-*`, `say_emitted`/`pair_emitted` not contradictory) and only then `APPROVE`.

## Relevant Files
- `/tmp/rev509.txt`: review brief
- `/tmp/wt-rt/LeanNative/Proofs/Lowering/RtLaws.lean`: assumed C laws, `Safe`, `Stops`, `CtorObj`
- `/tmp/wt-rt/LeanNative/Proofs/Lowering/RtReads.lean`: `readsKnown`, `ExtTags`, `param_read`
- `/tmp/wt-rt/LeanNative/Proofs/Lowering/RtCounts.lean`: `incs`, `keeps_of_incs`, `loop_leaves`
- `/tmp/wt-rt/LeanNative/Proofs/Continuity/RtEmit.lean`: `rtEmitOK`, `pipeline_emit_llvm_rt_from`
- `/tmp/wt-rt/LeanNative/Proofs/Continuity/RtCount.lean`: `countsOK`, `readsOK`, `pipeline_emit_llvm_rt_counts`
- `/tmp/wt-rt/LeanNative/Proofs/Continuity/RtWitness.lean`: `say_emitted`
- `/tmp/wt-rt/LeanNative/Proofs/Continuity/RtCountWitness.lean`: `pair_emitted`, `grow` for `string_append`
- `/tmp/wt-rt/LeanNative/Proofs/Continuity/RtModel.lean`: model the laws are proved for
- `/tmp/wt-rt/verification/continuity/MeasureRuntimeCalls.lean`: `readBounds`, coverage script
- `/tmp/wt-rt/verification/continuity/map.json`: edge `heap`; trust `runtime-calls` (~10764), `counts-agree` (~10784), `object-kinds` (~10798); laws `rt-emit-ok`, `counts-ok`, `reads-ok`
- `/tmp/wt-rt/SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`: human claim of what the theorems say
- `/tmp/wt-rt/runtime/lean_native_rt.c`: shims, especially `is_exclusive_obj` at line 207
- `/tmp/wt-rt/LeanNative/Backend/RuntimeAbi.lean`: ABI table
- `/tmp/wt-rt/LeanNative/Backend/LLVMLower.lean`: which shim is emitted (~697-764, `is_scalar` ~993)
- `/tmp/wt-rt/LeanNative/Semantics/HeapAndPrim.lean`: `heapRcInc` / `heapRcDec` / `evalPrimOp` / `projObj`
- `/var/lib/sandboxed-node/caches/elan/toolchains/leanprover--lean4---v4.37.1/include/lean/lean.h`: real rc, scalar, array, nat inline API
- `/tmp/lean4371-rt/object.cpp`: `lean_panic_fn`, `lean_array_get_panic`, big-nat and string bodies

I'll compare `readBounds` and the exclusive/array laws against the 4.37.1 header and C bodies.

The bound comment treats OOB array gets as returning the default with a new reference. Checking whether C actually increments, and whether `ExtRaises` counts that.
OOB `lean_array_get` increments the default, then panics and still returns it. Checking whether `ext` for that symbol is allowed to return, and what the shim does.
The bound of 1 is about reference counts, not whether the call returns. Checking `isShared` on scalars and sticky counts next.
`isShared` treats a scalar as shared, matching the shim. Checking whether a persistent object (rc 0) is called exclusive, and whether `readBounds` undercounts an in-bounds get.
`CountsAgree` treats rc 0 as exclusive. Checking whether the exclusive law is only stated for `Safe` heaps, and what `lean_is_st` does at rc 0.
The exclusive law is not gated by `Safe`. A persistent cell has rc 0; LNIR0 then says exclusive, C says shared. Checking whether a theorem can start from such a heap.
The exclusive premise applies to every related heap, including a persistent cell with count 0. Checking the map's statement of that law and `lean_is_st`.
The map's own text of `rt-exclusive` misses rc 0. Checking whether a related heap can hold a persistent cell with count 0.
The exclusive law is not restricted to `Safe` heaps, and `CountsAgree` allows rc 0. Checking whether a related heap can actually contain one.
`Holds` encodes any heap, including rc 0. Checking the exclusive clause of `model_laws` to see whether that heap is admitted.
`Holds` relates any heap, including one with a persistent cell at rc 0. The exclusive law is proved for that relation with no `Safe` check.
REFUSE b67ad5b3

`RtLaws.exclusive` (`RtLaws.lean:143`) is not gated by `Safe`. `evalPrimOp .isShared` is false exactly when `rc = 1` (`HeapAndPrim.lean:238`), so a live cell with `rc = 0` is exclusive. The shim returns 0: `!lean_is_scalar && lean_is_exclusive` (`lean_native_rt.c:207`), and `lean_is_exclusive` is false unless `lean_is_st` (`lean.h:783`), i.e. `m_rc > 0` (`lean.h:642`). A persistent object is `m_rc == 0` (`lean.h:647`). `CountsAgree` (`RtCount.lean:47`) allows that cell when it is not in `Pers`. `model_laws` proves the law for `Holds`, which encodes such a heap. The map's own text of `rt-exclusive` (`map.json:3228`) only excludes MT rc 1 and a persistent object given rc 1.