REFUSE b67ad5b3

### Blocking finding (`DECIDE 4` & `DECIDE 5`)

- **Where:** [MeasureRuntimeCalls.lean](file:///tmp/wt-rt/verification/continuity/MeasureRuntimeCalls.lean#L88-L102) (`readBounds` entries `("lean_native_rt_array_get", 1)` and `("lean_native_rt_array_get_borrowed", 1)` and docstring lines 88–90), and the resulting `"39"` count in [map.json](file:///tmp/wt-rt/verification/continuity/map.json#L10788), [proof-continuity-map.md](file:///tmp/wt-rt/docs/proof-continuity-map.md#L1060), and the PR body (*"The 11 and the 9 use bounds for 39 C functions that were read in the code, not proved."*).
- **Why it is false in C (`ExtRaises` counterexample):**
  In Lean 4.37.1's [lean.h](file:///var/lib/sandboxed-node/caches/elan/toolchains/leanprover--lean4---v4.37.1/include/lean/lean.h#L1118-L1146), out-of-bounds `lean_array_get(def_val, a, i)` and `lean_array_get_borrowed(def_val, a, i)` are total (not C UB, unlike `lean_array_fget`) and execute `lean_inc(def_val); return lean_array_get_panic(def_val);`.
  In [object.cpp](file:///tmp/lean4371-rt/object.cpp#L115-L206) and [object.cpp](file:///tmp/lean4371-rt/object.cpp#L529-L531), `g_exit_on_panic` defaults to `false` and `g_panic_messages` to `true`, so `lean_array_get_panic` **returns `def_val`** (it does not terminate, so `Stops` does not apply) after calling `panic_eprintln` → `io_eprintln` → `lean_io_eprintln` → `lean_get_stderr()` → **`lean_apply_2(stderr.putStr, ...)`** on the message and each backtrace frame (also calling the compiled Lean function `lean_demangle_bt_line_cstr`).
  Because safe Lean code can set the thread-local `stderr` stream via `IO.setStderr` / `IO.withStderr` to a non-persistent `IO.FS.Stream` closure, one returning call to `lean_native_rt_array_get` or `lean_native_rt_array_get_borrowed` runs arbitrary closure code via `lean_apply_2`. Compiled with Lean 4.37.1 (`lean --c` + `leanc`):
  ```lean
  @[noinline] def get0 (a : Array Nat) : Nat := a[0]!

  def main : IO Unit := do
    let box : Array Nat := #[42]
    let sink ← IO.mkRef (#[] : Array (Array Nat))
    let s : IO.FS.Stream := {
      flush := pure (), read := fun _ => pure (ByteArray.emptyWithCapacity 0),
      write := fun _ => pure (), getLine := pure (String.ofList []), isTty := pure false,
      putStr := fun _ => sink.modify fun arr => (arr.push box).push box }
    let _ ← IO.setStderr s
    let n ← sink.get
    let v := get0 (Array.mkEmpty n.size) -- calls lean_array_get_borrowed(box(0), a, box(0))
    let held ← sink.get
    IO.println s!"ret={v}, copies={held.size}" -- prints: ret=0, copies=26
  ```
  All of `box`, `sink`, `s`, and the arguments `(0, #[], 0)` are non-persistent and reach no persistent object (`Outside Pers`), yet one returning call raises `box`'s reference count by `26 > 1` (or arbitrarily many `N`, including `≥ 2^31`, violating `Raises P 1 h h'`; and `putStr` can also store `IO.getStdout` into `sink ∉ P`, violating `Raises.free`).
- **What I would accept:**
  1. In [MeasureRuntimeCalls.lean](file:///tmp/wt-rt/verification/continuity/MeasureRuntimeCalls.lean#L88-L102), drop `"array_get"` and `"array_get_borrowed"` from `readBounds` and state why in the docstring:
     ```lean
     /-- How often a declared function raises the count of one object, for `ExtRaises`: read in `lean.h` and in `object.cpp` of Lean
     4.37.1 for every argument, not proved. `nat_mod` returns a large first argument again for the divisor 0, and `array_fget`
     returns an element with a new reference (out of bounds is undefined in C). Not here:
     - `array_get` and `array_get_borrowed`: out of bounds, `lean_array_get_panic` returns the default value after calling
       `io_eprintln` on the current `stderr` stream (`lean_apply_2`), which `IO.setStderr` can set to any closure.
     - `array_push`, `array_set`, `array_pop` and the like: a copy of a shared array takes a reference for each place where an
       object stands in it, so there is no bound for all arrays. `mk_array` takes as many as the array is long.
     - `apply_*` and the functions that stock Lean compiles (`l_*`): not read.
     - `get_stdout`, `get_stderr` and the constants (`__lnir_const_*`): they return a persistent object, so no bound is right. -/
     def readBounds : Bounds :=
       (["nat_add", "nat_sub", "nat_mul", "nat_div", "nat_shiftr", "nat_log2", "nat_dec_eq", "nat_dec_lt", "nat_dec_le",
         "uint32_to_nat", "uint64_to_nat", "uint64_of_nat", "usize_of_nat", "box", "unbox", "is_scalar",
         "ctor_set", "ctor_set_uint8", "ctor_set_uint32", "ctor_set_uint64", "array_size", "array_get_size",
         "array_fget_borrowed", "array_uget_borrowed", "mk_empty_array_with_capacity", "sarray_size", "byte_array_size",
         "byte_array_fget", "string_append", "string_push", "string_length", "string_utf8_byte_size", "string_hash",
         "string_dec_eq", "string_to_utf8"].map (s!"lean_native_rt_{·}", 0)) ++
       (["nat_mod", "array_fget"].map (s!"lean_native_rt_{·}", 1))
     ```
  2. Update `"39"` to `"37"` in the PR text (`"The 11 and the 9 use bounds for 37 C functions that were read in the code, not proved."`) and in [map.json](file:///tmp/wt-rt/verification/continuity/map.json#L10788) (`"and 11 with bounds for 37 declared functions. **These bounds are read in the C code, not proved.**"`) and regenerate [proof-continuity-map.md](file:///tmp/wt-rt/docs/proof-continuity-map.md#L1060). None of the functions passing `countsOK` in the 24 benchmark programs calls `array_get` or `array_get_borrowed`, so all table counts (`82, 46, 32, 25, 21, 17, 11, 9`) remain unchanged.

---

### Answers to `DECIDE 1`–`5`

1. **`RtLaws`, `ExtRaises`, `ExtTags` vs. C (`lean.h`, `RuntimeAbi.lean`, `lean_native_rt.c`, `object.cpp`):**
   Every field of `RtLawsOn` in [RtLaws.lean](file:///tmp/wt-rt/LeanNative/Proofs/Lowering/RtLaws.lean#L138-L183) matches its signature in [RuntimeAbi.lean](file:///tmp/wt-rt/LeanNative/Backend/RuntimeAbi.lean#L25-L190) and holds of the 64-bit single-threaded C runtime across all six probes under the `Rel` constraints documented in `map.json` (`rt-counts`, `rt-exclusive`, `rt-box`):
   - *Freed cells:* excluded in `inc`/`dec`/`get`/`getScalar`/`tag`/`exclusive`/`ctor` by `h.lookup? a = some _` (or `valWellFormed`), in `isScalar` by `h.isLive a = true`, and in `LiveInj` by restricting pointer injectivity to live cells (allowing C allocator reuse of freed blocks).
   - *Persistent (`m_rc == 0`) & MT (`m_rc < 0`) objects:* `CountsAgree Pers` keeps `rc < 2^31` (preventing signed 32-bit overflow into negative MT sticky counts) and `Pers a → 2 ≤ rc` (preventing `dec` or `reuse` from dropping a persistent cell to `rc = 1` where `is_exclusive_obj` would disagree); MT objects and external/promise/task finalizers are explicitly excluded from `Rel`.
   - *Big `Nat`s, borrowed parameters, scalar fields, tagged pointers:* `box` requires `< 2^63`; `unbox`/`unbox32` exclude pointers; `tag` truncates immediates to 32 bits (`i32.clamp`), matching `(unsigned)lean_unbox(o)`, while `rtCode` rejects `default` branches on `.obj` `cases`; `is_exclusive_obj` checks `!lean_is_scalar(a0)` first; `get`/`getScalar`/`ctor` require `CtorObj` (`tag < 244`), `objs.length < 256`, `scBytes scs < 1024`, and `scAligned`. `ExtRaises` ([RtCounts.lean](file:///tmp/wt-rt/LeanNative/Proofs/Lowering/RtCounts.lean#L85-L89)) and `ExtTags` ([RtReads.lean](file:///tmp/wt-rt/LeanNative/Proofs/Lowering/RtReads.lean#L64-L67)) are sound schema definitions (with the 37 remaining functions in `readBounds` satisfying both).
2. **Joint satisfiability (`say_emitted`, `pair_emitted`):**
   Verified non-vacuous and pure-kernel (`AxiomAudit.lean` passes on all 2,853 theorems): [RtWitness.lean](file:///tmp/wt-rt/LeanNative/Proofs/Continuity/RtWitness.lean#L430-L469) (`say_emitted`, `say_runs`) and [RtCountWitness.lean](file:///tmp/wt-rt/LeanNative/Proofs/Continuity/RtCountWitness.lean#L81-L115) (`pair_emitted`) have zero open hypotheses and instantiate `pipeline_emit_llvm_rt_from` and `pipeline_emit_llvm_rt_counts` on concrete functions calling `get_stdout` and `string_append`.
3. **Premises in the map & linked-program disclaimer:**
   Verified mechanically (`proof_map.py --check` and `proof_map.py --check-premises` pass over 37 edges, 168 theorems, 681 premises): every premise of `pipeline_emit_llvm_rt_from` ([RtEmit.lean](file:///tmp/wt-rt/LeanNative/Proofs/Continuity/RtEmit.lean#L188-L212)) and `pipeline_emit_llvm_rt_counts` ([RtCount.lean](file:///tmp/wt-rt/LeanNative/Proofs/Continuity/RtCount.lean#L107-L132)), including every unbundled field of `RuntimeLawsFrom` and `RtLawsOn`, is recorded in [map.json](file:///tmp/wt-rt/verification/continuity/map.json). The PR text, [WAVE2B_PASSES_EQUIV_OPTIMIZE.md](file:///tmp/wt-rt/SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md#L74), and [map.json](file:///tmp/wt-rt/verification/continuity/map.json#L10768) all state clearly that no `Rel` is defined for the C runtime and no theorem yet applies to a linked program.
4. **`rtEmitOK`, `countsOK`, `readsOK`, `MeasureRuntimeCalls.lean`, and `readBounds`:**
   - `rtEmitOK`, `countsOK`, and `readsOK` decide what their docstrings claim (**non-blocking:** `rtModOK` / `RtEmit`'s module docstring omits mentioning the `!d.name.startsWith "lean_native_rt_"` and `Nodup` guards that `rtEmitOK` also enforces; [map.json](file:///tmp/wt-rt/verification/continuity/map.json) `rt-emit-ok` states them).
   - `MeasureRuntimeCalls.lean` is consistent with the theorems' decided premises (whenever `boundRead.isSome` holds, `W := findBounds opt readBounds T` covers all of `T` and all callees in `sig` are in `readBounds`, so `readsOK opt readBounds W` equals `reads`; and `map.json` explicitly notes that `looksAtAddresses` does not filter `lean_obj_once` constants). Re-running `MeasureRuntimeCalls.lean` reproduced every table figure (`688/618/26/82/157/46`, `215/209/13/32/46/25`, `182/178/8/21/36/17`, `81/79/0/11/19/9`, and `58`).
   - In `readBounds`, 37 of the 39 bounds are right in C; `lean_native_rt_array_get` and `lean_native_rt_array_get_borrowed` are wrong (**blocking**, above).
5. **Truth of PR text, spec card, and map:**
   Aside from the `"39"` bound claim tied to the blocking finding above, every sentence in the PR text, [WAVE2B_PASSES_EQUIV_OPTIMIZE.md](file:///tmp/wt-rt/SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md), [map.json](file:///tmp/wt-rt/verification/continuity/map.json), and [proof-continuity-map.md](file:///tmp/wt-rt/docs/proof-continuity-map.md) is true and no stronger than the Lean statements.