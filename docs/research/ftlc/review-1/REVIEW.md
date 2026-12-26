# FTLC at 2233c557: five topics for F3, F4 and F5
All FTLC paths are below `src/`. lean-native paths are at cabc1177. **[run Rn]** = checked by a run, number in `runs/run.sh` and `runs/output.txt`. **[read]** = read in the source, not run. Ranked advice for F3, F4 and F5 is at the end.

## 1. Decisions and refusals
**How it works [read].** A global switch `Facts::on` (`ir/facts.h`) turns recording on. Two passes report: the inliner (`ir/inline.cpp:1978-2118`, `:2228-2238`) and the vectorizer (`ir/vectorize.cpp:468`, `:3915`, `:4115`, `:4317`). `driver/facts.cpp:278-396` writes, per function: IR size before and after, code bytes, frame bytes, spill slots, inlined calls, remaining calls with a reason, loops with a reason, and whether it may throw, allocate or make a system call.

**What stays silent [read].** Every other pass: ranges, scalar replacement, promotion, bit loops, loop constants, unrolling, unswitching. Limits that are hit (block counts, round counts) are not reported either. Nobody counts "sites considered", so a refusal rate cannot be computed.

**What is lost with facts on [read].** `memo_lookup` returns at once (`ir/pipeline.cpp:901`), `identical_functions` is not called (`:1090`), the function memo is not set up (`driver/main.cpp:3257`), the result cache is bypassed (`:3474`), and debug lines are switched on (`:3194`). So the compile path measured is not the one used normally. For one program with two identical functions the linked file was the same byte for byte **[run R3]**. That is one example, not a proof.

**Simpler than LLVM.** One JSON per compile with a fixed set of keys, instead of a stream of free remarks per pass. The effect facts (may throw, allocates) are in the same file.

**Flaws**
1. Refusals are stored under callee name + line (`driver/facts.cpp:68`, `:122`, `:136`); the last one wins. Two calls to `h` on one line are both reported "cold call site (289 > 32)". With a line break between them the first is reported "callee too large (289 > 60)" **[run R1]**. The record must be keyed by the site itself.
2. Reasons are worked out a second time beside the pass: `counted_loop_reason` (`facts.cpp:82-93`), `fallback_reason` (`:96-110`, last case "not considered by the inliner ..."). Such copies drift [read].
3. "in the caller's call cycle" is recorded before the decision (`inline.cpp:1979`); that call can still be inlined further down [read].
4. At `-Os` a later test turns a yes into a no after the record was made (`inline.cpp:2240-2243`), so this refusal has no reason of its own [read; my input for it (R2) was inlined at `-Os` too and did not reach the case].
5. Reasons are free text. Only `SizeRefusal` has fields, and it is turned into text at once (`facts.cpp:125-137`).
6. The loop list is made late (`pipeline.cpp:415`) and only for x86 vector targets. Loops removed earlier never appear [read].

## 2. GATED, skipped, attempt, verify_memos
**How it works [read].** `GATED(want, call)` (`ir/pipeline.cpp:142-146`) runs a pass only if a cheap test `want` holds. Otherwise `skipped` (`:94-101`) does nothing, unless checking is on; then it runs the pass anyway and stops the compiler if the pass reported or made a change.

| Check | Build | Switched on by | What it catches |
|---|---|---|---|
| `skipped` | every build | `FTLC_VERIFY_MEMO` | the gate said no, the pass did change something |
| `attempt` (`:126-141`) | `FTL_CHECKED` only | always there | the pass said "no change" but changed the function |
| `attempt`, other direction | `FTL_CHECKED` only | `FTLC_PASS_CLAIMS` | said "changed" but nothing changed; printed only |
| copies of identical functions (`:1106-1109`) | every build | `FTLC_VERIFY_MEMO` | the code of the copy differs |

By default a release build checks none of this. `skipped` compares a 64-bit `fingerprint` (`:79-93`) that leaves out predecessor lists, alias tags, alignment, block flags and function fields. `attempt` exempts `collapse_nests` (`:128`). All of it tests the inputs seen; it proves nothing about others.

**Flaw, confirmed [run R4].** With `FTLC_VERIFY_MEMO=1`, `-O1`, `-O2` and `-O3` pass, but `-Os` ends with "internal compiler error: main: unroll_loops(f, fold_copies) changed what its gate skipped". Cause: `pipeline.cpp:432` hands the check a constant `false` when `level >= 3` fails. The check means "the pass would do nothing"; here it means "we do not want the pass". The checked build passes on three programs at `-O2` and `-Os` without that variable **[run R5]**.

**Sharing identical functions [read].** `same_body` (`:845`) compares exactly. Function properties go through `facts_key` (`:789-817`), a list written by hand and compared only as a 64-bit hash. The field `low_isa` is not in it, though the key of the function memo has it (`arch/x64/codegen.cpp:8389`). I tried to turn this into wrong sharing with a multiply-add and with a block copy and **did not succeed** [run R11]. Treat it as a weakness of the method, not as a bug found.

**Bounds [read].** Simplification rounds 8, 4 or 2; range folding in `cleanup_function` only up to 128 blocks (`:179-183`); a second value numbering up to 48 blocks (`:358`); counting loops 8 rounds (`:322`). `loops` is computed once (`:317`) and used to the end.

**Simpler than LLVM.** The test sits in one line beside the call; no pass manager. **Weaker than what we can do:** a theorem `eligible d = false -> pass d = d` covers every input and costs nothing at run time.

## 3. Epochs and invalidation [read, all of it]
**How it works.** The edge lists of a block are a type of their own; any change of an edge raises `cfg_epoch` (`ir/ir.h:614-619`). Block order, dominators and loop depth each remember the epoch they were computed at. "Still valid" is an equality of two numbers (`ir/cfg.cpp:219-251`). No pass declares what it preserves.

**Checks.** With `verify_enabled()` an analysis that counts as current is computed again and compared (`cfg.cpp:219-229`). `ir_epoch` and the per-instruction stamps do nothing in a release build (`ir.h:588-626`); they only serve the checked build, which stops if an instruction changed without going through the edit functions.

**Invariant.** Every edge change goes through the edge type. **Weak spots:** passes that set the stamp or `idom`/`rpo` by hand after an edit (`licm.cpp:494-508`, `cfg.cpp:517-518`, `promote.cpp:434-436`, `loadpromote.cpp:381-382`, `jumpthread.cpp:672`), and `dominates()`, which never asks whether its tree is current.

**Facts about values are never kept between passes.** Ranges are computed again each time. FTLC compiled its own source in 3.26 s here, with that design. This does not show the share of ranges in it.

**Simpler than LLVM.** `PreservedAnalyses` needs each pass to say what it keeps, and a wrong claim is a miscompile. Here a forgotten claim cannot happen, only an edit past the interface.

**For Lean.** Our passes are functions from term to term. A fact computed inside a pass about its own input cannot be stale. Epochs solve a problem of in-place editing that we do not have.

## 4. Ranges (`ir/ranges.cpp`)
**How it works [read].** `induction_range` (`:26-80`): a loop variable with two incoming values, a constant-sign step and a bound tested at the back edge gets an interval; that the next step does not wrap is checked in 128-bit arithmetic. `exact_range` (`:81-97`) gives up if a result does not fit. `fold_ranged_checks` (`:100-249`) folds decided compares in one pass. `fold_loop_bound_compares` (`:281-346`) handles one relation: step 1, signed `<`, guarded on entry, so `i < n` and `i >= start` hold in the loop.

**C rules used.** For the interval part none: wrapping is excluded by arithmetic. `lo_step3_signed` keeps its test, which gcc folds only because signed overflow is undefined (with `-fwrapv` gcc and clang keep it too) **[run R6]**. For `i < n` with step 1 no rule is needed: from `i < n` it follows that `i + 1 <= n`, so it cannot wrap.

**What it decides [run R6].** Each loop holds one redundant test.

| Test in the loop | FTLC | gcc -O2 | clang-18 -O2 |
|---|---|---|---|
| signed `i < n`, test `i >= start` | removed | removed | removed |
| the same, unsigned | **kept** | removed | removed |
| array check: `(unsigned)i >= (unsigned)n` in `0 <= i < n` | **kept** | removed | removed |
| the same, step 2 | kept | kept | removed (kept with `-fwrapv`) |
| step 3, signed, test `i >= start` | kept | removed (kept with `-fwrapv`) | removed (kept with `-fwrapv`) |
| step 3, unsigned (can wrap) | kept, rightly | kept | kept |
| counting down from n-1 | kept | kept | removed |
| constants 0..1000 against 1024 | removed | removed | removed |
| the same, exit test `i != 1000` | kept | removed | removed |
| nested, `30*i + j` | removed | removed | removed |
| `(i >> 1) >= 512` | kept | removed | removed |
| `i < 1000`, then `i >= 1024` | removed | removed | removed |
| `i < 1000`, then `i + 8 >= 1024` | kept | removed | removed |

**Flaws.** The most common array check is not covered. No shift, remainder or select; no narrowing of a derived value after a branch. Several partial engines overlap (`ranges.cpp`, `known_umax` and `RangeMeet` in `util.h:333-390`, dominated branches), so what is known depends on who asks.

**Simpler than LLVM.** One file of 389 lines, no symbolic expressions. The relation `p < n` as a pair of names is the useful idea.

## 5. Scalar replacement
**`promote_allocas` (`ir/mem2reg.cpp`) [read].** Ordinary SSA construction, no size limit. A slot is refused without a word if its address is used in any other way (`:44-72`). Reading before writing gives 0 (`:168-175`): C calls that undefined; in Lean such a read cannot be written.

**`sroa` (`ir/memory.cpp:1283`) [read].** Candidates are locals up to `split_local_max` = 256 bytes, or 17 to 512 bytes for vectors (`:526-530`). One use that is not a load or store marks the **whole** object (`:550-566`). Overlapping fields are refused, except what `widen_slices` (`:862`), `split_mixed_width_accesses` (`:899`) and `cut_copy_chains` (`:1120`) repair. An index that varies is allowed if its range is known, or if `array_extent` (`:499`) may assume C's rule that an index stays inside its array. Lean gives no such rule: a proved bound is needed.

**`promote_loop_memory` (`ir/promote.cpp`) [read unless marked].** Load before the loop, keep in a register, store at the exits. Limits: 128 blocks (`:49`), 200 memory operations (`:87`), 8 places per loop, 3 if the loop has calls to write back for (`:11-12`). It relies on alias rules by type (`:333-338`) and on the absence of data races.

**`scalarize_small_locals` (`pipeline.cpp:213`)** skips if all small locals escape (`:189-211`, at most 16); this skip is checked in the same way as in topic 2.

**Runs**
- Three fields in a loop go to registers completely. The same function with one escape on a path that is almost never taken keeps the object, 3 loads and 5 stores for all paths **[run R7]**.
- A 264-byte object is also removed completely, although 256 is the limit in `sroa`; some other pass does it **[run R7]**. Do not quote 256 bytes as the limit of the compiler.
- The 128-block limit is real: with 123 blocks the running sum is stored once after the loop, with 131 blocks it is loaded and stored in every iteration **[run R8]**. A size limit that switches off in silence like this is a reason for F3's records.

**Two facts that help beyond the five topics.** A bit loop on 0 stays endless (`ir/bitloop.cpp:109-121`): x = 0 still ran after 3 s, x = 64 gave 6 **[run R9]**. So no "loops must end" rule is used there. The closed form of a counting loop is right for 2^32 rounds (start = bound, exit test `!=`): 12884901888 as expected **[run R10]**.

## Ranked advice
Numbers are hypotheses to refute, not results.

### F3
1. **Take the shape, not the code: a refusal is data at the place of the decision.** One function returns result and record; the ordinary pass is its first component. Key = declaration + position in the term, never name + line (flaw 1.1).
   *Correct if* projection gives the ordinary pass. *Theorem:* `(passRec d).1 = pass d`, then as `optimizeModuleCore_eq` (`Transform/Pipeline.lean:79`). *Assumed:* the JSON writer. *Refuse:* applied + refused + not eligible unequal to considered. *Planted fault:* two sites in one declaration with different reasons must both appear.
2. **Take the gate, but as a theorem:** `eligible d = false -> pass d = d`. Keep a separate outcome "switched off by policy"; mixing the two is FTLC's confirmed error (2). *Easy cases:* `copy-forward` without any `.copy`; `nat-countdown-spec` already is an if on `enabled`. *Trap:* `unbox-scalar-tuple` also deletes `rcDec x 0` (`UnboxScalarTuple.lean:150`), so a test that looks only for `box` and `alloc` is incomplete. Give that as the counterexample or add the case.
   *Planted fault:* leave the `rcDec x 0` case out; the proof must fail. *Refuted if* less than 30 % of pass time is saved on large modules.
3. **Report limits.** A limit that is hit is a refusal with `size` and `limit` as numbers (see R8).
4. **Avoid:** reasons worked out in a second place; records that change the compile path; a hash as evidence that nothing changed.

### F4
1. **Start with the relation `i < n`, in the unsigned form.** It is the ordinary array check, and FTLC does not decide it (R6). Certificate: loop variable, start, step 1, bound `n`, unchanged in the loop. The checker looks at entry and back edge. *Theorem:* if `start < n` on entry and the back edge is taken only if `i + 1 < n`, then `i < n` in every reachable body state, for every width; from `i < n` no wrap follows. *Refuse:* bound changed in the loop, step 0, step 2 without a no-wrap condition, second back edge, array shortened. *Planted fault:* use `<=` for `<`.
   *Hypothesis:* at least half of the checks left in user loops are of this kind; your count in out/1 decides.
2. **Then constant intervals with exact arithmetic**, as `induction_range` and `exact_range`: compute in `Int`, accept only if the result fits the width. No C rule is used, so it carries over. `BitVec w` with one proof for 8 to 64 bits.
3. **Then the cheap gaps that gcc and clang close:** exit test `!=` (only if the bound is reached exactly), `>>`, `i + c` after a branch.
4. **Recompute facts, never carry them.** FTLC does so too. Epochs are not needed (topic 3).
5. **Reuse:** `Analysis/AiPcc.lean` is sound but no file in `Transform/` or `Driver/` names it (searched `AiPcc`, `Tnum`, `StridedCong`); `wordBits := 64` is fixed at `:25`.
6. **Avoid:** several range engines side by side; the signed-only relation.
7. **Before you build:** LLVM removes many of these checks after our lowering. Count what is left after `-O3`, as your brief says.

### F5
1. **Cheap first step: keep scalar fields across calls and releases.** `UnboxScalarTuple.lean:145-158` empties `localTuples` at each `reuse`, `rcDec`, `call` and join body. A scalar field is a copied word; releasing or passing the object cannot change the variable it came from. Object fields do need care, since a release may free them. Keep an entry with scalars only.
   *Theorem:* the environment's scalar part stays true after `call` and `rcDec`. *Risk:* the present invariant speaks of the heap cell; it must be split into a scalar and an object part. *Refuse:* the field variable is bound again; object field after a release. *Planted fault:* keep object fields too. *Refuted if* no program loses a load. This saves loads, not yet the allocation. My reasoning, not proved.
2. **Escape per path, not per object.** FTLC gives up on the whole object for one rare escape (R7). Build the object in the branch that needs it, keep the fields as variables elsewhere. *Correct if* each path builds at most one object and increments exactly the fields it stores. *Refuse:* identity can be observed, that is `isShared` on it; a loop that would build it repeatedly. *Planted fault:* one missing increment.
   *Hypothesis:* at least 10 % of the surviving hot allocations escape on a rare path only; your count decides.
3. **One field list, any length and type.** FTLC's `sroa` works on (offset, size, type) without a case per count. Do the same with an abstract list and remove the exactly-two rule of `ScalarJoinArgs.lean`.
4. **The 32-bit limit is about `box`/`unbox` only** (`UnboxScalarTuple.lean:107`, `:114`); tuple fields have no such limit. Do not spend time on lifting it for fields.
5. **Avoid:** `array_extent` (needs C's index rule), promotion of memory over a loop as in `promote.cpp` (needs type-based aliasing and no races; for us exclusivity must give that), and any silent size limit.

## What I did not check
Marked [read] above. In particular the hand-set stamps of topic 3, the `-Os` refusal, and `low_isa`.
