# out/3: loops, then `while`

Both parts are ready, as one branch with separate commits on `proofs/inline-check` (5c6c8eca).

| Branch in `loops-on-contract.bundle` | Head | What it is |
|---|---|---|
| `l12/while-on-contract` | f42bfaf7 | **the PR**: loops (5 commits), then `while` (1 commit) |
| `l12/loops-on-contract` | b33d19e7 | the same without `while`, if you want to review it alone |

Integration plan: merge the branch as it is, commits not squashed, and close #420. The `while` commit needs no
other change. Without it the gain of the loops is limited to `for` loops over ranges.

## Figures, both against the same base
Cells are exact counts of one run. Time is new / base, thin / off. The other programs have the same executable as the base.

| Program | Cells: base | loops | loops + `while` | Time: loops | Time: loops + `while` |
|---|---|---|---|---|---|
| **bit_count** | 3621003805 | 3621003806 | **96010403** | same file | **0.098 / 0.100** |
| **knapsack** | 995261175 | 995261174 | 995261175 | same file | **1.03 / 1.07** |
| **utf8_decode** | 54010317 | 54010318 | 54010318 | same file | **1.055 / 1.048** |
| json_parse | 22010425 | 22010425 | 22010424 | same file | **1.050 / 1.043** |
| priority_queue | 25532975 | 25532974 | 19652311 | same file | 0.903 / 0.904 |
| rle | 4093877 | 4093878 | 4093877 | same file | 0.875 / 0.850 |
| union_find | 6310349 | 4210348 | 4210348 | 0.870 / 0.893 | 0.867 / 0.881 |
| graph_bfs | 2310356 | 2010357 | 2010357 | 0.982 / 0.992 | 0.999 / 1.007 |
| merge_sort | 12790731 | 12790732 | 12790732 | same file | 0.998 / 0.999 |
| calculator | 34964987 | 34964988 | 34964987 | same file | 0.996 / 0.997 |
| bst_insert | 1968400 | 768399 | 768399 | 0.951 / 0.958 | as loops |
| edit_distance | 1740386 | 1632344 | 1632344 | 0.992 / 0.990 | as loops |
| wordcount | 3046813 | 2946814 | 2946814 | 0.999 / 1.009 | as loops |
| hashmap_churn | 8883634 | 8883633 | 8883634 | 0.988 / 1.001 | as loops |

Differences of one cell come from the run, not from the code.

**Regressions.** Loops alone: none; `bit_count`, `knapsack` and `utf8_decode` have byte for byte the file of the base.
With `while`:
- `utf8_decode` and `json_parse` are about 5 % slower (`utf8_decode` in every order of the functions, `json_parse` in
  nearly every one). Their `while` loops are now native, but not split, so no cells are saved. I did not look for the
  cause of the loss.
- `knapsack` measures 3 to 7 % slower, but single orders go from 0.96 to 1.12, and in the same session a file identical
  to the base measured 2 to 4 % slower. So a small loss is likely, its size is not certain.
- `bit_count` gains instead of losing: both `while` loops and the range loop are native and split.

Compile time (8 programs, best of 5): loops alone +1.9 % on average, at most 6 %; loops + `while` +5.7 %, at most 18 %
(`bit_count`).

How it was timed: CPU time, 8 orders of the functions, best run per order, then the median. 12 to 15 runs per order
(`knapsack` 12, `bit_count` only 2, enough for a factor of ten). The machine was also building during a part of it. The rows "as loops" and the
loops-only figures for the four programs in "Step 4" that `while` does not change are from the longer runs described there.
The executables of f42bfaf7 are byte for byte those that I timed (48 of 48).

## For you to decide or do
1. Whether a loss of about 5 % on `utf8_decode` and `json_parse` is acceptable for the gains above.
2. `verification/continuity` fails on the branch, as it must after a change of `TRUSTED.md` and the compiler. Reviewers
   read the new text in `TRUSTED.md` (one paragraph for the loops, one for `while`) and then set `TREE` and
   `TRUSTED_TEXT`. In a copy of f42bfaf7 with both set, all 13 tests pass.
3. The joined theorem assumes two things about C code that the base theorem does not: the new law `ExtFrameOn A` and
   the contract `ObjSetterSpec` of one runtime function. Step 2 says why.

## `while`
**What is let through.** Lean runs every `while` through `repeatM.erased` of `Init/While.lean`. It is a `partial def`, so
the copies that Lean makes for each loop count as unsafe. `LCNFIngest.whileCopy?` accepts such a copy only if all of
this holds:
- *Origin:* the original comes from the module `Init.While`, and that file lies in the toolchain's directory.
- *Implementation:* its stored code equals the code in the toolchain that built our compiler. A test compares that code
  with the source text of the loop.
- Nothing redirects it (`implemented_by`, `extern`, `csimp`).
- Lean's own record of copies says that the copy was made from it, and nobody declared its name.
- The copy was made for a safe function, or for another accepted copy (a loop in a loop). This is stricter than you
  asked: Lean does not mark a copy that holds code of an `unsafe def`, so without it such code would come in too.

The body that is lowered is the one found, and it goes through the same checks as any other. Every other `unsafe`
declaration is refused with the old message.

**What is proved.**
- *A loop that ends:* a loop from `while` is an ordinary recursive function for our proofs. The theorem about the build
  covers it with the same premises as before (`optimizeAll_refinesUp_checked`), and the side conditions still hold for
  24 of 24 programs. It speaks about our stages, from the ingested code to the optimized code. It does not say that
  the ingested code equals the Lean definition, and nothing about the theorem `repeatM_eq`.
- *A loop that does not end:* nothing is proved. The semantics describes only runs that end. That the output before and
  during such a loop is the same, and that it keeps running, is tested on three programs, not proved.

**Tests** (`Tests/WhileLoopTests.lean`). "Refused" means: refused with the old message, not for another reason.

| Case | Result |
|---|---|
| own function under the exact name prefix; own function under the name of a copy; copy of an own function | refused |
| own `Init/While.lean`, same text, outside the toolchain | refused by origin |
| changed body, inside a directory that counts as the toolchain | refused by the code |
| `implemented_by`, `extern` written on it in that directory; `csimp` planted by the user, early or late | refused |
| loop in an `unsafe def`, in a `partial def`; own `partial def` | refused |
| another unsafe loop of the toolchain (`for` over an array) | refused |
| loop with output on both streams, a reference and an exception | same as stock Lean |
| three endless loops: prints in each round, prints only before the loop, 40 million rounds | same output as stock, still running |

- Lean's syntax cannot write the exact names, and Lean refuses `implemented_by` and `extern` on an imported function.
  The tests use meta code or an own toolchain directory for these.
- I removed five conditions one by one. Three removals make a case fail: declared names, safe caller, redirection. The
  other two (record of copies, allowed name parts) change no case; other conditions already refuse those. They are
  extra safety.
- Not covered: meta code of a user can change Lean's stored code or its record of copies. `TRUSTED.md` says so.

## `del`
No work, no locked statement changed, no assumption added. I have not shown that it is impossible without one.

# Details of the loops (as delivered before)

## Step 2: the laws
`ExtLocal` is no longer assumed. `extLocal_extOn` derives it from `ExtRenameOn A` and one new law, both only for the
functions in `A`, which must contain every function that the module calls.

**The new law, `ExtFrameOn A`**: a function in `A` does not need cells that it cannot reach from its arguments.
It does not follow from the existing laws. The stage removes cells, while `ExtRenameOn` and `ExtDeadOn` compare heaps
with equally many cells. `count_laws` proves this with a function that returns the number of cells: it has both old laws
and not the new one.

`ObjSetterSpec` is the contract of `lean_native_rt_ctor_set`. `SetterSpec` covers only the setters of scalar fields.

**The three functions that look at addresses** cannot be in `A`, but not all for the same reason:
- `unbox` of a pointer breaks `ExtRenameOn` (`ExtOn.addrTag_not_extRename`).
- `ptr_eq` and `st_ref_ptr_eq` break `ExtDeadOn A` for every `A` that contains them. `ptrEq_laws` proves it for a function
  that compares two addresses. Such a function does meet `ExtRenameOn` and `ExtFrameOn`, so `ExtLocal` alone would
  not exclude it. The joined theorem does, because it assumes all laws for one `A`.

**For how many programs the side conditions hold.** I found no list of 37 programs in the repository, so I counted the
24 of `benchmarks/ordinary/programs`:

| Condition | Holds for |
|---|---|
| `inlineForwardOK` after the stage | 24 of 24 |
| no call of `unbox`, `ptr_eq` or `st_ref_ptr_eq` | 24 of 24 |
| both `extCallsIn A` conditions, `A` = every name but these three | 24 of 24 |
| the same, with `lean_native_rt_apply_*` outside `A` too | **0 of 24** |

All 24 print through a closure and so call `lean_native_rt_apply_*`. To put these in `A` is to assume the laws for every
function that a closure can hold. The theorem of the base branch has the same condition. Ten other benchmark files give
the same picture (`raw/count.txt`; `G10.lean` there has no native function).

**Correction:** all 24 also call `lean_native_rt_get_stdout`, which returns a fixed address held by a C global. Taken literally
it meets neither `ExtRenameOn` for every `n₀` (a premise of the base branch too) nor `ExtFrameOn`. So "24 of 24" means that the check
is true, not that the laws are true of the C runtime for that `A`. See `LAW.md`, part 4.

## Step 3: one theorem for the build
`optimizeAll_refinesUp_checked` (`Proofs/Passes/UnpackWitness.lean`) covers `UnpackLoops` and then all of
`optimizeModule`. It uses `optimizeModule_refinesUp_checked` as it is, and nothing in it depends on the number of stages.
`loop_build` applies it to one oracle and one loop, so its premises hold together.

A trial merge with `origin/feat/signed-ints` (aa918438) has one conflict because of this branch: an import line in
`Pipeline.lean`. The other conflicts are there without it. I did not build the merge.

## Step 4: no loss from the loops alone
A loop is split only where the search shows a saved cell, with the later stages applied. For 18 of the 24 programs,
`bit_count` among them, the executable is byte for byte that of the base, in both modes. The other six:

| Program | Cells, base | Cells, new | Time, thin | Time, off |
|---|---|---|---|---|
| bst_insert | 1968400 | 768399 | 0.951 | 0.958 |
| union_find | 6310349 | 4210348 | 0.877 | 0.867 |
| graph_bfs | 2310356 | 2010357 | 0.980 | 0.982 |
| edit_distance | 1740386 | 1632344 | 0.992 | 0.990 |
| wordcount | 3046813 | 2946814 | 0.999 | 1.009 |
| hashmap_churn | 8883634 | 8883633 | 0.988 | 1.001 |

- Time is new / base: CPU time, best of 25 to 55 runs for each of 8 orders of the functions, then the median.
- `wordcount` off: single orders go from 0.95 to 1.04, so I cannot tell +0.9 % from no change.
- An earlier run with 5 samples per order showed `graph_bfs` off at 1.06. With 40 samples it is 0.98, and no order is
  slower than the base. The machine was noisy: single runs of one executable differed by a factor of two.
- `hashmap_churn` is split but saves nothing in this run. The search estimates; it does not prove a saving.
- Compile time, 8 programs: 1.9 % more on average, at most 6 % (`union_find`). In out/2 it was 13 %.
- Known limit: a loop with three or more variables that all start from constants stays whole, so a possible gain is missed.
- A module that fails the type check `ObjTypes.typed`, for example one that uses `dbgTrace`, is left alone.

## Step 5: why four programs still built the objects
The callers use the range object again after the call. The search asked for it in pieces, the caller could not give it
away, and so the caller kept calling the old loop. Such an object now stays whole. `bst_insert`, `union_find`, `graph_bfs`
and `wordcount` now reach the cell counts of #420, up to one cell.

## Checks
On f42bfaf7 (loops + `while`):
- Build with all proofs and tests, lint, self-test, fast-check, ABI checks, 5 demos: pass. 
- Gate-equation with the pinned toolchain: 40 cases, 0 failures.
- Continuity: fails until the two hashes are set, see above; 13 of 13 in a copy with both set.
- First-kernel and the self-test of the artifact check: pass on f42bfaf7 too (run after the first delivery).
- The bundle was verified and fetched into a fresh clone that had only the base.

On b33d19e7 (loops alone):
- Build with all proofs and tests, lint, self-test, fast-check, ABI checks, 5 demos, first-kernel, artifact check: pass.
- Gate-equation: 40 cases, 0 failures with `ELAN_TOOLCHAIN` set to Lean 4.37.1. Without it, 38 cases fail on this
  VM; the log names an "incompatible header" of `.olean` files 36 times.
- Continuity: fails until the two hashes are set, see above.
- Axioms of the new theorems: only `propext`, `Classical.choice`, `Quot.sound`.
- Negative test: with wrong expectations the loop test fails with "a worker for _00after_" and "l_two calls no worker".
- The bundle was verified and fetched in a fresh clone. The sources of compiler and stage are those that were timed.

Raw data: `raw/`.

DONE
