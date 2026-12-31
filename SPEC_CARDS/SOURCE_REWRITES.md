# Rewrites of a program's own definitions

**Scope:** `build-exe --backend=hybrid` may let later code of a program call `f._fused` in place of its function `f`. `--no-rewrites` turns this off.

**Files:** `LeanNative/Driver/SourceRewrite.lean`, `LeanNative/Driver/Silent.lean`, `LeanNative/Driver/FoldFusion.lean`, `LeanNative/Driver/BucketTable.lean`, `LeanNative/Driver/BucketLaws.lean`, `LeanNative/Driver/Carried.lean`. Tests: `LeanNative/Tests/SourceRewriteTests.lean`, `LeanNative/Tests/FoldFusionTests.lean`, `LeanNative/Tests/BucketTableTests.lean`.

## Contract

For each function `f` that the receipt lists as installed:

1. `@f = @f._fused`, for all arguments.
2. A build with rewrites prints the same, in the same order, and ends exactly when the build without them ends.
3. By the count of `Silent.moreWork?`, `f._fused` calls nothing more often than `f`, and `f` reads nothing that takes work and that Lean computes once for the program, but for constants of the source that hold no function and that `f._fused` reads too. A range (`List.range`, `Array.range`, also as an array) is no work here, however long. A dropped call can hide an added one from the count. So no two calls in one function that Lean's compiler makes of `f._fused` can run the same function of the program, directly or through others (`Silent.twice?`); a call of a stored function counts as any. A constant that can hold a function counts as a call of it. Of the library this holds for the calls in that code itself, but for C functions and for the reversal with which the loops of `List.map` and `List.filter` end, of the list that they have made. A source that names one of these loops is not taken. And if `f._fused` calls something in a loop, or in a loop in a loop and so on, then with fewer loops around it `f._fused` has at least as many calls of it as `f` (`Silent.sunk`): else Lean could have moved one there from before the loop. This does not hold for small steps of a fixed size, such as `UInt64.add` or `Array.size`. For the small steps that take long with some arguments, such as `Nat.decEq` or `Array.push`, it holds if `f._fused` does one in a loop with nothing that changes in this loop. A table starts and becomes a list with `Silent.ofTable`, two functions that no source can name; they stand for the loop over the buckets and are not counted, but what a bucket starts with is. Beside a table the functions of the library are not compared on the shortest way through the code, where the loop over the buckets would have no round. `Array.set` counts as a small step, although it copies an array that is shared.

A function for which one of these can not be shown keeps its code, and the receipt says why. If a source is not of the kind that `wanted` takes, `Lean.Elab.runFrontend` elaborates it as before.

## What supports each clause

| Clause | Support |
| :--- | :--- |
| 1 | **Proved (`kernel-checked`)**, a new theorem in the environment of the program, with no axiom but `propext`, `Classical.choice` and `Quot.sound` |
| 2 | **Unchecked (TCB)**: `Silent` accepts only code that is known to have no effect and to end; `f._fused` has the calling convention of `f`, and Lean knows the same about the values of both; `wanted` leaves out sources that can see which values are one object in memory |
| 3 | **Unchecked (TCB)**: a count over the compiled code of both, not a bound on time |

There is no theorem with a fixed name, so nothing to register in `AxiomAudit.lean`: `define?` runs `collectAxioms` on each equation.

## Witnesses

- **Positive trace:** `(a.map (· + 1)).foldl (· + ·) 0` is installed, and the caller `run` calls `f._fused` (first case of `SourceRewriteTests`).
- **Mutant refuted:** the kernel rejects a joined loop with its stages in the wrong order (`FoldFusionTests`).
- **Refused:** a trace, a panic, a loop without end, code from the caller, `Nat.powMod`, a table that Lean computes once, a producer that two folds share, a relation made by code that panics, a source with `withPtrEq`, `withIsExclusive` or `initialize`, a function that compiled code calls already.

## Outside scope

Memory and stack; the time that a call takes; `--from-olean` and `--backend=lnir`; whatever stops a program when memory runs out.
