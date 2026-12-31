# Rewrites of a program's own definitions

**Scope:** `build-exe --backend=hybrid` may let later code of a program call `f._fused` in place of its function `f`. `--no-rewrites` turns this off.

**Files:** `LeanNative/Driver/SourceRewrite.lean`, `LeanNative/Driver/Silent.lean`, `LeanNative/Driver/FoldFusion.lean`, `LeanNative/Driver/BucketTable.lean`, `LeanNative/Driver/BucketLaws.lean`, `LeanNative/Driver/TreeWalk.lean`, `LeanNative/Driver/WalkLaws.lean`, `LeanNative/Driver/Carried.lean`. Tests: `LeanNative/Tests/SourceRewriteTests.lean`, `LeanNative/Tests/FoldFusionTests.lean`, `LeanNative/Tests/BucketTableTests.lean`, `LeanNative/Tests/TreeWalkTests.lean`.

## Contract

For each function `f` that the receipt lists as installed:

1. `@f = @f._fused`, for all arguments.
2. A build with rewrites prints the same, in the same order, and ends exactly when the build without them ends.
3. By the count of `Silent.moreWork?`, `f._fused` calls nothing more often than `f`, and `f` reads nothing that takes work and that Lean computes once for the program, but for constants of the source that hold no function and that `f._fused` reads too. A range (`List.range`, `Array.range`, also as an array) is no work here, however long. A dropped call can hide an added one from the count. So no two calls in one function that Lean's compiler makes of `f._fused`, or in any function that it makes and that can have code of `f._fused` (`Silent.isMade`: also a `fun`, a constant, or a version for certain arguments that it made for another function and takes again, because the code is the same), can run the same function of the program, directly or through others (`Silent.twice?`); a call of a stored function counts as any. A constant that can hold a function counts as a call of it. Of the library this holds for the calls in that code itself, but for C functions and for the reversal with which the loops of `List.map` and `List.filter` end, of the list that they have made. A source that names one of these loops is not taken. And what a loop in `f._fused`, or in such a function that it calls, calls with nothing that changes from one round of this loop to the next (`Silent.repeated`), `f` calls as well, and nowhere with fewer loops around it (`Silent.shallowest`). There only a loop of the library counts as one: a function of the program that calls itself, or one with `inline_if_reduce`, can run its body once, and Lean can leave out the function where it knows the argument. Else Lean could have moved such a call from before the loop into it, or have it at both places. This looks at the functions, not at their arguments; what is not known to change counts as the same, and a function that `f` hands on counts where it is made. It does not hold for the small steps of a fixed size that `Silent.isFixed` lists, such as `UInt64.add` or `Array.size`, but for all others, such as `Nat.decEq` or `Array.push`. A table starts and becomes a list with `Silent.ofTable`, two functions that no source can name; they stand for the loop over the buckets and are not counted, but what a bucket starts with is. Beside a table the functions of the library are not compared on the shortest way through the code, where the loop over the buckets would have no round. The table takes away one of two loops, so what `f` does once per bucket could be done once per element: beside a table, what a loop of `f._fused` repeats has to have one loop more around it in `f`. The table computes the key of each element, so the test has to compute it too: it has to be a comparison of the library on the key and the number of the bucket themselves (`BucketTable.compares`). And Lean may not leave it out, as it does if both branches are the same after a step: `f`, compiled once more with a name for the key, has to call this name in both loops (`Silent.inBothLoops`). `Array.set` counts as a small step, although it copies an array that is shared. A walk (`TreeWalk`) is compared alone with the loop that it replaces, each as a function of the same arguments with nothing else in it (`Silent.longer?`), and for each constructor of the tree alone: it calls no function more often, small ones too and each by its name, on the longest way and in all branches together. What the function of a round gets is a variable in both, so that Lean cannot leave out a step in the walk only, which would hide another one; if Lean makes a copy of this function for a function that it gets, the two are compared with that one too. At a node the walk may start 10 loops of `Nat.fold`, each with one `Nat.decEq` and one `Nat.sub` per round, and make 10 values per round; its calls of the old function on a node without subterms count for one node. The installed walk gets the same variables, with only the functions in their place, and how a constructor falls apart into fields is decided with all of them as variables. In all other checks this loop, as a function of its own, stands where the walk will be. And `f`, compiled once more with each such loop as a function of its own, has to do the same steps as before between the same tests of the same values, but for the arguments of the calls (`Silent.sameApart`), so that Lean knows nothing at the loop that it cannot know in the walk.

A function for which one of these can not be shown keeps its code, and the receipt says why. Before that it is tried again without a walk, without a table, and without both, each time against all clauses. If a source is not of the kind that `wanted` takes, `Lean.Elab.runFrontend` elaborates it as before.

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
