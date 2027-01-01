# Build an object only on the path that needs it: where it belongs

**Decision.** Extend the stage `unpackLoops` (`Transform/UnpackLoops.lean`, `Analysis/UnpackPlan.lean`). No new
pass, no change of the pass list. The stage already holds the idea: `emit` keeps a fresh object as a *virtual cell* and
builds it (`hold`, `flush`) only where it is needed. The state is per path, so an object that one branch needs is built in
that branch only, and one that a branch takes apart is never built there.

## What exists, and its limits

| Candidate | What it does | Why it does not do this task today |
|---|---|---|
| `UnpackLoops` + `UnpackPlan` | virtual cells across branches, joins, inlined calls and loop rounds; `runModule_refines` holds for every plan | (a) the search gives new code only to functions that end up calling a worker; (b) every call that stays builds *all* virtual objects first, also a comparison of two numbers; (c) `del_object`, with which the ingested code drops an unneeded cell, is such a call |
| `JoinSink` (`scalar-join-args`) | moves the reading prefix of a join body to the jumps | moves projections, never an allocation |
| `UnboxScalarTuple` | forwards fields of a tuple in straight code and deletes an allocation that does not escape | forgets everything at a call; no "needed on one branch only"; no object that dies with a count |
| a new run after `range-spec` | the comparison is a word operation there, so nothing stands between the allocation and its use | that code calls `unbox`, which has no renaming law (an allocation that moves changes later addresses); loops are join points there, which `emit` does not enter; the pass list and the theorems on it would change |

Objects are freed in the reference by `rcDec` or by `del_object`; in both cases the fields move with the cell: `split`,
`decr`, and the simulation relation `HiddenCells.Rel` (hidden cells are on the reference heap only, have count one and are
reached by no visible value) say that nothing is freed twice or kept. `fold`/`store`/`split` refuse a count other than one.

## The four programs

* **state_monad**: small non-recursive steps return a pair that the loop takes apart at once. (a) is enough.
* **exceptions**: the same with `Except` and two edges (`ok`, `error`) into one join; an `Order` lives across calls of Nat
  arithmetic. (a) takes the pairs. What lives across `nat_mul` and the like stays.
* **knapsack**: `alloc; nat_dec_le; (ret | del_object; next round)`. Needs (b) and (c).
* **utf8_decode**: `alloc ×3; byte_array_size; nat_dec_lt; …`. Needs a law for `byte_array_size` that is not registered,
  see below. Not done.

## The steps

1. **Without joins (plan only).** The search also gives new code to functions that call no worker, and copies small
   callees, if the *later* stages leave fewer allocations. The theorem covers every plan, so nothing new is trusted.
2. **Joins.** `emit` already copies the body of a join to a jump whose objects differ from those of the other edges
   (`share`, `copy`). What is missing is the choice and the limit: the new code of a function may have at most
   `growth · size + constant` instructions, else it stays. `Plan.limit` bounds the search itself.
3. **`del_object` of a virtual cell of count one** removes the cell and leaves the fields, as the C function does. Law: the
   elimination form of `ShimAgreeOn.del`, which follows from the registered `ShimAgreeOn.del`, `ExternDet` and
   `ExternSerial` in the same way as `setter_of_oset`.
4. **Comparison under virtual objects.** `nat_dec_lt/le/eq a b` with virtual objects becomes
   `if is_scalar a && is_scalar b then (words compared, objects still virtual) else (objects built, the old call)`.
   Laws: `RangeShimSpec.test`, `RangeShimSpec.cmp`, `NatShimSpec.cast`, each with the registered domain. The premise
   "is an object" of `test` comes from `ObjTypes.typed`, which the stage checks already. The second arm makes no further
   guards, so `k` comparisons cost at most `k` copies of what follows, under the limit of step 2.
   `RangeFacts` must learn that `uint64_of_nat a` is the value of `a`, or the range copy loses `a ≤ b`.

**Checker and search.** `emit` with its theorem is the checker; the plan (`keep`, `share`, `inline`, `decls`, the new
`guard`) is untrusted.

**Profitability** is decided in `UnpackPlan` by counting allocations per path after the later stages, like `gain`. A place
where every path builds the object shows no saving and is refused. `losesStack` and `stackKept` stay as they are.

**What becomes superfluous:** the rule "a function that calls no worker stays as it is". No pass becomes superfluous:
`UnboxScalarTuple` still serves objects that appear after range and array specialization.

## What is not possible with the registered laws

An outside call on a heap *without* the virtual objects. `ExtRenameOn`, `ExtDeadOn` and their `From` forms need a partner
for every live cell of the reference (`HeapRel.liveR`, `DRel.cells`), also for one that the arguments do not reach.
Wanted, and not assumed: if `ext f args hR Q`, `HiddenCells.Rel n₀ ρ G hR hO` with live cells `G` of count one that
`args` do not reach, and `args'` are `args` under `ρ`, then `ext f args' hO` gives a result and a heap that are again
related, with the same cells `G` unchanged. For utf8_decode `f = byte_array_size` is enough; there a two-way law would do:
the result depends on the object only and the heap stays.
