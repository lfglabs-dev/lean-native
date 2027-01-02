# Build an object only on the path that needs it: where it belongs

**Decision.** Extend the stage `unpackLoops` (`Transform/UnpackLoops.lean`, `Analysis/UnpackPlan.lean`). No new
pass, no change of the pass list. The stage already holds the idea: `emit` keeps a fresh object as a *virtual cell* and
builds it (`hold`, `flush`) only where it is needed. The state is per path, so an object that one branch needs is built in
that branch only, and one that a branch takes apart is never built there.

## What existed, and its limits

| Candidate | What it does | Why it did not do this task |
|---|---|---|
| `UnpackLoops` + `UnpackPlan` | virtual cells across branches, joins, inlined calls and loop rounds; `runModule_refines` holds for every plan | (a) the search gave new code only to functions that call a worker; (b) a call that stays builds *all* virtual objects first, also a comparison of two numbers; (c) `del_object`, with which the ingested code drops an unneeded cell, was such a call |
| `JoinSink` (`scalar-join-args`) | moves the reading prefix of a join body to the jumps | moves projections, never an allocation |
| `UnboxScalarTuple` | forwards fields of a tuple in straight code and deletes an allocation that does not escape | forgets everything at a call; no "needed on one branch only" |
| a new run after `range-spec` | the comparison is a word operation there, so nothing stands between the allocation and its use | that code calls `unbox`, which has no renaming law (an allocation that moves changes later addresses); loops are join points there, which `emit` does not enter; the pass list and its theorems would change |

Counts: a virtual cell has count one, its fields move with it, and `fold`/`store`/`split` refuse another count. The relation
`HiddenCells.Rel` (hidden cells are on the old heap only, have count one and are reached by no visible value) says that
nothing is freed twice or kept.

## What was added

1. **Functions without a loop** (search only). A function that calls no worker gets new code too, if the *later* stages
   then leave fewer allocations on some path and more on none (`saves`, `settleSunk`). Small callees are copied into it
   (`inline`: 160 instructions with all they call, 480 for a function called at one place). A dropped object counts as a use (`drops`).
2. **Joins.** `emit` could copy the body of a join to a jump already. The choice is new: `share` sees which arguments are
   virtual at each jump (`handed`) and keeps one join if no jump hands it an object or literal that it takes apart. A branch
   for a shared object does not count. Limit: new code of at most `growth = 10` times the old code and what is copied into it.
3. **`del_object` of a virtual cell** removes it and leaves the fields (`delete`).
4. **`Nat` operations while objects wait** (`small`): `+ - * / % < ≤ =` test both operands with `is_scalar`. The fast path
   works on words with the objects still virtual; the slow path builds them, makes the old call, and makes no further test, and
   the code behind it is shared (`tails`). A counter allows 12 tests on a path. Where that is too much code, the function
   is tried again without tests (`plain`).
5. **`early`** builds the objects before a count goes down that could free what a virtual object points to.
6. **`RangePlan`** counted code with `is_scalar` as already specialized, and that lost range copies. Now only `unbox` counts.

**Checker and search.** `emit` with `build`, `ObjTypes.typed` and `stackKept` is the checker; the plan is untrusted.
**Profitability** is in `UnpackPlan` only. Where every path builds the object nothing is saved and the place is refused.
**Superfluous now:** the rule "a function that calls no worker stays as it is". No pass: `UnboxScalarTuple` still serves
objects that appear after range and array specialization.

**Laws.** `ObjDeleteSpec` follows from `ShimAgreeOn.del`, `ExternDet`, `ExternSerial` (`delete_of_shims`); `NatWordSpec` is one
direction of `NatShimSpec.cast`; the rest is `RangeShimSpec`. The word is read with `uint64_of_nat`, not `unbox`: for a
pointer `unbox` gives a number made from the address, and the address laws (`ExtDeadOn`, `ExtRenameOn`), which the stage
needs for every function that it calls, can not hold for it. The laws are inside `UnpackLawful`, which says nothing for a module that
the stage leaves as it is.

## The four programs

* **knapsack**: `alloc; nat_dec_le; (ret | del_object; next round)`. Reached with 3 and 4.
* **exceptions**: `Except` values with two edges (`ok`, `error`) into one join, an `Order` that lives across `Nat` arithmetic.
  Reached with 1, 2 and 4. The loop around it gets too large for its range copy (`too-large`); this loss is accepted.
* **state_monad**: the pairs of the steps live across calls on arrays. **Not reached**, for the reason below.
* **utf8_decode**: `alloc ×3; byte_array_size; nat_dec_lt; …`. **Not reached**, for the same reason.

Programs like the first two are those where only `Nat` operations, field updates and deletes stand between allocation and use.

## What is not possible with the registered laws

An outside call on a heap *without* the virtual objects. `ExtRenameOn`, `ExtDeadOn` and their `From` forms need a partner
for every live cell of the old heap (`HeapRel.liveR`, `DRel.cells`), also for one that the arguments do not reach.
Wanted, and not assumed: if `ext f args hR Q`, `HiddenCells.Rel n₀ ρ G hR hO` with live cells `G` of count one that
`args` do not reach, and `args'` are `args` under `ρ`, then `ext f args' hO` gives a result and a heap that are again
related, with the same cells `G` unchanged. For utf8_decode `f = byte_array_size` is enough; there a two-way law would do:
the result depends on the object only and the heap stays. For state_monad it is needed for the array functions.
