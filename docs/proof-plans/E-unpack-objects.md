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

Counts: a virtual cell carries the count that the old object has at this point, and that can be above one: after `alloc; rcInc` it is
two. `incr` and `decr` change the number, and a count that reaches zero drops the fields (`decr`). `fold` reads a field, the tag and
`isShared` at every count, so `alloc; rcInc; projObj` needs no object. Count one is asked for where the object is built (`hold`, `flush`),
where a field is replaced (`store`) and where the fields become arguments of a worker (`split`). If the count is another one there, no code
comes out: the function stays as it is, and for a worker the module does (`newDecl`, `workerDecl`).
The relation `UnpackState.St` ties the number to the old heap: the cell of each virtual object is hidden, has exactly this count, and
every hidden live cell is such an object or is listed (`E`). So nothing is freed twice or kept.

## What was added

1. **Functions without a loop** (search only). A function that calls no worker gets new code too, if the *later* stages
   then leave fewer allocations (`saves`, `settleSunk`; see "The estimate"). Small callees are copied into it
   (`inline`: 160 instructions with all they call, 480 for a function called at one place). A dropped object counts as a use (`drops`).
2. **Joins.** `emit` could copy the body of a join to a jump already. The choice is new: `share` sees which arguments are
   virtual at each jump (`handed`) and keeps one join if no jump hands it an object or literal that it takes apart. A branch
   for a shared object does not count. Limit: the new code of each function *and of each worker* has at most `growth = 10` times
   the instructions of its old code and of what is copied into that (`sizeLimit`).
3. **`del_object` of a virtual cell** removes it and leaves the fields (`delete`).
4. **`Nat` operations while objects wait** (`small`): `+ - * / % < ≤ =` test both operands with `is_scalar`. The fast path
   works on words with the objects still virtual; the slow path builds them, makes the old call, and makes no further test, and
   the code behind it is shared (`tails`). At most 12 operations on a path get a test, also on a path through a join that stays:
   what the body of the join has used (`tests`, the most on a path of it) is taken away from the code before the join (`left`). So this
   code gets fewer, or none, if the body has used them up. Where the tests are too much code, or cost more than they bring, the
   function is tried again without them (`plain`).
5. **`early`** builds the objects before a count goes down that could free what a virtual object points to.
6. **`RangePlan`** counted code with `is_scalar` as already specialized, and that lost range copies. Now only `unbox` counts.

**Checker and search.** `emit` with `build`, `ObjTypes.typed` and `stackKept` is the checker; the plan is untrusted.

## The estimate

Profitability is in `UnpackPlan` only. `cost` gives for a body, after the later stages, the fewest and the most fresh cells on a
path; there is one such pair for the rounds (paths that end in a self call) and one for the paths that return. The least values of
the old and of the new code are compared, and so are the greatest values. **Paths are not compared one by one**: a path in the
middle can get dearer without notice. A function without a worker gets its new code if no bound is worse and the sum of one pair is smaller (`saves`); for a
loop the rounds must not cost more, and in each worker that can run more than once the sum must be smaller (`gain`).

* *Tests that the stage made.* On such a test the operands are taken to be small, because that is the case the code is for. What counts as one is
  exactly the code of `small`: a join, two calls of `is_scalar` on two variables, their `band`, a case on it with the jump to
  this join as the other branch, the words of the same two variables, and for `+` and `*` the test of the bound in `wordOp` (`smallTests`,
  `boundTest`). A `band` of the user's program is an ordinary case, and both branches count.
* *Loops and range copies.* An allocation at the exit of a loop happens once, a lost range copy costs in each round. So a plan may not take a loop out of a
  function (a join point that its own body jumps to; `RangeSpec` makes its copies in this form) unless the rounds of this function cost fewer cells
  (`losesLoop`). A loop with a worker that fails is tried again without tests, then left as it is (`settle`); a function without a worker is left as it is (`settleSunk`). The common reason for a loss is that the tests make the
  function longer than `RangePlan.maxSize`.

## The time of the search

`emit` stops when it has given out `Plan.limit = 4000` names, and each instruction that it reads takes one, also a literal and an operation
that it folds away. The size of a function with what it calls (`expand`) is computed level by level, one look at each function per level. The loops between functions
are found as strongly connected components. The later stages run once on the old module, at most 12 times in `settle` and at most 4 times in `settleSunk`. Not bounded by this stage:
`InlineGuard.inlineForwardOK`, which the later stages run on every module anyway.

**Superfluous now:** the rule "a function that calls no worker stays as it is". No pass: `UnboxScalarTuple` still serves
objects that appear after range and array specialization.

**Laws.** `ObjDeleteSpec` is a premise of its own. It would follow from `ShimAgreeOn.del`, `ExternDet`, `ExternSerial`
(`delete_of_shims`), but no theorem about a build takes all three, and the others do not give it (`delete_adds`). `NatWordSpec` is one
direction of `NatShimSpec.cast`; the rest is `RangeShimSpec`. The word is read with `uint64_of_nat`, not `unbox`: for a
pointer `unbox` gives a number made from the address, and the address laws (`ExtDeadOn`, `ExtRenameOn`), which the stage
needs for every function that it calls, can not hold for it. The laws are inside `UnpackLawful`, which says nothing for a module that
the stage leaves as it is.

## The four programs

* **knapsack**: `alloc; nat_dec_le; (ret | del_object; next round)`. Reached with 3 and 4.
* **exceptions**: `Except` values with two edges (`ok`, `error`) into one join, an `Order` that lives across `Nat` arithmetic.
  Reached with 1, 2 and 4. Two loops around it lose their range copies (`too-large`); `losesLoop` accepts that, because their rounds make fewer cells.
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
