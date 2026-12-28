REFUSE b67ad5b3

**Reviewer: astra.** The conditional Lean theorems have genuine witnesses, but three claims exceed what their statements establish.

### Blocking findings

1. **`Makes` does not establish the claimed call trace.**  
   `RtLaws.lean:191–196`, `RtEmit.lean:107–109`.

   Counterexample: a run that always returns `stop`, without consulting its oracle, satisfies `Makes oracle run stop [c] stop` for any `c`. If `ask oracle c = none` and `Stops c` holds, it consequently satisfies `Runs` through the stopping alternative without making that call. Repeated identical calls are also indistinguishable.

   **Acceptable:** establish the trace using an instrumented evaluator, or describe the conclusion as an oracle-agreement and failure-sensitivity property. Remove the assertion that the stated predicate proves which calls actually occurred, in order.

2. **The loop coverage claim is stronger than `loop_leaves`.**  
   `verification/continuity/map.json:10788`, `RtCounts.lean:589–594`, `MeasureRuntimeCalls.lean:182,206`.

   `loop_leaves` concerns one particular loop accumulating references. A loop performing `rcInc x 1; rcDec x 1` every round is refused by `incs`, yet one spare reference suffices for arbitrarily many rounds. Moreover, the summary counts `boundIfFree.isNone` without filtering by `rtEmitOK`.

   **Acceptable:** “58 functions fail the bound search even when declared calls cost zero. The check conservatively rejects positive-cost cycles. `loop_leaves` exhibits a loop for which no initial headroom suffices.” Compute the intersection with `rtEmitOK` explicitly before reporting “58 of 79.”

3. **`ExtRaises` does not require that protected objects survive.**  
   `RtCounts.lean:69–83`, `verification/continuity/map.json:3256`.

   `Raises.held` quantifies over cells in the **output** heap. Deleting a protected cell satisfies it. An external semantics that removes all cells, preserves `nextAddr` and returns an immediate satisfies the displayed `Raises` conditions, despite not leaving `P` alone.

   **Acceptable:** require protected-cell membership in both directions, or state that surviving protected cells are unchanged and that no new protected cells appear. The latter is sufficient for the existing count argument.

### Other review results

- `say_emitted` and `pair_emitted` genuinely instantiate the respective end theorems. I found no vacuity in those witnesses.
- The map records the end-theorem premises, and the linked-program limitation is explicit.
- I found no additional definite numerical error in `readBounds` from the runtime comparison. In particular, big-Nat modulo by zero and the out-of-bounds borrowed array getter justify their bounds of one.
- **Non-blocking:** distinguish the model's `string_append` from C more explicitly. `RtWitness.lean:35–40` admits identical exclusive arguments, whereas Lean's `object.cpp` asserts `s1 != s2` on the exclusive path. A future C interpretation needs an appropriate argument-validity restriction.

The refusal concerns the precision of the specifications and reported conclusions, not a Lean kernel failure.