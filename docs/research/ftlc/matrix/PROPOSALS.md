# Proposals from the review of FTLC's IR optimiser

FTLC 2233c557 (paths below `src/ir`), lean-native cabc1177 (paths below `LeanNative`). **[run Rn]** = checked by a run, output
in `runs/output.txt`; the programs and `E.lean` are in commit [`92b649bf`](https://github.com/lfglabs-dev/lean-native/tree/92b649bfce0eec449fcd3402adce3a513334071a/docs/research/ftlc), not in this tree (`../programs.sh`
fetches them). Everything else is read in the source. The other compilers' places are in `MATRIX.md` under the row
named in each record. **[F2]** = measured in the second review (`../loops`, `../measurements`), not repeated by me.
Timings of P1 to P8: AMD EPYC, best of 11, one core, my own small programs. They show what is possible at one place, not what a real program gains, and they do not follow the project's benchmark protocol.

Terms. *Effort* is in changed lines, estimated from the size of existing passes (`NatCountdownSpec` 84 lines with 413
lines of proof, `UnboxScalarTuple` 175, `InlineCases` 375). *Compile time* is my expectation, not measured, unless marked.
Each hypothesis is for the project's protocol (at least 11 pairs, gain at least twice the A/A noise).

**Compile time, hypothesis for each pass proposed here (P1 to P8, P11, P12, P14):** at most 1 % more time of `build-exe` on
F2's five programs, unless the record says otherwise. All our LNIR passes together take 0.05 to 0.11 % of it today [F2].
*Refuted* by F2's stage timing.

## State on 2026-12-27, 01:30 UTC

Pull requests as GitHub showed them. The matrix reads cabc1177. Four of its cells, marked **branch only**, name a file of an open pull request
instead (#386 twice, #414, #420); no other open one is part of it.

| | State | Where |
|---|---|---|
| FTLC as a source, rule for reuse | merged | [#421](https://github.com/lfglabs-dev/lean-native/pull/421) |
| P2 (a), objects that only cross a join | open, under review | [#426](https://github.com/lfglabs-dev/lean-native/pull/426); related: [#410](https://github.com/lfglabs-dev/lean-native/pull/410) |
| P2 (c), loop variables | open | [#420](https://github.com/lfglabs-dev/lean-native/pull/420) |
| P9 decision records | open | [#429](https://github.com/lfglabs-dev/lean-native/pull/429) |
| P11 ranges | open, under review | [#433](https://github.com/lfglabs-dev/lean-native/pull/433) |
| P12 scalar fields after a release | open, for releases; after a call the fields are still forgotten | [#430](https://github.com/lfglabs-dev/lean-native/pull/430) |
| P17 two clang runs at once | open | [#431](https://github.com/lfglabs-dev/lean-native/pull/431) |
| P1, P2 (b), P3 to P8, P10, P13 to P16, P18 | no pull request known to me | |

## Order

| | Proposal | Best case seen | Places in 16 ordinary programs [run R35] | Proof risk |
|---|---|---|---|---|
| P1 | One word-counter theorem for all `Nat` loops | 6 to 7 times; to constant time for `+3` | 23 functions, 13 programs | low, core proved |
| P2 | Results and tuples in variables | 5 to 11 times | 6 reads of results, 2 programs; 18 + 12 local reads, 4 programs | high |
| P3 | Closed forms from one theorem on repeated steps | 8 ms to under 1 µs | not counted | low, core proved |
| P4 | Small finite functions as tables | 4 times | not counted | low |
| P5 | Accumulator for recursion over a monoid | 2 times | not counted | medium |
| P6 | Reciprocal before the loop | 2.1 times | 1 word division, 24 on `Nat` | medium |
| P7 | Tell LLVM what the runtime calls touch | not measured | not counted | none, but trust grows |
| P8 | Comparisons as sets | none measured | | low |
| P9 to P13 | Records, gate, ranges, scalar fields, two-level test (F3, F4, F5) | | | |
| P14 to P18 | From the second review: loop split, refusal report, three savings in our own build | see the records | | none to low |

The counts are places that have the shape, in the text before LLVM, without the 8 held-out workloads. For P1 and for
results in P2, `main` and the loops specialised in it are left out, since they mostly run once (with them: 42 and 29).
**P2 has the larger effect at one place, P1 the broader reach**: tuples taken apart at once occur in number only in
`state_monad`, results outside `main` only in `json_parse` and `state_monad`. A place is not yet a hot place.

---

## P1. One word-counter theorem for all `Nat` loops

- **Source.** Idea: FTLC `widen.cpp:463` (a counter gets the wide type if its range is known). Matrix L14. Ours today:
  `Transform/NatCountdownSpec.lean:45-63`, one exact shape: one `UInt64` accumulator, and the predecessor converted.
- **Trigger.** A loop over `Nat` with step 1, down to 0 or up to a bound fixed in the loop (`for i in [0:n]`), with any
  number of state variables; the counter is used only in comparisons, as an index, or converted to a word.
- **Correct if** the bound is below 2^63 (tagged) at entry, the body does the same on the word as on the `Nat`, and the
  counter does not escape as an object.
- **Lean legality.** C uses "signed overflow is undefined". We use a guard at entry: if `n` is a small tag, the word loop;
  otherwise the old loop. No turn needs a test, since the counter only moves between 0 and `n`.
- **Proof.** Proved in `E.lean`, no `sorry`: `loopW_eq` (any state, any body with `g s w = f s w.toNat`), `guarded` with the
  entry test `n < 2^64`, and `guarded63` with the test of this proposal, `n < 2^63` **[run R34]**. To do: the same for counting up (`i` to `n - i`), and the link from LNIR
  terms to `f` and `g`. *Assumed:* the `Nat` shims do what `NatShimSpec` says, as today.
- **Refuse.** Bound changed in the loop; counter stored in an object or passed on as `Nat`; step 0 or a step that can jump
  over the end; body that calls code with the `Nat` itself. **Planted faults:** guard `n <= 2^64`; body given `w` in
  place of `w - 1`; reference count of the bound not released on the fast path.
- **What it cannot reach [F2].** `unsafe` declarations never enter LNIR (`IR/LCNFIngest.lean:702`), and F2 found that most
  loops written with `while`, `foldl` or `for x in a` end there. An LNIR pass sees none of them; they need `feat/flat-loops`.
- **Extension (F2, loops record 1).** The same guard can also test tags, sizes and exclusivity of arrays once. *Hypothesis:* at
  least 50 % less time on four array loops at n = 1000 (hand-written C bound: 79 to 90 % less). *Refuted* by the same bench on
  compiler output. Before any `-march=native`: `-ffp-contract=off`, or float results change [F2].
- **Effort.** 250 to 400 lines of pass (replaces 84), 500 to 900 of proof. Risk low for the loop, medium for the counts.
- **Hypothesis.** Loops with a simple body: at least 30 % less time (seen: byte sum 13 ms to 2.0 ms [run R31]; `acc + 3`
  6 ms to below clock resolution, `acc*3+1` 8 ms to 2.0 ms [run R34]). *Refuted if* the ordinary suite gains under 2 % in
  every program. **Known limit:** where the body is slow the gain is nil (`count_nat` 15.4 against `count_word` 15.3 ms).
- **Compile time.** One walk per function; one copy of each loop more, so code grows. Limit the size and record refusals.

## P2. Results and tuples in variables (worker and wrapper)

- **Source.** FTLC `register_args.cpp:140` (arguments), `:361` (`return_in_registers`), `memory.cpp:1283` (`sroa`).
  Matrix M1, M7, I4. Branch `refs/pr/420` does loop variables; I found nothing for results.
- **Trigger.** (a) A constructor whose fields are read in the same function; (b) a function that returns a fresh
  constructor on some path, and a caller that takes it apart; (c) a loop state that is a tuple.
- **Correct if** nobody can see the object: not stored, not passed on, no `isShared` on it, address not compared; each
  field is counted as if the object had been built and released.
- **Lean legality.** C needs "address not taken". We need a checked escape test on the term. LLVM cannot do it for us: the
  allocation and `lean_dec_ref_cold` are opaque, so three allocations stay even in `usePair` **[run R26]**.
- **Proof.** (a) "`alloc x fs; k` and `k` with `proj i x` replaced by `f_i` give the same result, and the heap differs by
  `x` only." (b) `f a = wrap (worker a)` by unfolding, then (a) at the call. *Assumed:* allocation does not fail, as now.
- **Refuse.** Object stored or returned further; closure call; boxed copy of the function used through `lean_apply`;
  `Nat` field without its increment. **Planted faults:** one missing increment; fields swapped; worker used where the
  object escapes on a rare path.
- **Effort.** (a) 150 to 250 lines on `UnboxScalarTuple.lean:107-165`; (b) 300 to 500 and a second LNIR signature per
  function; (c) see #420. Proof is large: heap and counts change. Do (a) first.
- **Hypothesis.** `state_monad` at least 15 % faster with (a); a tight loop through a pair at least 3 times with (b)
  (seen: 252 to 49 ms and 119 to 11 ms [run R32]; in both the scalar form also saves the call itself, so the share of the tuple alone is smaller). *Refuted if* `state_monad`
  gains under 5 %, or allocations per run stay the same.
- **Compile time.** (a) linear; (b) needs one summary per function, computed once.

## P3. Closed forms from one theorem on repeated steps

- **Source.** FTLC has four separate pieces: `constants.cpp:1091` empty loops, `:1121` constant loops, `:1215` counting
  loops, `bitloop.cpp:152` bit loops. Matrix L4 to L8. LLVM and GCC also keep them apart.
- **General form.** Steps are data `M` that act on states; `mul p q` acts as "first `q`, then `p`". Then `n` steps are one
  power, computed in about log2 n rounds. **One theorem, `fast_eq`, for every instance** (`E.lean`, proved).

  | Instance | Covers | State |
  |---|---|---|
  | `x ↦ a*x + b` | sums of a constant, products, geometric sums, linear generators | proved |
  | `x ↦ (x & k) ^ f` | repeated and, or, xor with constants | proved |
  | two values that feed each other linearly | counter and total, Fibonacci | proved |
  | bit matrix on 64 bits | shifts with xor, CRC with a fixed or zero input | not done |

  A new family needs only its `act_mul`, not a new pass. An unused result needs nothing at all, once the loop is known to
  end. A constant start and count is evaluation of the same function.
- **Trigger.** After P1: a loop whose body is a chain of `+ - * & | ^ <<` with loop constants, and no call or store.
- **Correct if** the step read from the body equals `act p`, and the count is exact.
- **Lean legality.** Wrapping arithmetic is a ring, so no overflow rule is used. FTLC needs "the loop ends"; our counter
  comes from a `Nat`, so this is a fact, not an assumption.
- **Proof.** `rep (act p) n x = fast p n x`, then `body = act p` by simplification for each recognised body.
- **Refuse.** Body that reads memory, calls, or uses the counter in a product of two varying values (`acc * i`); floating
  point; count not known at entry. **Planted fault:** factors in the wrong order; the proof refuses it **[run R34]**.
- **Effort.** 200 to 300 lines of pass, 150 to 250 of proof on top of the 40 that exist. Low risk.
- **Hypothesis.** Loops of this form with over 1000 turns at least 10 times faster (seen: `acc*3+1`, 20 million turns, 8 ms
  as `Nat` loop, 2.0 ms as word loop, below 1 µs by the power; Fibonacci 6 ms to below 1 µs [run R34]). *Refuted if* no
  ordinary program has such a loop. **I expect few hits, so count first.** LLVM already does the first row for `a = 1`.
- **Compile time.** Small: the match looks at innermost loops only. For short loops the power is slower; test `n` against
  a measured limit.

## P4. Small finite functions as tables

- **Source.** FTLC `constants.cpp:1794` `form_value_tables`; Go `walk/switch.go` `tryLookupTable`. Matrix V13.
- **Trigger.** A pure function of one `UInt8` (or a `Fin n`, n at most 256) with a scalar result and at least 4 tests.
- **Correct if** the table has the value of the function at every argument.
- **Lean legality.** No C rule. The function must be total and without effects, which a term without calls is.
- **Proof.** `∀ c : UInt8, table[c] = f c`, by evaluation of 256 cases: no rule per operator is needed, so one theorem
  covers every such function. *Assumed:* constant data is emitted correctly.
- **Refuse.** Argument wider than a byte without a range fact; calls, panics, allocation; result an object.
  **Planted faults:** one wrong entry; table of 255 entries.
- **Effort.** 150 to 250 lines and a constant array in LNIR if it has none; proof 80 to 150. Low risk.
- **Hypothesis.** Byte classifiers with 4 or more tests at least 2 times faster in a loop (seen: 62 to 15 ms [run R28]).
  *Refuted if* `json_parse` or `wordcount` gains under 2 %. My loop uses random bytes, which is the best case for a table;
  repeat it with real text. A table costs up to 2 KB of cache.
- **Compile time.** 256 evaluations per candidate.

## P5. Accumulator for recursion over a monoid

- **Source.** FTLC `tailrec.cpp:134-164`, for `+` only **[run R12, out/2]**. Matrix L2.
- **Trigger.** `f (x :: xs) = g x ∘ f xs` with `∘` one of `+ * &&& ||| ^^^` on words, or `Nat` addition and product.
- **Correct if** `∘` is associative with a unit, and `g x` has no effect that must follow the call.
- **Lean legality.** FTLC and LLVM use facts about integers; Lean has the instance as a theorem. `Nat` works too, since it
  is exact. Floating point is not associative: refuse.
- **Proof.** `go xs a = a ∘ f xs` by induction, for any associative operation with a unit: one theorem for all operators.
- **Refuse.** Subtraction, floating point, `x :: f xs` (that is a different transformation), two recursive calls, a panic
  after the call. **Planted fault:** arguments swapped for an operation that is not commutative.
- **Effort.** 200 to 300 lines, proof 300 to 500 because releases move before the call. Medium risk.
- **Hypothesis.** Such recursion at least 1.5 times faster and without stack use (seen: 8.3 to 4.2 ms [run R29]).
  *Refuted if* no ordinary program contains it. Note: **stack overflow disappears**, which is a visible change for the better.
- **Compile time.** One look at each self-recursive function.

## P6. Reciprocal before the loop

- **Source.** FTLC `constants.cpp:492`, 32 bits only. gcc and clang-18 keep the division **[runs R21 in out/2, R27]**.
  Matrix V9.
- **Trigger.** `x % d` or `x / d` on words in a loop where `d` does not change, turns not known to be few.
- **Correct if** the multiplier is that of Granlund and Montgomery for all `x < 2^64`, `2 <= d`.
- **Lean legality.** FTLC uses "division by 0 is undefined". In Lean `x / 0 = 0` and `x % 0 = x`, so 0 and 1 need their
  own path before the loop.
- **Proof.** `∀ x d : UInt64, 2 <= d → mulShift x (recip d) = x / d`, over `Nat`. One theorem for constants too.
- **Refuse.** `d` changed in the loop; signed division with the same formula; few turns. **Planted faults:** no case for
  0; multiplier rounded down (must fail for `d = 7`).
- **Effort.** 150 to 250 lines, proof 200 to 400. Medium risk: 128-bit arithmetic.
- **Hypothesis.** Loops led by such a division at least 1.5 times faster from 8 turns on (seen: 37 to 17 ms [run R27], in C;
  values equal for 12 divisors). *Refuted if* the limit lies above 100 turns. **Low priority:** the 16 programs have one
  word division; the other 24 are on `Nat` and need P1 first.
- **Compile time.** Negligible.

## P7. Tell LLVM what the runtime calls touch

- **Source.** FTLC `alias.cpp:379`, `:477` compute "writes nothing", "does not keep the pointer". Matrix M6, I7.
- **Trigger.** Calls such as `lean_nat_big_add`, `lean_nat_big_lt`, `lean_dec_ref_cold`, for which LLVM must assume that
  they write everything: range bounds are reloaded every turn, bounds checks stay **[run R25]**.
- **Correct if** the attribute is true for the C code. `lean_nat_big_lt` reads its arguments only. `lean_nat_big_add`
  allocates but changes no object that we can see. `lean_dec_ref_cold` may run finalisers and free: **give it nothing**.
- **Lean legality.** This is a claim about C code. Nothing in Lean proves it, so the trusted base grows.
- **Proof.** None. Write each attribute with its reason in one file and test it.
- **Refuse.** Any call that can run a task, a closure or a finaliser. **Planted fault:** mark the release as "reads only";
  a test that reads through a released parent must then fail, or the test is too weak.
- **Effort.** 30 to 60 lines. No proof risk, but review risk.
- **Hypothesis.** `Nat` range loops at least 10 % faster without P1. *Experiment:* edit the attributes in the kept `.ll` by
  hand and time it, before anything is built. *Refuted if* the reloads stay. **P1 makes most of it unnecessary.**
- **Compile time.** None.

## P8. Comparisons as sets of {less, equal, greater}

- **Source.** FTLC `jumpthread.cpp:143`; simple and good. Matrix V7. In out/2 I ranked this first. **I correct that:** clang
  23 leaves the test in `lt3`, but removing it gave no measurable gain (four-way and three-way both 49 to 56 ms [run R32]).
- **Trigger.** A test on two values that an earlier test on the same values already decides.
- **Correct if** the known set lies inside the asked set (true) or shares nothing with it (false).
- **Lean legality.** Total order on words and `Nat`: theorems. Floating point has a fourth case, "unordered": refuse.
- **Proof.** One theorem over the 8 subsets, by `decide`. It replaces a table of pairs.
- **Refuse.** Signed fact used for an unsigned test; a variable bound again. **Planted fault:** "not less" read as "greater".
- **Effort.** 80 to 120 lines, proof 60 to 100.
- **Hypothesis.** At least 1 % of tests removed in the 16 programs after `-O3`. *Refuted* if the count is lower.
  **Expected change of run time: none; compile time at most 1 %.** Use it as the fact format of F4's work, not as a pass of its own.
- **Compile time.** Linear with a table of facts per path.

---

# Records owed to F3, F4 and F5 (short form in out/1)

## P9. One function gives result and record (F3)
- **Source.** `facts.h`, `pipeline.cpp:901` (records switch memo off: do not copy that). Matrix Q2.
- **Trigger.** Every place where a pass decides, when the user asks for records.
- **Correct if** the first component is the ordinary pass, and considered = applied + refused + not eligible.
- **Lean legality.** No C rule involved.
- **Proof.** `(passRec d).1 = pass d`, then as `optimizeModuleCore_eq` (`Transform/Pipeline.lean:79`). *Assumed:* JSON writer.
- **Refuse.** Records that do not add up. **Planted fault:** two sites in one declaration with different reasons; both must appear.
- **Effort.** 60 to 120 lines per pass, 20 to 60 of proof. Low risk.
- **Hypothesis.** Same output byte for byte. **Expected change of run time: none; compile time at most 3 % more with records on,
  0 % off.** *Refuted* by one differing byte or by the stage timing.

## P10. The gate as a theorem (F3)
- **Source.** `pipeline.cpp:274-415`, checked in one build only (out/1, topic 2).
- **Trigger.** Each declaration, before each pass.
- **Correct if** `eligible d = false -> pass d = d`. The converse (eligible means it fires) is not needed for
  safety; report it as a number.
- **Lean legality.** No C rule involved. **Proof.** Structural induction per pass; no assumption.
- **Refuse.** Skip nothing where the gate has no theorem. **Planted fault:** leave out `rcDec x 0`, which `UnboxScalarTuple.lean:150` deletes: the proof must fail.
- **Effort.** 15 to 40 lines per pass, 40 to 120 of proof. Low risk.
- **Corrected by F2's measurement.** I had proposed this to save compile time. All our LNIR passes together take 0.5 to 4.8 ms;
  skipping those that change nothing saves at most 0.1 % of a build. **Do not build it for speed.**
- **Performance hypothesis. Expected change of run time: none; compile time at most 0.2 % more or less** (the gate is one more walk,
  the passes themselves take 0.05 to 0.11 %). *Refuted* by F2's stage timing.
- **What is left (hypothesis).** The theorem gives "not eligible" in P9 a meaning. *Refuted if* P9's sums add up without it.

## P11. Ranges, first `i < n` (F4)
- **Source.** `ranges.cpp:100`, `:281`; does not decide `i < n` (out/1, R6). Go `prove.go` does. Matrix V6, L12.
- **Trigger.** Counter with step 1 and a bound fixed in the loop; test `i < n` in the body.
- **Correct if** `start < n` at entry and the back edge is taken only if `i + 1 < n`.
- **Lean legality.** The unsigned relation gives "no wrap" by itself; no overflow rule. `a[i]!` keeps its panic if undecided.
- **Proof.** Invariant over the back edge, for every width. No assumption. With P1 the counter theorem already gives it.
- **Refuse.** Bound changed; array replaced by one of unknown size; second back edge; step 2 without a no-wrap condition.
  **Planted fault:** `<=` for `<`.
- **Effort.** 200 to 350 lines, proof 200 to 400. Medium risk.
- **Hypothesis.** At least half of the checks left after `-O3` in user loops vanish. *Refuted* by F4's own count. Run time: at least
  50 % less on the `ByteArray` sum of P14 where the range is decided (C bound there: 63 % less), under 2 % on the 16 ordinary
  programs. *Refuted* by the same bench on compiler output.
- **Compile time.** Facts are computed afresh at each use: one more walk per pass. FTLC does the same.

## P12. Scalar fields stay known across calls (F5)
- **Source.** `memory.cpp:1283` works on (offset, size, type). Ours: `UnboxScalarTuple.lean:145-158` forgets all fields at each
  call, release, reuse and join body. Matrix M1.
- **Trigger.** Read of a scalar field of a known constructor after a call or release.
- **Correct if** the field variable is not bound again. Its value is a copied word, so freeing the object does not matter.
- **Lean legality.** No C rule; objects do not change while shared, and `reuse` makes a new binding.
- **Proof.** Split the invariant into a scalar part (kept) and an object part (emptied as now). No assumption.
- **Refuse.** Object fields after a release; variable bound again. **Planted fault:** keep object fields too.
- **Effort.** 30 to 60 lines, proof 100 to 250. Medium risk, since the present invariant speaks of the heap.
- **Hypothesis.** At least 5 % of the scalar field reads in the 16 programs vanish. *Refuted if* under 1 %. Run time: at most 2 % less
  in each of them, so probably not visible; *refuted* by one program that gains more. It saves loads, not
  allocations; for those see P2 (a). For objects that escape on a rare path only, build them there; count first (out/1).
- **Compile time.** The environment grows; linear in practice, limit its length and record a refusal.

## P13. Compare two levels, with a planted difference (F3, test owners)
- **Source.** `driver/run.cpp:176`; it finds a planted difference **[run R24, out/2]**. Matrix Q1.
- **Trigger.** Any test program without input from outside.
- **Correct if** a difference is reported exactly when one exists: same output, exit code and panic text with passes on, off, stock.
- **Lean legality, proof.** None needed: a test, not a proof. It covers what the proofs do not: shims, printer, LLVM.
- **Refuse.** Programs that print addresses, times or `dbgTrace` of sharing. **Planted fault:** one changed constant in the output of one pass.
- **Effort.** 100 to 150 lines of driver. No proof.
- **Hypothesis.** Finds every one of 10 planted faults on the ordinary suite. *Refuted* by one that is missed.
- **Performance hypothesis. Expected change of run time: none; compile time of users: none (0 %),** since only the test driver
  changes. The tests take at most 2.5 times as long. *Refuted* by the time of the test job.

---

# Records from the second review (F2)

Short form; numbers are F2's, places were looked up again at the pins. Every hypothesis is untested on compiler output.
The last three, on our build, use no C rule and need no semantic proof: the linked code should stay the same.

## P14. Loop split at the array length
- **Source.** GCC `tree-ssa-loop-split.cc:566`, `-O3`. Matrix L12. gcc vectorises the checked sum, clang and FTLC do not [F2].
- **Trigger.** Counted loop to `n` with step 1 and the test `i < size` in the body, `size` fixed in the loop.
- **Correct if** the first loop runs to `m = min n size` and the old loop goes on from `m` with the same state.
- **Lean legality, proof.** No C rule. A fold over `[0,n)` is the fold over `[0,m)`, then over `[m,n)`; panics stay in the second.
- **Refuse.** Length that changes in the loop; array replaced in the loop; step other than 1; early exit before the test.
  **Planted faults:** `m + 1`; the second loop left out, which loses the panic.
- **Effort.** 200 to 400 lines, low risk (F2). Unlike P11 it needs no proof that `n <= size`.
- **Hypothesis.** At least 60 % less time on the `ByteArray` sum (C bound: 0.403 to 0.148 ns per element). *Refuted* by that bench on
  compiler output. *Try first, also a hypothesis:* LLVM's own pass `irce`, which its default pipeline does not run, may do it.
- **Compile time.** Two loops for one, so the text of such a function can double; not measured.

## P15. Refusal report from LLVM's remarks
- **Source.** FTLC `vectorize.cpp:464-469` names the reason. Matrix Q2. P9 covers our passes, this covers LLVM's.
- **Trigger.** A flag: collect clang's missed-optimisation remarks per Lean definition.
- **Correct if** the program is the same byte for byte with and without the flag, and each remark names the definition it is about.
- **Lean legality, proof.** No semantics, no proof. *Assumed:* clang's remarks say what clang did.
- **Refuse.** A remark without a known definition is listed as "unknown", not dropped. **Planted fault:** a loop with a call must be
  named with that reason; a loop that is vectorised must not appear.
- **Effort.** About 100 lines, low risk.
- **Performance hypothesis. Expected change of run time: none; compile time 0 % with the flag off, at most 5 % more with it on.**
- **Hypothesis.** Calls explain at least 80 % of refused loops (134 of 146 functions, 92 %, in F2's 24 programs). *Refuted* on another suite.

## P16. Stored runtime bitcode
- **Source.** `Driver/BuildExe.lean:1095-1100` compiles the runtime in each build; a ready `.bc` is already accepted (`:1077`), not shipped.
- **Trigger.** Every `build-exe` that needs the runtime as bitcode.
- **Correct if** clang, flags, headers and source are the same: key by their hash. **Proof.** None. *Assumed:* clang, file system, hash.
- **Refuse.** Another clang, flag, header or source: build it as today. **Planted faults:** a changed flag must miss; a damaged file
  must be built again.
- **Effort.** 40 to 80 lines, low risk. **Saves** 16 to 85 ms per build, measured on the clang calls alone.
- **Hypothesis. Expected change of run time: none** (same linked code). Compile time: at least 4 % less on `poly_eval`. *Refuted* by
  F2's stage timing on the real change.

## P17. Two clang runs at once
- **Source.** `Driver/BuildExe.lean:1058-1100`: `stock.o` and `lnir.o` do not depend on each other. Needs two cores.
- **Trigger.** Every hybrid `build-exe`; on one core the two runs only alternate.
- **Correct if** outputs are separate and both exit codes are checked before `nm`. **Proof.** None. *Assumed:* as today, clang.
- **Refuse.** Shared output or temporary files. **Planted faults:** either run fails, then the build must fail; both fail, then both
  messages must appear.
- **Effort.** 30 to 60 lines, low risk. More peak memory, not measured.
- **Hypothesis. Expected change of run time: none.** Compile time: with P16 at least 10 % less on the four small programs (clang calls alone: 12 to 18 %; `JsonTape` 3 %). *Refuted* as P16.

## P18. One checked lowering
- **Source.** `Driver/BuildExe.lean:465-471` lowers and checks; `Driver/ArtifactCache.lean:740-760`, `:886` does it again.
- **Trigger.** Every build that stores or checks an artifact after the cone was lowered.
- **Correct if** module and signatures are identical. **Proof.** `rfl`, if the checked value itself is passed on.
- **Refuse.** A module read back from disk is always checked again. **Planted fault:** a changed declaration must not reuse the old value.
- **Effort.** 80 to 150 lines, low risk.
- **Hypothesis. Expected change of run time: none.** Compile time: at least 4 % less on `json_parse` and `JsonTape` (upper bounds
  6.8 and 5.6 %; F2 also measured the held-out `calculator`, which is not used here). *Refuted* by the time of the cone stage.

## What F2's measurements rule out
- **Function cache: saves nothing.** With a filled cache the LLVM text stage takes 2 to 693 ms longer. A hit is parsed, checked and lowered
  again (`Driver/ArtifactCache.lean:769-790`); that is why it can be trusted. F2 asks to have it off by default.
- **Joining identical functions (matrix I6): at most 8 %**, in two of five programs; 0 to 0.6 % in the others. Not worth it.
- **Skipping passes: at most 0.1 %** (P10). Functions spread over 4 cores: at most 2 to 20 %, nothing on one core.

---

# The questions of DECISION-ftlc

| Question | Answer |
|---|---|
| Is eligibility complete? | Provable per pass: P10. "Complete" should mean "false implies unchanged", not "true implies gain". |
| Is invalidation correct? | Do not carry facts between passes; then there is nothing to prove. FTLC's stamps are set by hand and checked in one build only. |
| Do passes compose? | Yes, by chaining the preservation theorems, as `optimizeModuleCore_eq` does. That does not say the order is good: measure it. |
| Are runtime guards sound? | Pattern: `(if guard then fast else slow) = slow`. Proved once for loops (`guarded63`, P1). The guard must be tested once, before the first effect. |
| Register assignment | LLVM does it for us. For direct machine code see `../registers/RESULT.md`: count refusals for lack of registers first. |
| Function cache, sharing of functions | Neither, see "What F2's measurements rule out". |

**Missing families.** Reference counts and boxing (matrix M8, M9) have hardly any counterpart elsewhere: LLVM pairs
Objective-C counts only, Go avoids allocation for small values. For ours, count pairs around a loop and unboxing across whole
functions (`Transform/ClosureUnbox.lean`, not wired) are the open parts. Nobody else will do them for us. Ordinary word
optimisation needs hardly any new pass of ours: LLVM does it once the values are words, which is why P1 and P2 come first.
The exception found by F2 is the loop split (P14).

**Simpler than what is usual:** P3 (one theorem for four passes), P4 (evaluate instead of rules), P8 (sets instead of pairs),
P5 (one theorem for all operators).

**Do not take from FTLC:** facts from types on memory, `nsw` and `inbounds`, "loops end" without proof, division by 0 as
undefined, limits without a message, 1480 lines of rewrite rules without a stated reason for ending.
