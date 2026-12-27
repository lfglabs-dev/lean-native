# F2 out/2: loops and vectors
**Verdict: copy no FTLC loop pass. LLVM 23 has a counterpart for all but `vector_buffers`, but vectorises none of the loops of the 24 programs, because of what we hand it: calls, boxed state, Nat counters,
checks per element. The same LLVM needs 3 to 55 times less time (n = 1000) on plain words checked once. `feat/flat-loops` already gets this for one loop (about 1.5 s to 0.03 s).**
FTLC 2233c557, lean-native cabc1177. **[run]** = checked by a run; the rest is by reading. The matrix rows with file:line are in `rows.json`. FTLC files are in `src/ir`.
## How FTLC does it
- **Guards**: one block on the loop's only entry edge (`cfg.cpp:503`, `vectorize.cpp:904`). It ANDs: enough iterations, no wrap (`unroll.cpp:38`), stores apart from other bases (`vectorize.cpp:124, :931-975`);
  one branch (:976). If it fails, the **untouched scalar loop** runs; that loop is also the remainder (:1199). Two different local objects need no check (:19). SLP has no run-time guards (`slp.cpp:134-155`).
- **Reductions**: integer add, sub, xor, and, or, min, max and counts, by wrapping and lattice laws; float sums only in order (:1156-1181). `reassoc.cpp:15-31` adds multiplication, never floats.
  Tail recursion takes only addition (`tailrec.cpp:214`). All these laws hold for Lean machine words, none as such for boxed `Nat`.
- **Profit**: fixed shapes and sizes, no cost model for loops (constant trip under 8 refused, `vectorize.cpp:254`; unroll limits `unroll.cpp:65-72, :468`); SLP compares gain and cost (`slp.cpp:876-886`).
- **Refusals**: calls, several blocks, uncounted loops (:250), values used after the loop (:252), float reductions. `--facts` reports each reason: worth having.
- **C rules used**: signed overflow (`widen.cpp:269, :639`, `unroll_jam.cpp:44-50`), an earlier access proves a pointer valid (`licm.cpp:98`). In Lean: a range theorem or a guard, else not applicable.
## LLVM 23 on our code [run] (`-O3`, remarks in `raw/`)
| build of the 24 programs | functions with a refused loop | with a call in the loop | loops vectorised | SLP groups |
|---|---|---|---|---|
| main | 146 | 134 | 0 | 1 |
| `feat/flat-loops` | 149 | 135 | 0 | 3 |
| `feat/safe-loops` | 263 | 212 | 0 | 3 |

(`run_main`, our boilerplate, is left out.) On main most loops never reach LNIR: `while`, `foldl` and `for x in a` are `unsafe` (`LCNFIngest.lean:702`), floats are refused (:131); clang compiles them from `stock.c`.
Per pass, on small C loops (`raw/table.txt`) and on our programs:
- vectorize: on; does more than FTLC (runtime checks for `a[i]*(i+1)`), but no in-order float sums (gcc does). slp, unroll, widen, narrow, reassoc, ifconvert: on. We switch unrolling off for the Nat countdown.
- unswitch: on, FTLC's result was worse. tailrec: 78 recursions became loops, `*` too. licm: 391 hoists, 631 loads stuck behind possible writes. unroll_jam: off by default.
- vector_buffers: LLVM cannot, `lean_alloc` and reference counts hide it. The only family where the work would be ours.
## What plain loops would give [run]
ns per element, n = 1000, one pinned core, 33 samples in alternating rounds, same clang, equal results at 11 sizes, five planted faults caught. "Today" cells vary up to 40 % between binaries.
| loop | today | words, checked once | same, `-march=native` |
|---|---|---|---|
| `while` over two UInt64 | 15.6 | 0.282 | 0.036 |
| ByteArray sum: check kept / removed | 1.455 | 0.403 / 0.148 | 0.414 / 0.028 |
| Array Nat: sum / map | 0.844 / 1.763 | 0.178 / 0.293 | 0.054 / 0.102 |
| FloatArray: scale / dot in order | 1.730 / 3.143 | 0.168 / 0.503 | 0.060 / 0.509 |
- These are hand-written C loops: a bound on the gain, not a compiler result. Confirmed end to end for the first only: `feat/flat-loops`, 10^8 rounds, 1.48-1.74 s to 0.03 s (3 runs, no formal timing).
- **Trap**: with FMA allowed (`-march=native`), clang contracts `s + a*b`: twice as slow, and another result for 539 of 1000 random arrays at n = 10. `-ffp-contract=off` cures both; needed before any `-march`.
## Records (sources: FTLC lines above; LLVM/GCC lines in `rows.json`; effort is my estimate)
1. **Loop checked once.** Trigger: counted loop over an array with per-element bounds, tag or exclusivity checks and no other effect. Requirements: the guard implies every check; the original loop runs if it fails, so panics,
   shared arrays and big Nats stay as in stock. C rule: none. Proof: `guard = true → fast s = slow s`, by induction on the count; for Nat sums: tags set, values < 2^32, n < 2^30 ⇒ sum < 2^62. Assumed: LLVM, runtime layout.
   Refuse: call or write to the array's length in the body, second array shorter, possibly endless loop with an effect. Planted faults: drop the exclusivity, tag or size test (all caught in `raw/scripts/handover`).
   Effort 600-1000 lines, risk medium. Hypothesis: at least 50 % less time on the four array loops at n = 1000; refuted by the same bench on compiler output. Compile time: two loops instead of one; not measured.
2. **Loop split at the array length** (gcc `tree-ssa-loop-split.cc` [run: gcc vectorises `v_checked_sum`, clang and FTLC do not]). Run to `min n size`, then the original loop. Theorem: a fold over `[0,n)` is the fold over `[0,m)` then `[m,n)`.
   Assumed: as 1. Refuse: a length that changes in the loop. Fault: `m+1`. Effort 200-400 lines, risk low. Hypothesis: at least 60 % less on the ByteArray sum; refuted by the "check kept" row's bench. Compile time as 1.
3. **Refusal report**: collect LLVM's remarks per Lean definition (`raw/scripts/remarks.py`; FTLC `vectorize.cpp:464`). Trigger: a flag. No semantics, no proof; test: a loop with a call must be named. About 100 lines.
   Hypothesis: calls explain at least 80 % of refusals (92 % here); refuted on another suite. Compile time 0 % when off.
4. **Not worth it now**: unroll-and-jam, unswitching, SLP, accumulators of our own. `vector_buffers` for small arrays needs an escape proof first; I have no number for it.
## Asked of the owners (I changed nothing)
- `feat/flat-loops`: `eligible` (`FlatLoopsCompile.lean:71`) skips a function marked `@[noinline]`, and the receipt then says "no loop with several variables". [run] Same loop without the mark: flat. Say the real reason, or allow it.
- `feat/safe-loops`: `lake build lean-native` does not build `SafeLoops.olean`; `safeLoopsDir?` (`BuildExe.lean:356`) then gives `none` and nothing changes, silently [run]. Build it with the driver, or fail loudly.
- After both: the calls inside the loops are what is left. F4: guard facts for record 1. F3: record 3 fits the observatory.

**Taken from FTLC**: nothing.

DONE
