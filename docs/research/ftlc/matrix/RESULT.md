# F1, delivery 3: coverage matrix and proposals
FTLC 2233c557, lean-native cabc1177. Read `PROPOSALS.md` (18 records, state of the work), then `MATRIX.md` (63 families, 6 compilers; data in `matrix.json`).

## What it says
1. **Make values into words first; LLVM then does the rest.** 39 of 63 families have no counterpart in lean-native, but for most
   of them LLVM works on our text once the values are words. Counters on `Nat`, tuples, counts and boxes hide them.
2. **P1, one word-counter theorem for all `Nat` loops, comes first.** Summing 20 MB: 13 ms as `for i in [0:n]`, 2 ms as a word
   loop. The shape is in 23 functions of 13 of 16 ordinary programs. The core theorem with its guard `n < 2^63` is proved in `E.lean`.
3. **P2, tuples and results in variables:** larger at one place (5 to 11 times, part of it the saved call), but rarer: 4 of the
   16 programs. An inlined pair that is taken apart at once still costs three allocations.
4. **P3, one theorem in place of four passes:** `n` equal steps are one power. Three instances are proved, among them `a*x+b` and
   Fibonacci. 20 million turns: 8 ms before, below 1 µs after. How often real programs have such a loop is not known.
5. **P4 tables** (4 times), **P5 accumulator** (2 times) and **P6 reciprocal** (2.1 times) follow. P6 has low priority: the 16
   programs hold one word division.
6. **Correction to out/2:** I ranked comparisons as sets first. Removing such a test gave no measurable gain. Use it as the
   format for facts, not as a pass of its own.
7. On my programs lean-native and stock Lean are about equally fast. The clear exception is one loop shape that
   `nat-countdown-spec` knows (8 ms against below 1 µs).
8. **From the second review:** P14 (loop split), P15 (refusal report) and P16 to P18 (our own build). Its measurements remove the
   reason for P10 (skipping passes saves at most 0.1 %) and rule out a function cache and the joining of identical functions.

P9 to P13 are the full records that F3, F4 and F5 still had to get. The questions of DECISION-ftlc are answered at the end.

## Checked by a run
`runs/run.sh` repeats all of it; output in `runs/output.txt`. The programs are in commit [`92b649bf`](https://github.com/lfglabs-dev/lean-native/tree/92b649bfce0eec449fcd3402adce3a513334071a/docs/research/ftlc),
not in this tree; `../programs.sh` fetches them, and the script stops if a file is missing or empty. R25 calls left in optimised loops; R26 pair, order test; R27 reciprocal
(C, clang-18); R28 table; R29 list recursion; R30 closed forms on `Nat`; R31 `Nat` range against word loop; R32 tuples, and three-way
against four-way order test; R33 FTLC keeps an unused argument and resolves a known function pointer; R34 proofs and their timings,
with a planted fault that the proof refuses; R35 count of places in 16 programs (`runs/census.py`), read from commit `b6fae0f6`
(head of #398, on main since then; the branch `bench/ordinary-suite` used at first is gone).
`check_matrix.py` found the pattern of every found cell and reran every "none found" search: 63 rows, 378 cells, 0 failures. One
cell, I8 for FTLC, has neither a line nor a search; it rests on run R33. The script also checks 143 more places (file, line, word
within 3 lines), 124 of them from the second review; with their lines moved by 40, 122 of these 124 are refused.
**Correction of 2026-12-27:** many cells named the first line that matched, not the transformation. All found cells were read again and
their patterns made exact; Q1 for lean-native was wrong and is now "none", M7 is now "part".

## Limits
- F2's 12 families are merged at the same pins; each such row says what was kept. F2's timings and [run F2] marks were not repeated.
- "None found" means this search in these folders. LLVM, GCC, Go and Wasmtime were fetched in part (folders in `MATRIX.md`).
  A found line shows that code exists, not that it fires. One cell (I8, FTLC) rests on a run, its line was not located.
- Timings are best of 11 on my own small programs, not the project's protocol. Some at 10 to 40 ns are at the clock's resolution.
- `C.lean`'s `list_*` lines and the second line of R27 are void (lifted as constants). Use `D.lean` and the first line.
- The proofs in `E.lean` are about Lean functions. The link to LNIR terms is not made. No pass was built.
- Effort is estimated from the size of existing passes. Compile-time effects are expectations, not measured.
- One old background command (FTLC `--diff-opt` waiting for input) was stopped at its time limit; R24 in out/2 settled its question.

## Requests about other workers' files
- F5: P12, then P2 (a), both in `Transform/UnboxScalarTuple.lean`. Please check against #420, which does loop variables.
- F4: P1 would give `i < n` for counting loops without a separate analysis; settle the order with the coordinator.
- F3: P9, P13, P15; P10 no longer for speed. Owner of `Driver`: P16 to P18. Coordinator: decide who builds P1.

## Taken from FTLC
Nothing. No text and no code was copied; ideas are named with file and line. Test programs and proofs are my own.

DONE
