# F1, delivery 1: the five priority topics
Read `REVIEW.md`: one section per topic, then ranked advice for F3, F4 and F5. FTLC 2233c557, lean-native cabc1177.

## Most important findings
1. **Decisions:** only the inliner and the vectorizer report. No pass counts the sites it considered. Refusals are stored by callee name and line, so two calls on one line show the same reason although the reasons differ (run). Reports switch off the function memo and the sharing of identical functions.
2. **Checked skipping:** it is a test on the inputs seen, off by default. FTLC's own check fails at `-Os` with `FTLC_VERIFY_MEMO=1`, because a policy choice goes through a check meant for "would do nothing" (run).
3. **Epochs:** simpler than LLVM's way, but they solve a problem of in-place editing that our passes do not have. Values are never kept between passes.
4. **Ranges:** sound without C's overflow rule, but the ordinary array check `(unsigned)i >= (unsigned)n` inside `0 <= i < n` is NOT removed. gcc and clang remove it (run).
5. **Scalar replacement:** one escape on a rare path keeps the whole object in memory (run). Loop promotion stops in silence above 128 blocks (run: 123 blocks yes, 131 no).

## First thing to do
- **F3:** one function gives result and record, keyed by position in the term. Prove `eligible d = false -> pass d = d`. Keep "switched off by policy" as its own outcome. A test for `unbox-scalar-tuple` must also see `rcDec x 0`.
- **F4:** begin with the unsigned relation `i < n`, step 1; then exact intervals. Compute facts afresh, never carry them. Count first what LLVM leaves.
- **F5:** begin by keeping scalar fields known across calls and releases (`UnboxScalarTuple.lean:145-158` drops them; my reasoning, not proved). Then escape per path. The 32-bit limit concerns `box`/`unbox` only, not fields.

## Checked by a run
`runs/run.sh FTLC CHECKED_FTLC` repeats all of them; output in `runs/output.txt`. It fetches the programs with `../programs.sh`.
R1 two calls on one line; R3 linked file with and without facts identical (one program); R4 gate check at -O1, -O2, -O3, -Os; R5 checked build on three programs; R6 fourteen redundant tests against gcc and clang-18; R7 four objects; R8 the 128-block limit; R9 the endless bit loop stays endless; R10 closed form over 2^32 rounds.

## Tried without the expected effect
- R2: the refusal at `-Os` without its own reason. My input was inlined, so the claim rests on reading only.
- R11: `low_isa` is missing from the key for identical functions. I could not produce wrong code from it. Not a proven bug.

Everything else is marked [read] in the review. Topic 3 is read only.

## How it was built
g++-14 -O1, then FTLC compiled itself; a second build with `-DFTL_CHECKED`. Memory limit 24 GB, no memory events. No timings are used as evidence for our compiler.

## Requests about other workers' files
None. The advice above is for the owners to decide.

## Limits
The records for F3, F4 and F5 are short: effort in lines and effect on compile time are missing. Full records follow in out/3.

## Taken from FTLC
Nothing. No text and no code was copied; the C test inputs are my own.

DONE
