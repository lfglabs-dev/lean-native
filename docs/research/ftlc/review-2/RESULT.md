# F1, delivery 2: the rest of FTLC's IR optimiser and the driver
Read `REVIEW.md` (seven topics, then ranked advice). FTLC 2233c557. Delivery 3 (coverage matrix, full proposals) follows.

## Most important findings
1. **One rule for comparisons.** FTLC codes `<`, `==`, `>=` and so on as subsets of {less, equal, greater}. A known fact decides a later test by "is inside" or "shares nothing". This is one theorem instead of a table of pairs and uses no C rule. FTLC does not chain facts: from `a>3` and `b>a` it does not get `b>3` (run).
2. **Closed forms are narrow.** Only `s += constant` becomes a formula. Sums of i, squares, powers, `|=` and `^=` stay loops (run). One theorem on repeated steps would cover all of them.
3. **Ending is shown, not assumed.** Unused loops go only if FTLC can show that they end. clang-18 removes even an unused collatz loop (run). FTLC's way is the one that is legal for Lean.
4. **Small functions as tables.** A byte classifier becomes a table without branches, where gcc and clang keep branches (run). It fails if each case returns directly, so it depends on inlining (run).
5. **Division by a value fixed in the loop** becomes one division before the loop and a multiplication per round; gcc and clang-18 keep a division in the loop (run). It uses that division by 0 is undefined in C. Lean needs an own case for 0.
6. **Weak:** 1480 lines of rewrite rules by hand without a stated reason why they end; about 15 hand-set limits in the inliner; sharp limits without a message (256 rounds fold, 257 do not: run).
7. **Not usable for Lean:** facts from types on memory, `nsw`, `inbounds`, progress of loops.

## Checked by a run
`runs/run.sh FTLC CHECKED_FTLC` repeats all; output in `runs/output.txt`. It fetches the programs with `../programs.sh`.
R12 tail recursion; R13 dead stores; R14 constant loops, closed forms, unused loops; R15 their values against gcc -O0; R16 equality chains; R17 classifier to table; R18 division tests, byte loads, struct results, calls that never return, searched tables; R19 redundant tests; R20 inlining limit; R21 hoisting, division, aliasing, constant argument, uninitialised read; R22 profile match and mismatch; R23 checked build on eight programs, exit values as with gcc -O0; R24 comparison of two levels, with a planted difference.
The gcc and clang columns count jumps, calls and divisions in the assembly of the installed versions. They are not timings.

## Limits
- Read by outline only: `extend.cpp`, `coroutines.cpp`, parts of `builtins.cpp`, `switch.cpp` and `memory.cpp`. `lower.cpp` (C to IR) was not reviewed.
- "Not found" in the comparison concerns my small inputs, not every form of the same idea.
- No run times were measured. Whether a missing closed form costs anything in our programs is open; out/3 gives the experiment for each proposal.
- Correct on my inputs does not mean correct in general. No wrong code was found.

## Requests about other workers' files
- F5: for functions that return a tuple, see section 5, "Results in registers".
- F3: count with the same code that transforms (section 6), so that estimate and result cannot differ.
- Owner of `Driver/ArtifactCache.lean`: please check whether "a file was missing" is part of the key (section 7). I have not checked it.

## Taken from FTLC
Nothing. No text and no code was copied; the C test inputs are my own.

DONE
