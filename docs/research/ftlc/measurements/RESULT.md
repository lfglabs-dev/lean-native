# F2 out/3: measurement
**Verdict: FTLC compiles about 7 times faster than clang on small C files and about 15 times faster on SQLite, but its code is slower: geomean 1.24 times the time on the 24 ordinary programs, 1.42 times on the 13 native
benchmarks. It is clearly the strongest C for 5 of 37 programs; three of those wins vanish or shrink to a near tie with one small change to clang's input. For our own build, on one core, the FTLC
ideas save at most 8 % (functions spread over 4 cores: at most 20 %) and our function cache saves nothing; storing the runtime bitcode and running two clangs at once saves 3 to 18 %.**
FTLC 2233c557, lean-native cabc1177, clang 23.1.3, gcc 13.3. All numbers are author timings from runs on one shared 16-core machine; "read" marks what I only read. My FTLC build is bit-identical to the published binary.
## (a) Compiler throughput (11 rounds, source to executable, `-march=haswell`, FTLC's cache off; median (min-max) wall seconds, peak MB)
| compiler | 50 files, one core | 50 files, 16 cores | SQLite 3.50.4 (262,899 lines), one core | SQLite, 16 cores |
|---|---|---|---|---|
| FTLC -O2 | 0.850 (0.62-0.91), 29 | 0.116 (0.09-0.21), 55 | 1.54 (1.35-1.63), 180 | 0.41 (0.32-0.56), 320 |
| FTLC -O3 | 0.850 (0.68-0.99), 29 | 0.112 (0.09-0.16), 55 | 1.50 (1.33-1.60), 180 | 0.43 (0.27-0.50), 321 |
| clang -O2 | 6.42 (5.38-6.90), 104 | 0.673 (0.56-0.97), 104 | 20.7 (17.0-22.2), 192 | one thread per file |
| clang -O3 | 6.54 (5.64-7.46), 105 | 0.724 (0.59-0.88), 104 | 22.8 (20.3-23.9), 194 | one thread per file |
| gcc -O2 | 5.52 (4.82-6.35), 93 | 0.504 (0.46-0.58), 93 | 26.1 (22.7-28.1), 366 | one thread per file |
- 50 files = 24 ordinary (first variant) + 26 native-benchmarks (two variants). Per file clang -O3 takes 4.6 to 20 times FTLC's time. FTLC with one thread per file is best for many small files: 0.099 s.
- Confounders: FTLC links its own static libc, the others link glibc dynamically; its `-c` only stores source, so only whole builds compare. Peak MB is per process and has a floor from my Python driver.
## (b) Generated code (12 rounds, core 6, three function orders, up to two C variants, haswell and native; 9126 runs, all results equal to clang -O0)
Each compiler's best variant; "clear" = the medians of the orders do not overlap and differ by more than 3 %. FTLC time / best of clang and gcc:
- **Clear wins (5):** expr_trees 0.38, kmeans 0.69, bit_count 0.69, calculator 0.91, rle 0.97.
- **Clear losses (20):** poly_eval 5.08, chacha20 3.39, bignum_fib 3.37, histogram 2.88, exceptions 2.17, state_monad 2.13, matmul 2.01, crc32c 1.91, records 1.73, life 1.63, walsh_hadamard 1.60, knapsack 1.50,
  order_report 1.33, max_subarray 1.28, lower_bound 1.27, utf8_decode 1.19, compaction 1.19, divisor_sum 1.17, hashmap_churn 1.11, pipeline 1.05.
- **No clear difference (12):** the rest (`raw/best.txt`), and the SQLite workload (medians 665 to 746 ms, single runs 565 to 943). Clang and gcc could not build 8 AVX-512 variants at haswell; FTLC built all.

Why FTLC wins three of them (12 rounds, one function order, `raw/exp.txt`):
| program | FTLC ms | clang ms | clang after the change | change |
|---|---|---|---|---|
| expr_trees (naive) | 15.5 | 34.8 | **11.5**, FTLC 16.1 | same small allocator for both: the win is FTLC's `malloc`, not its code |
| kmeans | 31.2 | 129.6 | **33.9** | `-mllvm -x86-cmov-converter=false`: clang turned a conditional move into an unpredictable branch |
| bit_count | 36.9 | 57.7 | **33.6** | two generator steps written from the old state; FTLC does it itself, probably `ir/simplify.cpp:2547-2560` (read) |

Use the changed C as the baseline for these three. The kmeans flag does nothing for lean-native's own kmeans (436 to 446 ms). lean-native's bit_count takes 30.8 s: about 600 ns per number against 1; not investigated here (out/2 has the loop shape).
## (c) lean-native's own build (`build-exe --backend=hybrid --no-kernel`, one core, 11 rounds, function cache off, median ms)
| program | total (min-max) | start + elaborate | LNIR passes | close cone | LLVM text | stock.o | runtime.bc | lnir.bc + lnir.o | nm x2 | link |
|---|---|---|---|---|---|---|---|---|---|---|
| poly_eval | 699 (587-803) | 206 | 0.5 | 8 | 27 | 75 | 60 | 139 | 40 | 117 |
| kmeans | 938 (763-1086) | 277 | 1.0 | 7 | 20 | 269 | 61 | 117 | 36 | 113 |
| calculator | 1297 (1015-1330) | 335 | 1.3 | 64 | 179 | 200 | 66 | 241 | 35 | 113 |
| json_parse | 1373 (1238-1617) | 407 | 1.4 | 94 | 267 | 116 | 56 | 274 | 36 | 109 |
| JsonTape (922 lines, proofs) | 9613 (7554-10846) | 6745 | 4.8 | 537 | 1239 | 321 | 69 | 633 | 41 | 125 |

| idea | saves, in the order of the table | basis |
|---|---|---|
| skipped passes (`ir/pipeline.cpp:33-145`) | at most 0.1 % everywhere | measured: time of passes that changed nothing, 0.3 to 3 ms |
| reuse of identical functions (`pipeline.cpp:870-902`) | at most 0, 0, 7.6, 8.0, 0.6 % | bound: duplicate share of the LLVM text times (cone + text + lnir) |
| work lists (`pipeline.cpp:23`, `passes.h:220-233`) | at most 4, 2, 14, 20, 14 % | bound: cone and LLVM text spread perfectly over 4 cores; no saving on one core |
| function cache, ours, filled | **nothing**: LLVM text +2, +3, +10, +41, **+693 ms** | measured, same round; JsonTape slower in 11 of 11 rounds, whole build +507 ms (-805 to 2062) |
| *not FTLC:* stored runtime bitcode | 61, 66, 41, 16, 85 ms | measured on the clang calls alone, two cores; positive in 9 to 11 of 11 rounds |
| *not FTLC:* that, and stock.o beside lnir.o | 111, 172, 204, 159, 332 ms (16, 18, 16, 12, 3 %) | same run, positive in 11 of 11 rounds |
- Why our cache cannot save (read): a hit is parsed, checked, **and lowered again** to compare (`ArtifactCache.lean:769-790`). That is what makes it trustworthy. FTLC's `driver/cache.cpp:263` trusts its key.
## Records (effort is my estimate; no C rule is used by any; stock results stay equal because the linked code is the same)
1. **Stored runtime bitcode.** Source: `BuildExe.lean:1095-1100`; a prebuilt `.bc` is already accepted, just not shipped. Trigger: default build. Requirement: same clang, flags, headers and source; key by their hash. Proof: none; assumed: clang, file system. Negative tests: changed flag or source must miss; a damaged file must be rebuilt. Effort 40-80 lines, low risk. Hypothesis: at least 4 % less on poly_eval; refuted by `stages.py`. Compile time: the row above.
2. **Two clangs at once.** Source: `BuildExe.lean:1058-1100`; FTLC's thread pool. Trigger: hybrid build, two cores. Requirement: separate outputs, both exit codes checked before `nm`. Proof: none; assumed as today. Negative tests: a failure of either must fail the build. Effort 30-60 lines, low risk. Hypothesis: with 1, at least 10 % less on the four small programs; refuted by `stages.py` on two cores. More peak memory; not measured.
3. **One checked lowering.** Source: `BuildExe.lean:465,471` lowers and checks what `ArtifactCache.lean:740-760,886` does again. Trigger: always. Requirement: identical module and signatures. Proof: `rfl` if the checked value is passed on.
   Negative test: a changed declaration must not reuse it. Effort 80-150 lines, low risk. Hypothesis: at least 4 % less on calculator, json_parse, JsonTape (bound: 4.9, 6.8, 5.6 %); refuted by the cone stage's time.
4. **Not worth it:** skipping passes; a trusted cache (bound 2 to 20 %, but adds the cache to what must be trusted); merging functions (two of five programs gain, and symbols and receipts change).
## Asked of the owners (I changed nothing)
- F1 (`src/driver`): records 1 to 3; turn the function cache off by default until a hit is cheaper than a miss. Bench owners: the three changed C baselines above.
- **Telemetry:** `build-exe` uploads by default to `telemetry.thomas.md`. My earlier builds (out/1, out/2, preparation of out/3) left it on; whether uploads arrived I do not know. The timed builds had it off (`LEAN_NATIVE_TELEMETRY=off`). Benchmarks and CI should set it.
- **Taken from FTLC**: nothing. Data and scripts: `raw/`, `raw/scripts/`; the time stamps in lean-native are a measuring patch (`patch_ticks.py`), not a proposal.

DONE
