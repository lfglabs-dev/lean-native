# x86-64 lowering: result
One theorem covers every program that `compile` accepts, from `K` to bytes. The CPU model
is not changed. Statement (`X86Lower/Search.lean`; `Before` and `After` are in `Main.lean`):
```lean
theorem compile_correct {k : K} {bytes : List Byte} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) {cfg fp v base ret a m}
    (hs : Before k (features k) xs bytes cfg fp v base ret a m) : Vec.Reaches cfg fp v (After k xs v ret a m) a m
```
- `Before`: a System V call; see "For the loader" and DESIGN.md.
- `After`: RIP is the return address, RSP is 8 higher; RAX or the buffer holds `k.denote xs`; every other byte is as before the call; RBX, RBP,
  R12-R15 and DF kept; bits 128-511 of ZMM0-15 as before or 0. `Reaches` includes termination.
- `compile_total` carries this to the full machine: store buffers, paging, faults, interrupts, for a caller that itself ends well.
  Its hypotheses ask for more than `Before`: this thread runs alone (`Alone`), is ready, and has no signal handlers, alignment checks, or
  unusual segments and protection keys (`Plain`), the footprint is valid, and the run after the return reaches the goal.
- `check_correct` says the same for any bytes and any hint that `check` accepts; search and encoder are not trusted.
## Covered
- `load`, `store`, `set`, `ite`, `for_`, `while_`, all scalar operations, popcount, widths i1 to i64, `Out.word`, `Out.into`.
- Vectors of 128, 256 or 512 bits, one length per program, lanes of 32 or 64 bits; operations as in `Mach`, with mul and shifts by a constant.
- Instances: ten kernels in `Instances.lean`, two in `FastInstances.lean`. `Witness.lean` meets the hypotheses of the call-level
  theorem for three of them, and shows a valid machine and footprint; it has no complete run of the closed machine.
## For the loader: what `Before` needs
- Bytes: one list per kernel in `X86Lower/Instances.lean` (`sumCode` with `sum_code : compile sumK = some sumCode`, and so on). No
  relocations, data, or calls; entry at byte 0. Position independent by the theorem: `base` is any address with `base + length < 2^47`.
- Alignment: none for code, inputs and output buffer. RSP % 8 = 0 at entry (System V gives this).
- Pages: code executable, neither written nor remapped during the call; `compile_total` also needs it not writable (`Footprint.Valid`), so
  map it r-x. `Before` does not ask for read permission on code. Inputs readable, output buffer readable and writable, the 8 bytes at RSP
  readable; all below 2^47, as is the return address. The buffer is apart from inputs, code and the return address. No other thread or
  device changes any of these. No address of the buffer shows a physical byte that another
  address of the buffer, an input, the code or the return address shows (`once`, `Clear`); all other aliases are allowed.
- CPU, on every core (`features k`): none for sum, trial, gcd, scale; SSE2 for filter; SSE2, CMOV for divisor; POPCNT for popcount; SSE2, AVX512F,
  AVX512DQ for compactWide, and AVX512VL too for compact32 and compact64. With `compileFast`: SSE2, AVX512F for sum; SSE2, CMOV, AVX512F, AVX512DQ for
  divisor. The loader picks the version. With AVX512F the OS must have enabled it: OSXSAVE, and SSE, AVX, opmask, ZMM_Hi256, Hi16_ZMM in XCR0.
## Part A: port onto the published heads
The work was built and tested on `mc/arm64-compress` at 1fedb77b (#381) and then moved, with the same diff, onto its later head.
- **Run again on 1fedb77b, passed**: CI targets, 1519 jobs, 283 s; lint, 0 findings; ARM package; x86 package, where the kernel checks that `compile` gives the
  same bytes; `test/Axioms.lean`; audit without cache: `LeanNative` 8123 of 8123 tight, `X86Lower` 466 of 466; `test/run.sh 101 3000`: 11374 cases, 0 failures.
- **Not run again**, only on the old base: tamper tests, hardware test, timings. Code and bytes they use are the same. The next lines are from the old base.
- Published content kept as asked. Outside `lower/` and `DESIGN.md`: the width `W` in 8 `Mach` files, `128` for it in 6 `ArmLower` files, `/port`
  in `.gitignore`. With part C 9 `Mach` and 7 `ArmLower` files differ: `Mach` also gets an indexed offset, vector shift and select, and more
  general shape lemmas; `ArmLower` refuses the new forms. Commit b40f3f08 (`Mach`) needs the next one to build `X86Lower`.
- **Proved** (kernel; `propext`, `Classical.choice`, `Quot.sound` only): the theorems above; `ArmLower` builds with `W`.
- **Run, passed**: CI targets, 541 s, largest process 6.4 GiB; lint; both lower packages; `audit-spec`, 60 s limit. The released turbo-lean (4eeb20d8; CI
  pins eed12784) has no `--tight` flag: I checked the conditions of the CI job on its JSON (tight = total).
- **Finding, not changed**: the published `ArmLower`, which that CI job does not audit, has trivial `shift_goes` and `bin_goes`, vacuous
  `low_bit` and `laneAt_wide`, and a note that `ArmLower.shift` ignores `op`.
- **Run, passed**: `test/run.sh 101 3000`: 7372 cases against `K.denote`, 0 failures, 5 of 5 planted faults reported. ARM tamper test: 11 programs,
  725220 changes, 0 accepted (before the port 9 programs, 427380, 0). x86 tamper test, all 255 other values of each byte: 10 programs, 625005 changes, 0 accepted.
- **Not run**: `leanchecker` on this base, `verification/lean-mlir-bridge`, the ARM native tests (no `qemu-aarch64` here).
## Part B: the emitted instructions on a processor (HARDWARE.md has commands and limits)
- **Proved**: `emit_forms`, `compile_forms`: accepted or compiled bytes are instances of the listed forms, one after the other: 276 with part G,
  275 with part C, 203 in the bundle of part B. `flags_defined`: every CMOVcc and Jcc comes after a CMP, or is JE after TEST, with only MOVs between.
- `test/hardware.sh 1 512` on an AMD EPYC 9575F (Zen 5) in a virtual machine, on the 275 forms: **passed**:
  140800 cases, **0 differences**, no form blocked, all 275 wrong cases reported. Undefined flags are masked only as in the manuals' table and listed for each form.
- The same on lean.ci, AMD Ryzen 9 9950X3D (Zen 5) in a virtual machine, seeds 1 and 2: **passed**, 140800 cases each, 0 differences, 275 of 275
  wrong cases reported. There also `test/run.sh 101 3000`: 11374 cases, 0 failures; tamper test with `bits`: 32712 changes, 0 accepted.
- These runs used the scripts before a repair: they could print `passed` although a wrong case was not reported. The counts above are from
  the printed lines, not from that word.
- **Not run**: any other kind of processor (no Intel), bare metal. A sample is evidence for the model, not a proof about the processor.
## Part C: speed (DESIGN.md, "Faster code")
- **Proved**, same three axioms: the general theorem as above, for the new code of `compile`; `compileFast_correct`, `_total`, `_forms`: the same for
  `compileFast`, which gives loops over 64-bit words AVX-512 vectors of 8 lanes, up to 4 for each variable. Search untrusted, `check` proved.
  The numbers of this part are from before part E.
- Causes found by measurement and disassembly, and what is done: addresses computed apart (now `base + index * 8 + d`), copies and constants
  (`tidy`, `emit`), scalar reductions (`widen`), masks in vector registers (`fuse`). No rule is for one benchmark.
- **The author's own timings, not confirmed by anyone**: medians, EPYC 9575F in a VM, clang 18.1.3 on the LLVM text of the same `K`
  (compile / compileFast / clang -O3 / clang -O3 -march=native); middle of three runs with no other job of mine; absolute times vary by up to 2.3x
  - divisor_sum(360): 62 / 66 / 60 / 61 ns; (1000003): 1991 / 296 / 1558 / 248 ns; (1000000000039): 2060 / 217 / 1506 / 140 us
  - sum_u64, 64 B: 5.4 / 6.3 / 3.2 / 5.3 ns; 512 B: 21.5 / 16.3 / 8.8 / 3.7 ns; 32 KiB: 1250 / 96 / 474 / 77 ns; 512 KiB: 19.3 / 2.26 / 7.7 / 2.16 us
- **Slower**: `compileFast` against `compile` for few rounds (360; 64 B). `divisor_sum` stays behind clang: `compile` 1.3 to 1.4x
  clang -O3 (12 multiplications to 11, more moves), `compileFast` 1.2 to 1.6x -march=native (12 to 9, 2 copies to 4); 512 B sum 4.4x (scalar rest).
- **Run, passed** on this code: x86 package 1234 jobs (slowest module 92 s); ARM package 139 jobs, its instance
  bytes unchanged; audit: `Mach` 180 of 180 tight, 0 vacuous, 0 trivial in it and in `X86Lower`; `ArmLower` only the four findings of part A.
- `test/run.sh 101 3000` on this code: **passed**: 11374 cases against `K.denote`, 0 failures, 5 of 5 planted faults reported; of 3000 random
  programs `compile` refused 1186, of 3000 random loops for `widen` 1771 did not fit in the registers and 1172 ran with vectors.
- Tamper test on this code, for each byte only the 8 changes of one bit, both `compileFast` programs included: **passed**:
  12 programs, 32712 changes, 0 accepted.
- **Not run** on this code: the tamper test with all 255 values, the ARM tamper test (same bytes), and what part A lists.
## Part E: the rest of the speed (DESIGN.md, "Faster code")
- **Proved**, same three axioms: the rounds that a widened loop leaves over are one vector step and the last round as written; loops of at most 16 rounds
  run as written (one number for all loops, measured); loops that store a word in each round get vectors (`widenStore_denote`, `widenStore_inBounds`,
  under `k.inBounds xs`). `compile_correct` and `compileFast_correct`, `_total`, `_forms` keep their statements; the bytes of `compile` are the same.
- **The author's own timings, not confirmed by anyone**: median of three runs on the idle machine (EPYC 9575F in a VM, clang 18.1.3 on the LLVM text of
  the same `K`; compile / compileFast / clang -O3 / clang -O3 -march=native); medians of the three runs differ by up to 2.2x
  - divisor_sum(360): 63 / 64 / 61 / 62 ns; (1000003): 1816 / 279 / 1376 / 237 ns; (1000000000039): 1870 / 220 / 1382 / 140 us
  - sum_u64, 64 B: 5.4 / 5.8 / 3.5 / 5.4 ns; 128 B: 8.3 / 8.5 / 4.3 / 8.5; 256 B: 12.5 / 9.1 / 5.9 / 3.5; 512 B: 21.8 / 9.7 / 9.1 / 3.8;
    4 KiB: 165 / 18.1 / 50 / 11.4; 32 KiB: 1244 / 86 / 458 / 77 ns; 512 KiB: 19.6 / 2.18 / 7.56 / 2.10 us
  - map_u64 (`3 * x + y` into a buffer, a loop with a store), 64 B: 10.8 / 10.5 / 6.3 / 7.8 ns; 512 B: 58.7 / 32.8 / 19.0 / 9.0; 32 KiB: 3555 / 1794 / 1063 / 578 ns
- 512 B sum: 16.3 ns before, now 9.7, that is 2.6x behind -march=native (was 4.4x). **Still slower**: up to 16 rounds `compileFast` costs up to 0.7 ns more (sum, map) than
  `compile`, the entry test; `divisor_sum` stays 1.2 to 1.6x behind -march=native and `map_u64` 2.7 to 4x from 512 B on, mostly since the buffer is cleared word by word.
- **Run, passed**: `leanchecker` on the four modules that changed last; audit: `X86Lower` 545 of 545 tight, `Mach` 180 of 180, 0 vacuous, 0 trivial.
- `test/run.sh 101 3000`: **passed**: 19933 cases against `K.denote`, 0 failures, 5 of 5 planted faults reported. Of 3000 random loops with sums 1674 ran
  with vectors, of 3000 that store 2260; 1280 and 638 did not fit in the registers. (One lemma was restated during the run; no definition changed.)
- Tamper test, the 8 changes of one bit in each byte: 13 programs, 0 accepted, 43128 changes. The twelve named programs ran before the
  commit for stores and the new one after it; `check` and the bytes of the twelve did not change between.
## Part F: a buffer that the program fills is not cleared (`Mach.fills`, DESIGN.md, "Faster code")
- **Proved**, same three axioms: `fills_sound` (`LeanNative/Roadmap/Loop/Mach/FullProof.lean`, for ARM too): if `fills k` and `k.inBounds xs`, the result does not depend
  on what the buffer holds at the start. `compile` and `compileFast` then leave the clearing out. `compile_correct`, `compileFast_correct`, `_total` and `_forms`
  keep their statements, with `k.denote xs`; `compile_correct'` says it for a caller that chooses to clear or not.
- `fills` holds for `scaleK` (71 bytes, before 148) and `mapK` (`compile` 59, before 148; `compileFast` 488). It is false for the other instances: they have no buffer or do not
  write all of it for sure (a filter); their bytes are the same. A program that `fills` does not understand is cleared as before.
- **The author's own timings, not confirmed by anyone**: `test/time.sh`, Ryzen 9 9950X in a VM, idle, clang 18.1.3; medians of one run, the middle of three at 32 KiB; other
  runs differ by up to 1.3x there. `map_u64`, cleared first / not cleared: `compileFast` 512 B 23.4 / 9.2, 4 KiB 152 / 21.0, 32 KiB 1229 / 276 ns;
  `compile` 49.8 / 30.6, 358 / 188, 2947 / 1598 ns. clang -O3 -march=native beside the second: 10.2, 40.2, 391 ns. At 64 B no gain for `compileFast` (6.4 / 6.5).
- **Run, passed**: `test/run.sh 101 1000`: 9049 cases, 0 failures, 6 of 6 planted faults reported; the buffer holds 0xcc before each call; of 1000 random loops that store 574
  ran without clearing, 195 with it, 231 did not fit in the registers. Tamper test, one bit in each byte: 13 programs, 41800 changes, 0 accepted.
- **Not run** on this code: the tamper test with all 255 values, `test/hardware.sh` (no new form: `compile_forms`).
## Part G: count the kept lanes, and compare straight into the mask
- **Proved**, same three axioms: `Rhs.count` (VPTESTMQ, KMOVW, POPCNT), and what `fuse` makes of a comparison and the first use of its mask: `compressOp` (VPCMP
  into K1, VPCOMPRESS) and `countOp` (VPCMP into K1, KMOVW, POPCNT). `compile_correct` and `compileFast_correct`, `_total` and `_forms` keep their statements.
  KMOVW is the one new form. ARM64 refuses the three.
- **Run, passed**, on a Ryzen 9 9950X in a VM: `test/hardware.sh 1 512` on the 276 forms, 141312 cases, 0 differences, 276 of 276 wrong cases reported;
  `test/run.sh`: 3112 cases, 0 failures, 6 of 6 planted faults reported.
## Part H: one comparison for a compression and its count, minimum and maximum
- **Proved**, same three axioms (`compile_correct` and `compileFast_correct`, `_total` and `_forms` keep their statements): `near` moves a count next to the compression by
  the same comparison, over the store between them, and `emit` makes the comparison once (`both`). `if x < y then y else x` and `if x < y then x else y` on unsigned
  lanes are VPMAXU and VPMINU. No new form. Of the files bound to the hardware log only `Emit.lean` changes, so it needs a new run.
- **Run, passed**, on an AMD EPYC (signature 0xb00f21) in a VM: `test/run.sh 1 300`: 3112 cases, 0 failures, 6 of 6 planted faults reported.
## Missing
- No spills: more than 12 live words or 15 live vectors gives `none`, as can an unlucky colouring. `inBounds` stays a hypothesis; no check of it is compiled.
- `none` for `alloc`, `Out.buf`, words above 64 bits, more than 6 argument registers, vector min and max, vector shifts by
  a variable, other shuffles, mixed vector lengths. Vectors always need AVX-512: there is no SSE or AVX2 version.
- Vectors for loops: only innermost ones with step 1 over 64-bit words; one store in each round, at `x << 3` and last, or sums, not both; none over 32-bit words,
  none with a condition around the store (`scale_u32`, `filter_u64` stay scalar). `Mach` has no masked load or store. No object file here. Dead vector
  statements still ask for AVX512F.
## Commands
    cd verification/machine-code/x86-64; ./fetch.sh; cd lower
    lake build; lake env lean test/Axioms.lean; lake env lean -j 8 --run test/Tamper.lean    # or with `bits` at the end
    test/hardware.sh 1 512                          # part B, 16 min, one thread
    test/run.sh 101 3000; test/time.sh              # need clang, the first also AVX-512
