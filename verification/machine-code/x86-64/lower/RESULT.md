# x86-64 lowering: result

One theorem covers every program that `compile` accepts, from `K` to bytes. Steps 1 to 5 are done, on branch
`mc/x86-lowering`. The CPU model is not changed. Statement (`X86Lower/Search.lean`; `Before` and `After` are in `Main.lean`):

```lean
theorem compile_correct {k : K} {bytes : List Byte} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) {cfg fp v base ret a m}
    (hs : Before k (features k) xs bytes cfg fp v base ret a m) : Vec.Reaches cfg fp v (After k xs v ret a m) a m
```

- `Before`: bytes mapped executable; System V arguments with open upper bits; inputs readable; output buffer writable, apart
  from inputs, code and return address; RSP % 8 = 0; no byte has two addresses; the CPU has `features k`. DESIGN.md has the full list.
- `After`: RIP is the return address, RSP is 8 higher; RAX or the buffer holds `k.denote xs`; no other byte changed; RBX, RBP,
  R12-R15 and DF kept; bits 128-511 of ZMM0-15 as before or 0. `Reaches` includes termination.
- `compile_total` carries this to the full machine: store buffers, paging, faults, interrupts, for a caller that itself ends well.
- `check_correct` says the same for any bytes and any hint that `check` accepts; search and encoder are not trusted. `check`
  compares with the model's encoder; the model's proved round trip turns that into a statement about its decoder.

## Covered
- `load`, `store`, `set`, `ite`, `for_`, `while_`, all scalar operations, popcount, widths i1 to i64, `Out.word`, `Out.into`.
- Vectors of 128, 256 or 512 bits, one length per program, lanes of 32 or 64 bits; operations as in `Mach`. `compress` is VPCOMPRESS.
- Instances, each one application of the theorem: u64 sum, trial division, divisor sum, gcd, u32 scaling, u64 filter, popcount,
  compaction of 4 x u32, 2 x u64 and 16 x u32. `Witness.lean` meets all hypotheses for sum, scaling and the 16-lane compaction.
- CPU features: none for sum, trial and gcd; SSE2 if RBX, RBP or R12-R15 are used; CMOV for `sel`; POPCNT for `popcount`; AVX512F
  and DQ for vectors, and VL below 512 bits. A program whose vector statements are all dead still asks for AVX512F.

## Changes outside x86
- `Mach`: the width of a vector register is a parameter (8 files); 6 ARM files follow. Fixed registers, two operands and flags needed no change.
- From the merge of `mc/x86-feasibility`: `Loop/Lang.lean` (25 lines) and `Loop/VecProof.lean` (5 lines), stricter static checks.

## Missing
- No spills: more than 12 live words or 15 live vectors gives `none`, as can an unlucky colouring. 1244 of 3000 random programs are
  refused; in a sample of 500, 169 of 192 refusals had too many live words, 23 an unlucky colouring. ARM64 refuses about 10%.
- `inBounds` stays a hypothesis. No bounds check and no `while_` fuel is compiled.
- `none` for `alloc`, `Out.buf`, words above 64 bits, more than 6 argument registers, `clmul`, vector mul, shift, min and max, other
  shuffles, mixed vector lengths. Vectors always need AVX-512: there is no SSE or AVX2 version.
- The code is not tuned: redundant copies, constants loaded again, masks expanded into a register and tested again.
- Not regenerated: observatory snapshot, site files, `TREE` in `verification/continuity/report.py`. `verification/lean-mlir-bridge` not checked.

## Numbers (EPYC 9575F, 16 threads, Lean 4.37.1)
- Clean build of the 18 x86 and 9 `Mach` modules, the rest built: 78 s, largest process 2.6 GiB. Slowest module `Instances`: 45 s.
  `leanchecker` accepts all 27 modules (slowest 56 s, 2.0 GiB). The ARM64 proofs build with the changed `Mach`.
- Axioms (`test/Axioms.lean`): `propext`, `Classical.choice`, `Quot.sound`. Lines: 3899 in `X86Lower`, 3356 in `Mach`, about 520 in `test`.
- Code bytes: sum 56, trial 86, divisor 464, gcd 48, scale 199, filter 243, popcount 61, compactions 427, 414 and 453 (16 lanes).
- Native runs against `K.denote`: `test/run.sh 101 3000`, 7372 cases, 0 failures: sizes 0, 1, 15, 16, 17, 1003 and random programs.
  The harness also checks kept registers, RSP, DF, upper vector halves, inputs and guard bytes, and reports all 5 planted faults.
- Changed bytes: all 255 other values in every byte of the 10 instances, 625005 changes, 0 accepted. `changed_refused` proves it for
  every program: with the same hint, `check` refuses every byte list other than the accepted one.
- `divisor_sum`, author's timing, clang 18.1.3 on the LLVM text of the same program, medians of 21 rounds, two series, in ms:
  n = 1000000000039: `compile` 1.68 and 1.90, clang -O3 1.09 and 1.26, clang -O3 -march=native 0.136 and 0.141;
  n = 97772875200000: 0.62 and 0.94, 0.44 and 0.64, 0.058 and 0.062. So 1.4 to 1.6 times the time of clang -O3, and 10 to 16
  times that of clang with AVX-512 vectorisation.

## Commands
    git fetch <path>/x86-lowering.bundle mc/x86-lowering:mc/x86-lowering     # in a clone of lean-native that has c40b6767
    git checkout mc/x86-lowering; cd verification/machine-code/x86-64; ./fetch.sh; cd lower
    lake build; lake env lean test/Axioms.lean      # all theorems
    lake env lean -j 8 --run test/Tamper.lean       # 25 minutes with 16 threads
    test/run.sh 101 3000; test/time.sh              # need clang, the first also AVX-512
