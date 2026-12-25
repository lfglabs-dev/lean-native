# x86-64 lowering: result
One theorem covers every program that `compile` accepts, from `K` to bytes. Branch `mc/x86-lowering-speed`; the CPU model
is not changed. Statement (`X86Lower/Search.lean`; `Before` and `After` are in `Main.lean`):
```lean
theorem compile_correct {k : K} {bytes : List Byte} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) {cfg fp v base ret a m}
    (hs : Before k (features k) xs bytes cfg fp v base ret a m) : Vec.Reaches cfg fp v (After k xs v ret a m) a m
```
- `Before`: a System V call; see "For the loader" and DESIGN.md.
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
## For the loader: what `Before` needs
- Bytes: one list per kernel in `X86Lower/Instances.lean` (`sumCode` with `sum_code : compile sumK = some sumCode`, and so on). No
  relocations, data, or calls; entry at byte 0. Position independent by the theorem: `base` is any address with `base + length < 2^47`.
- Alignment: none for code, inputs and output buffer. RSP % 8 = 0 at entry (System V gives this).
- Pages: code executable, neither written nor remapped during the call; `compile_total` also needs it not writable (`Footprint.Valid`), so
  map it r-x. `Before` does not ask for read permission on code. Inputs readable, output buffer readable and writable, the 8 bytes at RSP
  readable; all below 2^47, as is the return address. The buffer is apart from inputs, code and the return address. No other thread or
  device changes any of these. No physical byte is mapped at two addresses (`apart`), so the code file must not be mapped a second time.
- CPU, on every core (`features k`): none for sum, trial, gcd; SSE2 for scale, filter; SSE2, CMOV for divisor; POPCNT for popcount; SSE2,
  AVX512F, AVX512DQ for compactWide, and AVX512VL too for compact32 and compact64. In general SSE2 if RBX, RBP or R12-R15 are used, CMOV for
  `sel`. With AVX512F the OS must have enabled it: OSXSAVE, and SSE, AVX, opmask, ZMM_Hi256, Hi16_ZMM in XCR0.
## Part A: port onto the published heads
Base `port-base` = `mc/arm64-compress` eb816660 with `mc/x86-avx512` db3cc609 merged. Of the merge only generated observatory and site
files conflicted; those of `mc/arm64-compress` are kept and not regenerated. 12 commits on top, then this file.
- Published content kept: no `.clmul`, no `.prefetch`, `val0`, no `Keep.refl`, `keptLanes`. Outside `lower/` and `DESIGN.md`: the width `W`
  in 8 `Mach` files, `128` for it in 6 `ArmLower` files, `/port` in `.gitignore`. Commit 8c2168b6 (`Mach`) needs the next one to build `X86Lower`.
- **Proved** (kernel; `propext`, `Classical.choice`, `Quot.sound` only): the theorems above on the new base; `ArmLower` builds with `W`.
- **Run, passed**: main build, the CI targets, 1519 jobs, 541 s, largest process 6.4 GiB; `lean-native lint`, 0 findings; x86 package 1214 jobs
  (slowest module `Instances`, 67 s), ARM package 139 jobs.
- **Run, passed**: `audit-spec` with 60 s: all of `LeanNative` 8115 of 8115 tight, 0 vacuous, 0 trivial; `X86Lower` 241 of 241. The released
  turbo-lean (4eeb20d8; CI pins eed12784) has no `--tight` flag: I checked the conditions of the CI job on its JSON (tight = total).
  A control file with a trivial and a vacuous theorem is rejected.
- **Finding, not changed**: the published `ArmLower`, which that CI job does not audit, has trivial `shift_goes` and `bin_goes`, vacuous
  `low_bit` and `laneAt_wide`, and a note that `ArmLower.shift` ignores `op`.
- **Run, passed**: `test/run.sh 101 3000`: 7372 cases against `K.denote`, 0 failures, 5 of 5 planted faults reported. 1244 of the 3000
  random programs are refused by `compile`.
- **Run, passed**: ARM tamper test on this base: 11 programs, 725220 changes, 0 accepted (before the port 9 programs, 427380, 0).
- **Incomplete**: x86 tamper test on this base: still running, 2 of 10 programs finished, 36210 changes, 0 accepted. Before the port
  all 10: 625005 changes, 0 accepted.
- **Not run**: `leanchecker` on this base, `verification/lean-mlir-bridge`, the ARM native tests (no `qemu-aarch64` here).
## Part B: the emitted instructions on a processor (HARDWARE.md has commands and limits)
- **Proved**: `emit_forms`, `compile_forms`: accepted or compiled bytes are instances of the 203 listed forms, one after the other.
  `flags_defined`: every CMOVcc and Jcc comes after a CMP, or is JE after TEST, with only MOVs between. Same three axioms only;
  audit of `X86Lower` with these modules 326 of 326 tight, 0 vacuous, 0 trivial; the list and the test use the same `Form.insn`.
- **Run, passed**: `test/hardware.sh 1 512` on an AMD EPYC 9575F (Zen 5) in a virtual machine: 203 forms, 103936 cases, **0 differences**,
  no form blocked. All 203 wrong cases reported. Undefined flags are masked only as in the manuals' table and listed for each form.
- **Not run**: any other processor (no Intel), bare metal, lean.ci. A sample is evidence for the model, not a proof about the processor.
## Missing
- No spills: more than 12 live words or 15 live vectors gives `none`, as can an unlucky colouring. In a sample
  of 500 random programs, 169 of 192 refusals had too many live words, 23 an unlucky colouring.
- `inBounds` stays a hypothesis. No bounds check and no `while_` fuel is compiled.
- `none` for `alloc`, `Out.buf`, words above 64 bits, more than 6 argument registers, vector mul, shift, min and max, other
  shuffles, mixed vector lengths. Vectors always need AVX-512: there is no SSE or AVX2 version.
- The code is not tuned: redundant copies, constants loaded again. Dead vector statements still ask for AVX512F. No object file here.
- Not regenerated, as asked: observatory, site files, the continuity pin.
## Commands
    git fetch <path>/x86-lowering.bundle mc/x86-lowering-speed:mc/x86-lowering-speed    # in a clone that has eb816660 and db3cc609
    git checkout mc/x86-lowering-speed; cd verification/machine-code/x86-64; ./fetch.sh; cd lower
    lake build; lake env lean test/Axioms.lean      # all theorems
    lake env lean -j 8 --run test/Tamper.lean
    test/hardware.sh 1 512                          # part B, 13 min, one thread
    test/run.sh 101 3000; test/time.sh              # need clang, the first also AVX-512
