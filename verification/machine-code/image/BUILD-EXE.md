# What is missing until `build-exe` can choose this path by itself

What exists. On `origin/exp/int-16` (`BuildExe.lean`, `RuleEngine`, `Algorithm.lean`, `BorrowedView.lean`, `LoopABI.lean`) the driver
recognises `Nat.fold` shapes, gets a theorem `f = K.denote k`, and puts a wrapper in place of `f`: it tests a guard, reads
pointer and size from the Lean object, calls the kernel, and calls the user's own code if the guard fails. The kernel is
LLVM text, `lower k`. Here exist `compile k` (ARM64), the object writer, the checker, and `call_correct`, which joins them.

1. **Take bytes instead of LLVM text.** For a kernel on this path the module holds only a declaration of its symbol and the
   wrapper. The driver runs `compile k`; on `none` it keeps LLVM. Then: `object`, link, `check` on the final file with
   `lnir.o` as the caller and the wrappers as the functions that may call, and stop the build if it refuses. `compile` and `check` can run compiled: the kernel need not
   evaluate them if the compiled Lean code is trusted, as it is for `lower`. Otherwise the build writes `compile k = some ..`
   and proves it by `decide +kernel`, as `Instances.lean` does.
2. **Build options.** `--lto=thin` must be off for the wrapper: `check` reads its object, and bitcode is no object (a hybrid build from source takes `thin`
   by default where the bundled toolchain can, so such a build passes `--lto=off`). The program
   must not be stripped before the check (afterwards the bytes may be compared again without symbols, not yet written).
   The linker needs `-z separate-loadable-segments`, so that no other segment maps the kernel's page of the file.
   `--emit-relocs` and `-fno-plt` on x86-64 are refused. The kernel symbol needs a fresh name (`unusedSym` exists).
3. **Wrapper and calling convention.** `Before` speaks about x0 to x7 at the first instruction; `BorrowedView.guard_sound`
   speaks about the arguments of an LLVM call. Between them stands clang, for the wrapper only. It is trusted, or the wrapper
   becomes machine code too: load the size, compare, `b.hi` to the old code, add 24 to the pointer, `b` to the kernel. This is a
   small fixed program and the better goal, because then no LLVM output lies between a checked guard and the kernel.
   `Out.into` also needs a buffer from the runtime, apart from the inputs: `Before.args` and `Before.buffer` ask for it.
   AArch64 and x86-64 differ in the sum: byte size against number of words. One convention should be fixed.
4. **CPU features.** On `mc/arm64-lowering` the bytes use base Armv8-A with Advanced SIMD. The runtime
   and clang's output for `aarch64-linux-gnu` need it already, so no new check; a system without `HWCAP_ASIMD` is not supported. Bytes with SVE `COMPACT` (`mc/arm64-compress`), AVX2, AVX-512 or SSE4.2 `crc32` need one.
   - *Which features*: a function `needs : bytes → list of features`, computed from the decoded instructions, with a theorem
     that it covers every instruction (`emit_forms` on `mc/arm64-hw` already bounds the list of instructions).
   - *Where*: in the wrapper, as a part of the guard: `getauxval(AT_HWCAP)` with `HWCAP_SVE`; `cpuid` with `xgetbv` on x86-64. The answer is stored
     once at the start. Not by IFUNC: the checker refuses it, since the call would no longer be direct. `targetHas` in the
     driver asks clang about `-march`, at build time; this is right only for the machine that builds.
   - *Trusted*: that the kernel of the OS reports the features correctly and does not move the thread to a core without them.
5. **Who proves `inBounds` at run time.** Nobody evaluates it at run time, it would run the program twice. The guard does it:
   each recognition rule proves, once, "guard true → `k.inBounds xs = true`" for all inputs, as `chacha_correct`
   and the `rule` argument of `guard_sound` do. The guard is a comparison of sizes and scalars. Needed here:
   - such a proof for each kernel to be used. For the sum and the u32 compaction of `Programs.lean` none is written here:
     `sum_correct` and `compact32_correct` take `inBounds` as a hypothesis;
   - a rule without such a proof must not use this path. The driver should demand the theorem as a field of the plan,
     so that it cannot be left out;
   - the arguments must keep their bytes during the call: true for borrowed objects, unless another thread writes to them.
6. **Receipt.** Record for each kernel: name, SHA-256 of the bytes, address, call addresses, the text of the checker's answer and the
   SHA-256 of the final file. `verification/continuity/report.py` pins the driver's files, so the pin moves with this change.
7. **Before default use.** The hardware test must agree for every form in the kernel (`mc/arm64-hw`), and the tamper test must
   run in CI with the linker that ships with Lean. Benchmarks: a kernel that is slower than LLVM's code should not be chosen.
   Speed of these bytes has not been measured.

Not planned here: Mach-O and PE files, shared libraries (the checker accepts a DYN file, but a hidden kernel can only be
called inside it), profilers and debuggers (kernels have no unwind table), `-z force-bti` (kernels have no BTI note; direct calls
do not need `bti c`, but the linker drops the mark for the whole program).

Order: 1 and 2 for the ARM64 sum behind an option; 5 as a field of the plan; 3 as machine code; 4 for SVE; then 6 and 7.
