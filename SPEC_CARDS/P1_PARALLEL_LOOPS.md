# P1: a loop on several threads (`build-exe --dataflow-workers=W`)

**Covers:** `LeanNative/Transform/{ParCheck,ParSum,Replace/Kernel,Replace/Lower}.lean`,
`LeanNative/Backend/{ParLower,ParLLVMCheck}.lean`, `LeanNative/Driver/{Par,ParHeads,ParRecognise,ParStack}.lean`,
`LeanNative/Proofs/Par/**`, `LeanNative/Proofs/Replace/**`.

An unchanged Lean sum of squares goes through `build-exe --backend=hybrid --enable-dataflow
--dataflow-workers=W` (W = 2 to 16). Its loop is cut into W chunks. Generated code starts and joins the
threads itself; no C is written. Below `minN` (131,072 for W up to 4, else 1,048,576) the sequential loop
runs. Without the option the output does not change.

`--lto=thin` is accepted with the option, but a build with threads compiles `lnir.o` as machine code, so that its
symbols can be checked, and does no ThinLTO link. A build that falls back to sequential code does.

**Loops.** `f : UInt64 → UInt64` whose body is `n.toNat.fold`, `foldl` over `List.range n.toNat` or
`for i in [0:n.toNat]` with one variable, from 0, that is the result. On every path a turn adds something that does not
depend on the accumulator: `acc + e`, `acc - e`, `if c then acc + e else acc`, also nested. Instead of `+` it may be
`|||`, `^^^` or `max` (as `max`, or as `if` with any of `<`, `≤`, `>`, `≥`), one operation in the whole loop. `min`, `&&&` and
`*` are refused (`join`): 0 is not their unit, and every chunk starts from 0. `e` and `c` are any terms of
`UInt64` operations, comparisons, shifts by literals and `if` over `i`, `n` and literals; functions of the source are
unfolded, up to a fixed depth. Other terms, such as `i <<< n`, stay sequential. `U.split` derives `e` from the turn (`Transform/ParSum`). Names and sizes are not looked at.

**Shape.** `f` becomes `f__seq` (the loop), `f__par_worker` (one chunk) and a parent `f`. Three fixed functions
`f__par_start`, `f__par_spawn`, `f__par_join` are the only users of `pthread_create`, `pthread_join` and `abort`.
A chunk whose start is refused runs on the caller. A failed join calls `abort`.

## Proved (kernel-checked, in `AxiomAudit`)

| Statement | Theorem |
|---|---|
| The recognized source definition evaluates to what the written loop returns | `ThreadRules.markPar_sound` |
| If `U.split o` gives `e`, a turn joins `e` to the accumulator with the selected operation `o` (`+`, `\|\|\|`, `^^^`, `max`), for every index, parameter and accumulator | `ThreadRules.U.split_val` |
| The sequential loop of an accepted reduction returns the meaning of the written-back source | `ThreadRules.markSum_sound` |
| So does the LLVM module that `threadsOk` accepts, under the premises below | `ThreadRules.sum_module_source` |
| The chunk totals, joined onto the start value in the order of the chunks with the loop's operation, give the sequential result, for every W from 1 below 2^64 | `ThreadRules.cuts_ok` |
| For every pattern of refused starts the parent returns that ordered reduction and leaves the heap as it was | `ThreadRules.chunks_ok`, `parallel_ok` |
| What can be observed of a run before the install, from a well-formed heap, also holds after it, for all calling code | `ThreadRules.installPar_observes` |
| In a printed LLVM module that `threadsOk` accepts, a call of `f` returns the value of the loop, for every n and pattern of refused starts, and leaves the caller's memory unchanged | `ThreadRules.LL.threads_ok_checked` |
| The premises of the last theorem can be met, with other orders of execution | `ThreadRules.LL.threads_ok_orc` |

## Refused (tested)

`ParCheckTests`: damaged modules against `parOk` and `threadsOk`. `StockCodegenTests`, `StockCodegenWorkerTests`: programs whose compiler
pass, constant folder or `@[csimp]` changes the code, or whose attributes change what `EmitC` prints for it. `verification/par-threads/`: exported helper names, a wrong
runtime declaration, a worker with a big frame, a module from the cache that differs from fresh assembly. The receipt names the first check that refused, one of
`recognition`, `startup`, `install`, `parOk`, `lowerPar`, `threadsOk`, `link`, `stack`; the program is then built
sequentially. That `installPar`, `parOk`, `threadsOk` or `parLinkOk` is switched off in a copy of the compiler is
noticed by test 8 of `verification/demo_par_sum_squares.py`; for the stack bound and the comparison of cached and
fresh assembly, by `stack.py` and `cache.py` in `verification/par-threads/`.

`verification/par-threads/sums.py` builds sums that are split and others that stay sequential, and compares values and the number of
calls of `pthread_create` below and above the threshold.

Other loops from words to words: `join` if the turn was read and no term was derived from it, else `recognition`.
Such a loop is also refused if its compiled code calls anything but `ThreadRules.quiet`.

## Unchecked

* The reader that turns a source into a `Loop` is not proved. In each build Lean's kernel compares `Loop.source` with the
  source by definitional equality, with a limit on its work of about a second; past it the build is sequential.
  The readers of sums and of byte folds visit at most `ThreadRules.readLimit` nodes of a term. A larger term, also one that is small
  in the source because `let` shares its parts, stays sequential.

* Premises of `threads_ok_checked`: `Runtime` (allocate, set, get, release) and `Threads` (what
  `pthread_create` and `pthread_join` do and what may change in between). That glibc satisfies them is trusted, see
  "Threads started by generated code" in `TRUSTED.md`.
* A further premise, for a fold over a `ByteArray` only (`Given` and `Arr` in `Proofs/Par/LL/Main.lean`): the argument is
  an initialized array object in one live block, aligned to 8, whose element addresses are numbers of 64 bits, with
  `d.size < 2^63` (`Arr.small`). So no index into it is negative when `getelementptr i8` reads it as signed.
  For Lean's arrays this holds because the elements lie in one allocation of the process: `lean_alloc_sarray` checks
  the byte count for overflow and panics, as does an allocation that fails, and x86-64 Linux gives a process at most
  2^56 bytes of addresses. No theorem says so; it rests on the trusted runtime and system. A reduction over the numbers
  below a word reads no array and has no such premise.
* Premises of `installPar_observes` on external functions: `Ordinary`, `ExternDet`, `ExternSerial`, `ExtRenameOn A` with the check `extCallsIn A` (only the functions the module calls).
  No concrete runtime is proved to satisfy them.
* That the compiled program follows the source definition: compared by a second compile, no theorem.
* The link check (`nm`), the stack bound (`objdump`, 1024 bytes) and the equality of cached and fresh assembly:
  checked in every parallel build, no theorem.
* Clang, the linker, the processor, the weak memory model.

## Outside scope

For loops from words to words: start values other than 0 and operations other than `+` (with `-`), `|||`, `^^^` and `max`. Also other loops than those above and the folds of [P2](P2_PARALLEL_FOLDS.md), more than one loop per module,
workers that allocate, count references, or write shared memory, targets other than x86-64 Linux with glibc, any claim of speed for polynomial
terms: clang turned the sums of squares and of cubes that we measured into a formula. It keeps the loop for other terms, such as `x¹⁶`.

**Run:** `python3 verification/demo_par_sum_squares.py --driver .lake/build/bin/lean-native` (eleven tests, needs
user namespaces, `nm`, `objdump`). Input 4,194,304 gives 6,148,905,895,144,194,048 for every W.
