# One image for both kinds of CPU: guard, choice, kernels (x86-64)

Package `entry`: `../installed` and `../../image` (both unchanged) joined with a stub that the machine runs before the kernel.
An image is: the comparisons of the guard, a test of the feature word, the code of a version with AVX-512, the code of a version
without it, and a refusal. Status in RDX: 1 is run, 0 is not run, and then nothing was written and RAX is 0.

## Theorems
- `call_correct` (`Entry/Call.lean`): from a branch that `Image.check` reports in the linked file, through the loader's memory (`Image.Loaded`,
  `Agree`), every run gets to the return with `Done`: the status, `p.base.denote xs` in RAX or in the buffer, all other memory and the registers
  of the caller kept. **No `inBounds` hypothesis**: a `Rule` carries the proof that its guard is enough, and the code checks the guard.
- `call_total`: the same for whole machines (store buffers, page faults, interrupts), with the hypotheses of `compile_total`.
- `multiplesOf3_correct` (`Entry/User.lean`): for `xs.filter (fun x => x % 3 == 0)` on `Array UInt32`, from the bytes of the file to the elements
  and the size of exactly this array. No kernel and no `K.denote` is left in it. The entry reads and writes the slots of the array objects itself: the
  theorem says that slot `i` holds `2 * xs[i] + 1` at the call (`ArrayCall`), and `2 * ys[i] + 1` afterwards in the result `ys` (`ArrayAt`).
  It runs for fewer than 2^59 elements, if SSE2 and CMOV are in the word.
- `filterRule`: `x % 3 == 0` one word at a time and sixteen at a time (`compress`), both proved equal to the filter. `sumRule`: `sumK` and its
  `vectors` version, no guard needed; this one stops at `K.denote`, there is no user function for it.
- `check_unique`: for a plan and its hints the checker accepts one string of bytes only.
- `entry_forms`: every instruction of an accepted entry is of a form in `lower/HARDWARE.md`; the stub needs no new form.

## CPU features
The entry reads a **word that the program makes once, before the first call of the entry**; it does not run CPUID.
- `FeatureWordTrue` is the only hypothesis about features and the operating system: a set bit is true on every core, and the bit of
  AVX-512F also says that OSXSAVE is set and XCR0 has SSE, AVX, opmask, ZMM_Hi256 and Hi16_ZMM.
- `feature_word_true` (`Entry/Feature.lean`) proves it for a word made by the rule `wordOf` from CPUID leaves 1 and 7 and from XCR0, on
  every valid machine of the CPU model (reported features work; all cores report the same). `test/feature.h` is this rule in C, for the tests.
- `cpuWord_true` (`Entry/CpuWordProof.lean`): the bytes that `build-exe` uses (`Entry/CpuWord.lean`) return a word that is true, on every valid
  machine, and keep memory and the caller's registers. That they leave out no feature is tested (`word.py`), not proved.
- Why a word: no new instruction form, RBX is not touched by a CPUID, and the cost. **Author's timing**, Ryzen 9 9950X in a KVM
  guest, `test/time.sh`, medians: CPUID 641 ns (it leaves the guest), the word 1744 ns; the filter in its first form, on 4-byte words, with the word at hand 5.9, 11.3, 309 ns for
  0, 16, 1003 elements, and 1727, 1828, 1933 ns if the word is made for each call. On bare metal CPUID is cheaper; not measured.

## Assumed
Those of `installed/RESULT.md` about the loader and the page table; `FeatureWordTrue`; and `Ready`: the arguments in the System V registers,
the buffer writable and apart from the inputs, but only if the entry runs. The CPU model is trusted.
`Entry/Witness.lean` meets the hypotheses for a linked program of 1296 bytes: #[1, 3, 5, 6, 9] gives 3, 6, 9 on a machine with AVX-512
and on one without it, and a size of 2^62 bytes with null pointers is refused. There is no witness for `call_total`.

## Tests (AMD Ryzen 9 9950X, AVX-512; no other processor)
| | |
|---|---|
| `test/Axioms.lean`, 19 theorems | propext, Classical.choice, Quot.sound |
| `leanchecker`, all modules | exit 0; at most 35 s and 5.2 GiB for a module |
| `audit-spec` of turbo-lean eed12784, conditions of CI | 155 specs, 155 tight, 0 vacuous, 0 trivial; this version has no flag `--tight` |
| `test/run.sh`: entries against plain Lean `Array.filter` and `K.denote`, sizes 0, 1, 15, 16, 17, 1003, 1000003, random; 450 random guards | 2172 cases, 940 run, 1232 not run, 0 failures; 4 of 4 planted faults reported |
| both versions, by the feature word; the harness sees by ZMM16-31 which one ran | 243 runs with AVX-512, the right version in each case where it can be seen |
| the same, linked with libc, PIE and not, against a plain C loop | 624 cases each, 0 failures |
| `test/Receipt.lean`: SHA-256 of the code, equal to `sha256sum`; each byte of the entry changed in the linked file, one bit | 822 changes for each program, 0 accepted |
| `test/Tamper.lean`: each byte of both entries with all 255 other values | 693 + 822 bytes, 386325 changes, 0 accepted; 69 min on 8 threads. Now a program (`lake build tamper`), 80 s for a plan, with plans of every kind |

The row `audit-spec` is from before the filter entry was changed to use 8-byte slots; all others are from the code as it is here.
A fast version is judged by its own text: `fills` can be false for a program that `vectors` has already changed, and then its buffer is still cleared.
A CPU without AVX-512 was not at hand: that version ran on this machine, chosen by the word.

## In a program of `build-exe`
`lake build` here also makes the program `x86-entry`; then `lean-native build-exe --backend=hybrid` of this repository puts an entry into a program for each
function on an `Array` of UInt8, UInt16 or UInt32 that is a chain of filters and maps of the whole array, or a `foldl`, `for` or `sum` after it that adds words that do
not depend on the sum, or joins them with one of xor, and, or, min, max, or the number of elements that filters leave (`size`, `countP`); the result has at least as
many bits as the elements. There is no list of functions: `Entry/Term.lean` has a language of tests and words with a
denotation, `Entry/Gate.lean` reads the definition of `f`, and the kernel accepts one of these theorems for each function of each program:

| the function | the theorem | from the bytes of the linked file | the loops |
|---|---|---|---|
| UInt32 to UInt32 | `f = emit c g`: keep by `c`, then `g` | `emit_correct` (`EmitUser.lean`) | `Emit.lean`, `EmitProof.lean` |
| other words, also of several types | `∀ xs, Sends xs (f xs) c g`: the same as numbers (`Wide.lean`) | `sends_correct` (`Narrow.lean`) | the same |
| to a word | `f = total g i`: `i` plus all `g` (`Total.lean`) | `fold_correct` (`FoldUser.lean`) | `Reduce.lean`, `Late.lean` |
| to a word | `f = joined op g i`: `i` and all `g`, joined by `op` (`Join.lean`) | `join_correct` (`JoinUser.lean`) | `Reduce.lean`, `Late.lean` |

A slot of the array holds `2 x + 1`. Where the operation and the body allow it, the vector loop of a fold works on the slots as they lie and shifts once, behind the loop (`Late.lean`).
A sum of 64 bits does not: the shift would lose its highest bit.

The build stops if `check` refuses the linked file. Any other function keeps its ordinary code, with the reason in the receipt. So does a loop that LLVM's code may finish without a look at the elements:
one that compares its variable with a constant (`if s < 9 && p x then 9 else s`), one whose body is the same for all elements, and a filter that keeps nothing.
A function that reaches a limit of the search is refused alone. Without vectors for a term there is no entry.
When the entry is not better, the ordinary code runs: for few elements (below 4 for a result array, `short` in `ArrayWrapper.lean`; `least` in `Entry/Name.lean` for a word),
and without AVX-512 if the filter or the body is one that LLVM does as well.
The wrappers are LNIR0 declarations of the root package: `arrayWrapper_ok` and `wordWrapper_ok` say that they return `f xs`, if the calls they make do what `Contracts` says.
`wordWrapper` gives an array that it owns alone back with Lean's `lean_free_object`, which does not walk the slots as a release does; that these slots hold no objects is part of its contract.
Not proved: `Contracts` for the runtime and for the machine code in the program, that the program makes the feature word once and hands it on, that the CPUID code
(`Entry/CpuWord.lean`) leaves out no feature, and that Lean's compiler follows the definition. UInt64 elements are objects on the heap and are refused.
Tests in `test/buildexe`, with NATIVE = `lean-native` and HELPER = `x86-entry`: `cases.py`, `gate.py`, `refuse.sh`, `word.py`, `tamper.py`, `behaviour.py`, `time.py`,
`programs.py` (random programs against stock; `--maps`, `--folds`, `--mixed`), `kinds.py` (timings: `filters`, `maps`, `folds`, `joins`, `bytes`, `mixed`), `expert.py` (against the expert C of native-benchmarks); planted wrong plans are
in `test/Wrong.lean`; `yardstick.py` (LLVM, hybrid, C on Lean's slots, expert C); `loops.c` (a kernel and that C on the same buffers),
`release.c` (what Lean's runtime takes to release and to make an array). `own.sh`: arrays that the wrapper frees.
`x86-entry offer` ends after 60 seconds (`X86_ENTRY_SECONDS`) with exit code 3, and `build-exe` then keeps LLVM's code for the whole program: the kernel cannot be interrupted.
The relations of the gate (`Is`, `Joins`, ...) are `@[reducible] def` and not `abbrev`: the kernel unfolds an `abbrev` before it compares the arguments, and then counted up to
the constant in a minimum or maximum of `x * 18446744073709551615 + d`.
`refuse.sh` runs without and with `--lto=thin --enable-dataflow`; `tamper.py`, `behaviour.py` and `cases.py` take such flags from FLAGS.

## Later to be shared with `arm64/entry`
Guard, `Regs`, `Words`, the proof of the filter and its array part, SHA-256 and the receipt, `load64_ok`, `sum_bounds`, `same_eq`, `test/example.py`.
Within x86: the leaf part of `check_correct` from `lower/Main.lean`, `Ready` of `installed`, the page map of `Installed.Witness`.
