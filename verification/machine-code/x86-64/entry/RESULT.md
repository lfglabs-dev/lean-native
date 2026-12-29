# One image for both kinds of CPU: guard, choice, kernels (x86-64)

Package `entry`: `../installed` and `../../image` (both unchanged) joined with a stub that the machine runs before the kernel.
An image is: the comparisons of the guard, a test of the feature word, the code of a version with AVX-512, the code of a version
without it, and a refusal. Status in RDX: 1 is run, 0 is not run; then the buffer is not written and RAX is 0.

## Theorems
- `call_correct` (`Entry/Call.lean`): from a branch that `Image.check` reports in the linked file, through the loader's memory (`Image.Loaded`,
  `Agree`), every run gets to the return with `Done`: the status, a result that satisfies the `post` of the rule in RAX or in the buffer, all other memory
  and the registers of the caller kept. `post` is "equal to `p.base.denote xs`" unless the rule says something else. `filterRule` does (`Kept`): the number of
  kept elements and these elements; the slots behind them may hold anything. **No `inBounds` hypothesis**: a `Rule` carries the proof that its guard is enough, and the code checks the guard.
- `call_total`: the same for whole machines (store buffers, page faults, interrupts), with the hypotheses of `compile_total`: the caller ends well
  from every state after the return, the footprint is valid, no other task shares the memory, the thread is ready and nothing is pending in the kernel.
- `multiplesOf3_correct` (`Entry/User.lean`): for `xs.filter (fun x => x % 3 == 0)` on `Array UInt32`, from the bytes of the file to the elements
  and the size of exactly this array. No kernel and no `K.denote` is left in it. The entry reads and writes the slots of the array objects itself: the
  theorem says that slot `i` holds `2 * xs[i] + 1` at the call (`ArrayCall`), and `2 * ys[i] + 1` afterwards in the result `ys` (`ArrayAt`).
  It runs for fewer than 2^59 elements, if SSE2 and CMOV are in the word.
- `filterRule`: `x % 3 == 0` one word at a time and eight at a time (`compress`), both proved equal to the filter. `sumRule`: `sumK` and its
  `vectors` version, no guard needed; this one stops at `K.denote`, there is no user function for it.
- `check_unique`: for a plan and its two hints (`f`, `g`) the checker accepts one string of bytes only.
- `entry_forms`: every instruction of an accepted entry is of a form in `lower/HARDWARE.md`; the stub needs no new form.

## CPU features
The entry reads a **word that the caller makes from CPUID and XCR0**; it does not run CPUID.
- `FeatureWordTrue` is the only hypothesis about features and the operating system: a set bit is true on every core, and the bit of
  AVX-512F also says that OSXSAVE is set and XCR0 has SSE, AVX, opmask, ZMM_Hi256 and Hi16_ZMM.
- `feature_word_true` (`Entry/Feature.lean`) proves it for a word made by the rule `wordOf` from CPUID leaves 1 and 7 and from XCR0, on
  every valid machine of the CPU model (reported features work; all cores report the same). `test/feature.h` is this rule in C, for the tests.
- `cpuWord_true` (`Entry/CpuWordProof.lean`): the bytes of `Entry/CpuWord.lean` return a word that is true, on every valid
  machine, and keep memory and the caller's registers. That they leave out no feature is tested (`test/word.py`), not proved.
- Why a word: no new instruction form, RBX is not touched by a CPUID, and the cost. **Author's timing**, Ryzen 9 9950X in a KVM
  guest, `test/time.sh`, medians: CPUID 641 ns (it leaves the guest), the word 1744 ns; the filter in its first form, on 4-byte words, with the word at hand 5.9, 11.3, 309 ns for
  0, 16, 1003 elements, and 1727, 1828, 1933 ns if the word is made for each call. On bare metal CPUID is cheaper; not measured.
  A program of `build-exe` makes the word for each call on 2048 elements or more and gives smaller arrays to the ordinary code, so that no
  threads share a variable.

## Assumed
Those of `installed/RESULT.md` about the loader and the page table; `FeatureWordTrue`; and `Ready`: the arguments in the System V registers,
the buffer writable and apart from the inputs, but only if the entry runs. The CPU model is trusted.
`Entry/Witness.lean` meets the hypotheses for a linked program of 1208 bytes: #[3, 5, 6, 7, 9] gives 3, 6, 9 on a machine with AVX-512
and on one without it, and a size of 2^62 bytes with null pointers is refused. There is no witness for `call_total`.

## Tests (AMD Ryzen 9 9950X, AVX-512; no other processor)
| | |
|---|---|
| `test/Axioms.lean`, 24 theorems | propext, Classical.choice, Quot.sound |
| `leanchecker`, all modules | exit 0 |
| `audit-spec` of turbo-lean eed12784, conditions of CI | 240 specs, 240 tight, 0 vacuous, 0 trivial |
| `test/run.sh`: entries against plain Lean `Array.filter` and `K.denote`, sizes 0, 1, 15, 16, 17, 1003, 1000003, random; 450 random guards | 2218 cases, 962 run, 1256 not run, 0 failures; 4 of 4 planted faults reported |
| both versions, by the feature word; the harness sees by ZMM16-31 which one ran | 245 runs with AVX-512, the right version in each case where it can be seen |
| the same, linked with libc, PIE and not, against a plain C loop | 624 cases each, 0 failures |
| `test/Receipt.lean`: SHA-256 of the code, equal to `sha256sum`; each byte of the entry changed in the linked file, one bit | 518 changes for each of two programs, 0 accepted |
| `test/Tamper.lean`: each byte of both entries with all 255 other values | 693 + 518 bytes, 308805 changes, 0 accepted |

A fast version is judged by its own text: `fills` can be false for a program that `vectors` has already changed, and then its buffer is still cleared.
A CPU without AVX-512 was not at hand: that version ran on this machine, chosen by the word.

## The program `x86-entry`
`lake build x86-entry` makes it. For a function `f : Array UInt32 → Array UInt32` of a compiled module, `Entry/Gate.lean` looks for a proof of
`f = PlanName.denote p`, for the name `p` of a plan, and `Entry/Accept.lean` gives the proof to the replacement gate of the root package (`acceptEquation`), which decides.
Then `Entry/Code.lean` looks at the compiled code in the module's file. It refuses a definition that is not written with one parameter (a constant,
`def f := mkF 3`), code that reaches a function which may print or report a panic (`dbgTrace`, `panic!`), and code that is not what the
toolchain alone makes of the definition. The last two are `loudCall?` and `followsStock` of the root package. The file does not have the last
phase of the compiler, which is run again; `build-exe` still has to compare it with stock's C text.
`Entry/Files.lean` writes the object with the machine code, and looks at the bytes, the calls and the segments of the linked program.
`plan_correct`: for every `p` and such an `f`, the bytes that `check` accepts for `p.plan` compute `f`.
The wrapper is the LNIR0 declaration `arrayWrapper` of the root package; `arrayWrapper_ok` says that it returns `f xs`, if the calls it makes do what `Contracts` says.
`wrapper_on_machine` (`Entry/Joined.lean`) joins the two: the part of `Contracts` about the machine code follows from `multiplesOf3_correct`, if
each live object of the heap lies in memory as `Holds` says (objects apart, in user memory, no byte mapped twice, an array as the size, the
capacity and the slots) and calling the entry is running its bytes in the CPU model (`machineCall`). The object's header may be anything that depends on its 8 bytes only.
`Contracts` says that a call gives an array only for sizes with 24 + 8n < 2^63. A run that ends because memory is used up is not described.
After the call only the slots of the writable arrays and the 8 bytes of the return address have changed (`Back.frame`).
`Entry/JoinedWitness.lean`: a state with 64 objects of 64 bytes, in which the entry runs (3, 5, 6, 7, 9 gives 3, 6, 9), and a program for which
every hypothesis is proved in it. The kernel's part of the CPU state may be anything.
Not proved: what `Contracts` says of the runtime's functions, that the compiled wrapper makes the call as `machineCall` says with
the heap in memory as `Holds` says, and that the program hands the feature word on.

## In a program of `build-exe`
`lean-native build-exe --backend=hybrid` runs `x86-entry` if it is there (`LeanNative/Driver/ImageRoute.lean`), and puts the filter entry into a program with a
function that the gate accepts. The program is linked under another name and gets its own after `check`; if `check` refuses, the build fails and leaves no
program. Any other function keeps its ordinary code, and the field `image` of the receipt says why. `--x86-entry off` turns this off.
**Installed compiler:** `scripts/install_compiler.py PREFIX` copies `lean-native`, `x86-entry`, `Kernel.olean` and `Entry/Spec.olean`. The machine code is
computed inside `x86-entry`; the digests of the two modules and of `Init` and `Std` are inside the programs since they were compiled. A file that is
missing or changed gives the ordinary build with the reason in the receipt; `test/buildexe/installed.py` tests this with the checkout hidden.
Tests in `test/buildexe`, with NATIVE = `lean-native` and HELPER = `x86-entry`: `cases.py`, `gate.py`, `refuse.sh`, `tamper.py`, `attacks.py`, `behaviour.py`, `installed.py`, `time.py`.
`refuse.sh` runs without and with `--lto=thin --enable-dataflow`; `tamper.py`, `behaviour.py`, `cases.py` and `attacks.py` take such flags from FLAGS.

## Later to be shared with `arm64/entry`
Guard, `Regs`, `Words`, the proof of the filter and its array part, SHA-256 and the receipt, `load64_ok`, `sum_bounds`, `same_eq`, `test/example.py`.
Within x86: the leaf part of `check_correct` from `lower/Main.lean`, `Ready` of `installed`, the page map of `Installed.Witness`.
