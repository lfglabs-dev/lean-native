# Semantic trust diff 3

A table of assumptions, not of files. **Nothing here is in force.** "Today" is the base 6a7da1cb. "With" is DESIGN-3 with the flag on and an image installed.
Status: *same*, *wider* (today's assumption, for more programs or more code), *narrower*, *new*.
Every row but 1 and 3 concerns only builds that install an image. A build without one trusts what it trusts today, and that the longer files 3, 5, 6, 7 of DESIGN-3 do the old thing right.
In "Evidence": [P] proved, [M] measured here, [R] read, [A] planned. "Old" is the row in TRUST-DIFF.md; "–" means it was missing there.

**Sum: 2 same, 9 wider, 1 narrower, 14 new, none of today's gone.** The entries grow from five to eight, the assumptions by much more.

## Evidence and authorization

| # | Old | Assumption, exact text | Status | Who relies on it | Evidence | Later |
|---|---|---|---|---|---|---|
| 1 | 1 | Lean's kernel and runtime and `/usr/bin/sha256sum` are right. | same | both routes | the attack suite of `accept`, by hand [R] | – |
| 2 | 1 | Nobody else writes in the gate's private directory. | **wider**: the search program runs before the gate with the user's rights, as the elaboration code does today, and could leave a process behind | both | mode 0700, which does not stop the same user [R] | run the search under another user or in a sandbox |
| 3 | 2 | The digests of the toolchain's modules and of `Kernel.olean`, taken when this compiler was built, are those of an honest Lean 4.37.1. | same | both | taken by the build [R] | – |
| 4 | 3 | The digest in the gate is the one of the meaning of our `Entry.ComputesArray`; the function that makes the text for it leaves out nothing that matters; and the definition says what we want. | **new** | image | three forged definitions refused [M]; the definition has a witness that its premises hold together and is false for other functions [R: `premises_met`, `filter_unique`] | library in the base: then no digest function |
| 5 | 4 | `Image.check` and `bytesOf`, compiled into `kernel-install`, compute the functions of the theorem. | **new**, of the kind of `K.decode` today | image | their constants are compared with the proof's [M]; the compiled code is not covered by that | – |
| 6 | – | The number that holds the routine for the feature word, compiled, is the constant of the theorem `MakesFeatureWord`. | **new**, of the kind of `install_ok` today | image | theorem [P, in the probe] | a rule in the gate for it |
| 7 | 5 | `loudCall?`, `followsStock` and `hasStartup` run in `build-exe`, a process that has run the user's elaboration code; their answers are honest. | **wider**: for images too | both | none against an elaborator that attacks its process [R] | a separate clean process, if wanted |
| 8 | 6, 8 | The code that stock runs for `f` is what the toolchain alone makes of the definition, by comparing C text per function (`followsStock`). No theorem is about this comparison. | **wider**: for images too | both | its tests in the repo [R] | – |
| 9 | 7 | No function in `quiet` has an effect that Lean's equality does not see. | **wider**: a list for arrays and `UInt32` beside the 19 operations | both | to be read one by one; `panic!` and `dbgTrace` must stay refused [A] | derive the list |

## The program around the function

| # | Old | Assumption, exact text | Status | Who | Evidence | Later |
|---|---|---|---|---|---|---|
| 10 | 10 | "`build-exe` gives `kernel-install` the module it ingested, its fallbacks and stock's C text, and they are those of the program in the hashed `.olean`. `kernel-install` does not authenticate them and nothing compares them, so a valid proof about one artifact (the hashed `.olean`) authorizes a replacement in another (the program handed over). […] The process that hands over has run the program's elaboration code." (TRUSTED.md). It includes that the hashed `.olean` belongs to the source that the user gave. | **wider**, text unchanged: for images too. The declining arm is part of the module handed over | both | none; the receipt says `program_authenticated: false` [R] | the clean process that was dropped |
| 11 | 11 | The refusals on names and calls are enough for the calls in the module, in stock's C text and in closures to reach the new code. | **wider**: the function takes an object. `every_call_words` is about scalar words and does not apply | both | the forms that were built ran right [M]; for words: two theorems [P] | a theorem for the wrapper |
| 12 | 13 | The declaration that `LCNFIngest` makes of `f` says rightly whether `f` owns its argument (`borrow`), and all callers keep to it. | **wider**: today both sides of a call come from the same compiler; now the wrapper is ours and follows the flag | wrapper | `arrayWrapper_ok` covers both cases [P]; the flag itself is read | ownership in a theorem about ingestion |
| 13 | 14 | Code that enters the module from outside gives each parameter a value of its declared type: a word, or a live array object whose elements are boxed `UInt32`. | **wider**: today scalar words | both | – | – |
| 14 | 15 | An `Array UInt32` has 24 bytes before the slots, its size at the place that the wrapper reads, 8 bytes for each slot, and slot `i` holds `2 * xs[i] + 1` (`ObjectCall.slots`, `Holds`). | **wider**: for code that LLVM does not make | `computes_array`, `machine_entry` | link tests of the authors on AMD Zen 5 [R]; here with a stand-in for the code on ARM64 [M] | one memory model for all proofs |

## Runtime, wrapper, calling convention

| # | Old | Assumption, exact text | Status | Who | Evidence | Later |
|---|---|---|---|---|---|---|
| 15 | 16 | `Contracts`, fields `outside`, `size`, `toNat`, `empty`: `lean_native_rt_array_size` returns the size; `lean_native_rt_usize_to_nat` gives a small `Nat` below 2^63; `lean_native_rt_mk_empty_array_with_capacity` returns a new object at an address where nothing lives, with room for `n` elements; writing the size and the slots makes it that array. | **new** | `arrayWrapper_ok` | the three are short functions of the runtime [R]; runs [M] | from a model of the allocator |
| 16 | 17 | `∀ args h Q, machineCall cfg W file code rep args h Q → P.extCall w.entry args h Q`: the compiled wrapper puts the five arguments in RDI, RSI, RDX, RCX, R8, the heap is in memory as `Holds` says, the return address lies below 2^47 at a multiple of 8, and execution really gets to the checked call. The same for the reader and its call of the routine. | **new** | `wrapper_on_machine` | LLVM's C convention; not proved | prove the few instructions of the wrapper object in the model |
| 17 | 18 | During the call nobody writes the argument, the new array or the return address (`Footprint`: `stable`, `writable`). | **new** | every theorem on `Vec.Reaches` | Lean does not write shared objects; the new array is known to nobody [R] | – |
| 18 | – | The code leaves MXCSR and the x87 state as they were. The result of `ComputesArray` does not say so. | **new**, small | compiled code after the call | no step of this code changes them in the model [R, plans/RESULT.md]; no theorem | add it to `Back` |
| 19 | – | A program may need memory for one more array of the size of the argument, and may end for want of memory where it did not before. | **new**, a change of behaviour and not a premise | users | `Contracts` says nothing of such a run [R] | write in place if the array is not shared |

## File, loader, processor

| # | Old | Assumption, exact text | Status | Who | Evidence | Later |
|---|---|---|---|---|---|---|
| 20 | 20 | LLVM and the linker keep the meaning of the program. | **narrower**: not for the loop in the image. Still for the wrapper, the reader and everything else | all | `Image.check` compares the bytes in the linked file [P about the file] | – |
| 21 | 21 | `Image.Loaded P file view n m`: the page size is 2^k with k ≥ 12 and the file is made for it; each byte of a segment that is not writable, shares no page with another, and is no target of a relocation is in memory as in the file, with the segment's rights; a second address shows it only if a segment maps it there. | **new** | `check_sound` and all above | `Loader.lean`, 76 lines; ELF tests [R] | – |
| 22 | 22, – | `Agree`: the code and the branch lie below 2^47 − 4096; the bytes there are as loaded, and nobody writes or remaps them during the call; no page is writable that was not when loaded; nobody mapped the program file again, shared and writable. With it: the file that runs is the file that was checked. | **new** | all theorems about the image | none | – |
| 23 | 23, 24 | Every object of the link that uses the code is in the list given to `Image.check`; no library and no computed jump enters it; no address of it is computed without its symbol; the calling function has no second name. | **new**. For the objects in the list it is a theorem | image | `uses_complete`, `calls_allowed`, `kernel_undefined` [P]; the rest is named as not covered in image/RESULT.md [R] | give all objects of the link to `check` |
| 24 | 25 | The model of the x86-64 processor equals the processor for the 276 instruction forms in `verification/machine-code/x86-64/manifest.json`. | **new** | all theorems about bytes | runs for each form on AMD Zen 5. Not tested: Intel, faults, page tables, other cores, interrupts, order of memory accesses [R] | runs on Intel |
| 25 | 26 | `UserConfig.Valid h e`: "the setup could be a real machine as Linux sets it up"; CPUID and XCR0 tell the truth, and user code may run CPUID. | **new** | `cpuWord_true`, `MakesFeatureWord` | one processor type [R] | – |
| 26 | – | All processors of the machine report the same features (`homogeneous`), and this does not change while the program runs; a program that moves to another machine in the middle breaks it. `FeatureWordTrue` needs each set bit on **every** core. | **new** | the same, and every call with a set bit | – | – |

## Assumptions of older texts that do not come

| Assumption | Why not |
|---|---|
| `renameInC` changes only the name (old 12) | no C text is renamed [M] |
| Initializers of toolchain modules run in the deciding process (old 9) | no compile there [A] |
| The feature word is written before it is read, and two threads may do so (old 19) | the reader has no memory. If a cache comes later, the assumption comes with it: "aligned monotonic loads and stores of 64 bits do not tear" |
| No ThinLTO over the images | a check: `--lto=off` or no image [A]. Objects are machine code |
| Only the wrapper calls the code | theorem `calls_allowed` for the objects in the list [P]; the rest is row 23 |
| DF is clear, or the vector registers have some state | the statement has no such premise; DF is kept [P] |
| The program's files are read before the search runs | a check: the digest of `Main.olean` is taken before the search starts; a later change makes the gate refuse [A] |
| Every use is reported (old 23) | theorem `uses_complete` [P], for the objects in the list |

## What does not change

No new axiom; the gate accepts the same three. No `native_decide`. No weaker statement. No check is removed. No C or assembly of ours is trusted: the code comes from the theorem as a number.
