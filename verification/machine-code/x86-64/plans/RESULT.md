# Plans for x86-64

A plan is a program of the loop language for one term of `../../rules`, with a base version and one for AVX-512, and the entry of `../entry` in front.
There is no list of programs: the search of `Rules` finds the term of a compiled function, and `planOf` (`Plans/Name.lean`) makes the plan from it, or
none if the plan would be too large or no shape of it has enough registers.

## What is proved
| theorem | the function | result |
|---|---|---|
| `emit_correct`, `sends_correct` | `emit c g`: keep the words with `c`, write `g` of them | array in the caller's buffer |
| `fold_correct` | `total g i`: the sum of `g`, from `i` on | word |
| `join_correct` | `joined op g i`: the same with min, max, and, or, xor | word |

Each says: bytes that `check` accepts for the plan, in a program that `Image.check` accepts, called with the arguments in place, give the function's value on every array, or
status 0 and no value: if the feature word lacks what the plan needs, and for `emit` from 2^59 elements on. The
shape of the loops (`Shape`: registers for constants, blocks in a round, shift behind the loop) is free in the theorems, so its choice in `Name.lean` is not trusted.
`planOf_emit`, `planOf_total` and `planOf_joined` say that whatever `planOf` gives for a term is such a plan, and `planOf_fits` that each of its kernels has at
most 3200 parts, the limit of `Rules/Size.lean` that ARM64 has too. No theorem says that a term has a plan. Axioms: propext, Classical.choice, Quot.sound.

## What the bytes compute, without a plan (`Plans/Computes.lean`)
**`ComputesArray size bytes mask f`**: the machine code `bytes` (`size` bytes, written as a number) computes `f : Array UInt32 → Array UInt32`. For every file that
`Image.check` accepts with these bytes, every load of it, and every call at a site that the checker reports: each execution comes back to the
caller, with the array `f xs` if `xs` has fewer than 2^59 elements and the feature word has all bits of `mask`; otherwise with this array, or with status 0
and nothing written but the return address that a `call` pushes. No plan, rule, search or name of a program is in the statement.

- `computes_array`, one theorem for the signature: if `planOf (.emit c g) = some p` and `Entry.check p` accepts the bytes, with whatever hints, they compute
  `emit c g`, with the mask of `p.needs`. It is `emit_correct` with other words around it. `computes_multiplesOf3`: the same for `filterPlan`, which `planOf` does not make; mask 3.
- **Every run condition has this form.** `goes_iff`: a plan of `planOf` for an array runs exactly if the size is below 2^59 and the bits of its mask are
  set. The mask is 3 (SSE2, CMOV) for a map with at most 8 operations (`oneByOne`), else 31 (also POPCNT, AVX-512F, AVX-512DQ).
  None had to be left out. `total` and `joined` return words and are not of this signature.
- `ComputesArray.mono`: with more bits in the mask the statement says less.
- It is empty for bytes that no accepted file contains. The witnesses show that it is not for theirs.

### Witnesses (`Plans/Witness.lean`)
Two programs of clang and lld, in which a C function hands its arguments on with a tail `jmp`; `test/programs.sh` makes `Plans/Programs.lean` with their bytes. Lean's kernel runs `Image.check` on both.
| | |
|---|---|
| `filter_computes` | the 518 bytes of the filter compute `multiplesOf3`, with mask 3 |
| `refusal_computes_nothing` | 11 bytes that always answer status 0 (`mov eax, 0; mov edx, 0; ret`) compute no `f`, with no mask. Proved by a call in which they have to give an array: `refusal_answers` runs them |
| `premises_met` | all premises of a call hold together, in one constructed state: accepted file, `Loaded`, `Agree`, `ObjectCall`, RIP at the site, and the run condition, on a valid machine |
| `filter_unique`, `filter_not` | the bytes of the filter compute only functions with `f #[3, 5, 6, 7, 9] = #[3, 6, 9]`; so not `id` |

`reaches_meet` (`Plans/Meet.lean`) refutes a statement about all runs: if the code is proved to reach `P` and to reach `Q`, and no instruction
follows a state of either kind, then some state is both.
That the bytes of the refusal are wrong for `multiplesOf3` is a case of the second line; that `Entry.check` accepts one string of bytes only for a plan and its hints is `check_unique`.

### Premises
All are in the statement of `ComputesArray`. "As before" compares with `emit_correct` and `multiplesOf3_correct`.
| about | premise | |
|---|---|---|
| file | `Image.check` accepts it, with these bytes, for x86-64. It covers only the uses in the objects given as `callers`; see "Which uses, of which objects" in `../../image/RESULT.md` | as before |
| loader | `Image.Loaded`: memory after the start is what the program headers say, with page size and base allowed by the file | as before |
| pages during the call | `Agree`, for the entry and the branch: addresses below 2^47 - 4096, mapped for execution, bytes as loaded, nobody writes or remaps them; no page is writable that was not; the program file is not mapped again shared and writable | as before |
| processor | the CPU model of `../port`. `FeatureWordTrue`: a set bit of R8 is true on every core, and the bit of AVX-512F says also that the operating system has switched the state on. `feature_word_true` proves it for a word made by `wordOf` | as before |
| control | RIP is at the checked branch. That the caller gets there is not proved | as before |
| registers | RDI the array object, RSI 8 times its size, RDX the second object, R8 the feature word | as before |
| slots and output buffer | below 2^59 elements: slot `i` holds `2 * xs[i] + 1`; the slots are readable; the second object behind its header (size, capacity, one slot for each element) is writable, has no byte twice, and shares none with the input's slots or the return address; the push of a `call` does not hit the input's slots | **more is asked**: before only if the entry runs, now also if feature bits are missing. `ComputesArray` allows an array as the answer also where a bit is missing, so it needs a valid buffer there |
| stack | the 8 bytes of the return address below 2^47 and at a multiple of 8, writable for a `call`; for a `jmp` they hold the return address. No other stack is used, and RSP need not be a multiple of 16 | as before |
| other threads, devices | they do not change the code, the input, the second object or the return address during the call (`Footprint`) | as before |

No premise about the arithmetic flags, DF, MXCSR, the x87 state, or what is in the vector and mask registers. Of these the result says: DF is
kept, the parts of ZMM0-15 above the low 128 bits are kept or 0, and the callee-saved integer registers are kept. It says nothing about MXCSR and x87 afterwards; in the model no step of
this code changes them (`Vec.Step`), but no theorem here states it.
The object's header, reference counts, and what is done after status 0 belong to the caller. The statement is about one thread of the model;
for whole machines, with interrupts and page faults, there is `call_total`, which has not been put into this form.

### What a statement for `ByteArray → word` would need (not done)
- The layout: the bytes of a `ByteArray` lie unboxed from offset 24 on. So a premise "byte `i` at 24 + i is `xs[i]`" for `slots`, and the size in bytes in RSI; no second object, so
  `buffer`, `once` and `slotClear` go. `FoldCall` in `Plans/FoldUser.lean` is the pattern, with boxed slots.
- The result: the word in the low bits of RAX, what the bits above hold, RAX = 0 at a refusal, and memory unchanged but the return address (`Folded`).
- The run condition: for the folds over `Array` it is a mask alone (`folding`). Whether a size bound is needed must be found out from the new guard.
- A class theorem needs plans that read unboxed bytes, one or many at a time. The plans here read slots of 8 bytes, and `planOf` has no term for a `ByteArray`. The terms would come first.
- Witnesses as above. A refusal can not be told from the value 0 by RAX, only by the status in RDX.

## Not done
- `build-exe` does not use the plans yet. It would need a wrapper for a result that is a word, and an entry in the driver's route.
- Conditions joined by and/or, `map` with `if`, and `or` with `if` hold their masks in vector registers. Forms with a mask register for the operands would be shorter, but are
  new forms, and they change `LeanNative/Roadmap/Loop/Mach/Code.lean`, to which the hardware logs of ARM64 are bound.
- The base version has no SSE or AVX2 loop. Only `UInt8`, `UInt16` and `UInt32` as elements.

## Tests (AMD Ryzen 9 9950X3D with AVX-512, in a VM)
| | |
|---|---|
| `test/run.sh 1 400` and `2 400`: machine code against the plain Lean function | 14540 and 14454 cases, 0 failures: 11110 and 11013 computed the value, the others were declined as they must be; 4 of 4 planted faults reported |
| `lake build Wrong`: plans that differ from the right one in one place | 401 plans of 10 programs, all refused; 4 lying functions refused; a kernel of 3200 parts has a plan, one of 3202 has none |
| `../../rules/test/gate.py` with `gate`: from the compiled function to the plan | 146 modules, 0 failures |
| `test/Axioms.lean`, 25 theorems | propext, Classical.choice, Quot.sound |
| `tamper NAME`: each byte of an entry with all 255 other values | `emit_u32_Erv3_0_v`, `emit_u32_Tamv3_1_`, `emit_u32_Lv1000_xv5_`, `total_u32_u64_0_v`, `join_max_u32_u32_0_v`: 543 to 1185 bytes, 1157445 changes, 0 accepted |
| `test/time/time.py`: against stock Lean and C, and `--steps` for the instructions for each element | needs `lean-native` and clang; no numbers here, they depend on the machine |
