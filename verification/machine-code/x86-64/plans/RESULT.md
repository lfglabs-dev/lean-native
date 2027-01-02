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

## Ordered folds over the bytes of a `ByteArray`

**`ComputesWord size bytes mask f`** (`Plans/ByteComputes.lean`): the machine code `bytes` computes `f : ByteArray → β`, where `β` is a word of at most 64 bits (this bound is part of the statement). Like `ComputesArray` it speaks of every
file that `Image.check` accepts with these bytes, every load and every checked call, and names no plan, term or search. RDI is the object, RSI its length, RDX the feature word.
Each execution comes back with the word in RAX, extended with zeros, and status 1 in RDX; or, only if a bit of `mask` is missing, with 0 in both. Nothing is written but the return address of a `call`; the
callee-saved registers and DF are kept. It holds for every length, 0 too, and no byte behind the array has to be readable. The head of the module lists the differences from `ComputesArray`.
MXCSR is not among the registers that `Vec.Reaches` names: `step_mxcsr` says of each step that it keeps it.

| theorem | what it says |
|---|---|
| `computes_word` | **the class**: for every loop `F : BFold` and every `f` that it is (`F.Is f`) with a result of at most 64 bits, bytes that `Entry.check` accepts compute `f`, with mask 3 (SSE2, CMOV). The second kernel may be any one with `Right F k` |
| `split_right` | every kernel that `splitK` makes is right: blocks of 64 bytes in lanes of AVX-512, for a step `s ↦ φ s ⋄ g b` where `φ` is a product and `⋄` is `+`, or `φ` is linear over GF(2) and `⋄` is exclusive or |
| `foldl_bytes`, `forIn_bytes`, `index_bytes`, `range_bytes` | `xs.foldl`, `for b in xs`, and index loops are folds over the bytes |
| `table_is` | the table loop `T[(c ^^^ b) &&& 255]! ^^^ (c >>> 8)` is in the class, for any table and any two constants. The theorem is about the value of `T[i]!`: with fewer than 256 entries a lookup can be out of bounds; then the compiled function also calls the panic handler, and the code does not |
| `crc32_computes`, `crc32c_computes`, `hash_computes`, `adler_computes` | 477, 480, 168 and 150 bytes compute the functions of `Plans/ByteLoops.lean`, one byte at a time |
| `crc32Lanes_computes`, `crc32cLanes_computes`, `hashLanes_computes` | 8235, 8241 and 1550 bytes compute them, with a kernel for blocks. `crc32c` differs from `crc32` in one constant |
| `bytes_premises`, `hash_unique`, `hash_not` | the premises hold together in one state; the bytes of the hash compute only functions with one certain value on 4 given bytes, so not a wrong function |
| `array_entry`, `wrapper_computes` (`Plans/Joined.lean`) | from `ComputesArray … f`, with `(f xs).size ≤ xs.size`, to the part of `Contracts` about the machine code, and to the wrapper, for every `f` |
| `word_entry`, `word_alone` | from `ComputesWord … f` to the value, the status and the unchanged heap after the call; with all bits of `mask` in the feature word RAX alone is `f xs` |
| `filter_joined`, `word_joined` (`Plans/JoinedWitness.lean`) | the two joined theorems used once each; `word_met` has all premises of the second in one state |

The functions are written here and are in no benchmark. The bytes come from `compile` (`test/bytes.sh`); what the searches found is written down as a hint, and the checker alone decides.

### Premises
Those of `ComputesArray` about file, loader, pages, processor, control, stack and other threads. About the arguments: RSI is the length, byte `i` is at `24 + i`, these bytes are readable and the push does not hit them.
The reference count is not mentioned. `Plans/Joined.lean` **assumes more of the runtime**, as hypotheses: `Stores` (an object that is `xs` has its bytes from 24 on, within its extent; it cannot be derived here, because
`IsObject` describes the bytes of arrays of `UInt32` only), and, as `Entry/Joined.lean` does, `FeatureWordTrue`, `HeapHolds` and `machineCall` or `wordCall`, `Others`, and the ordinary code.

### Which of them are faster
Instructions for one call, from the time stamp counter of the emulator Bochs 3.0, which adds one for each instruction. The C loops are those of `test/bytes_run.c`, from clang at `-O2` for plain x86-64. **No time was taken on an x86-64 processor**; the times in `qemu.log` are those of an emulator and say nothing about one.

| length | 16 | 64 | 100 | 256 | 1024 | 5000 |
|---|---|---|---|---|---|---|
| CRC-32, C loop with a table | 131 | 443 | 677 | 1691 | 6683 | 32527 |
| `crc32` | 1615 | 6367 | 9931 | 25375 | 101407 | 495031 |
| `crc32Lanes` | 1627 | 1026 | 4590 | 1620 | 3996 | 17064 |
| hash, C loop | 227 | 827 | 1277 | 3227 | 12827 | 62527 |
| `hash` | 430 | 1630 | 2530 | 6430 | 25630 | 125030 |
| `hashLanes` | 458 | 158 | 1094 | 398 | 1358 | 6526 |
| Adler, C loop | 198 | 702 | 1080 | 2718 | 10782 | 52530 |
| `adler` | 368 | 1376 | 2132 | 5408 | 21536 | 105032 |

- **No loop one byte at a time gains anything.** A kernel is code without data, so a table becomes eight rows of a bit matrix, each of which computes the index again: 99 instructions for a byte, against 6.5.
- The blocks take 3.1 instructions for a byte of a CRC and 1.25 for the hash. The up to 63 bytes behind the last block go through the slow loop.
- So a caller should use these entries only with AVX-512 and from some length on: by this count about 2000 bytes for a CRC and about 200 for the hash if the rest may be 63 bytes long. It can do so with the feature word: with 0 the entry declines, which only the second result (RDX) tells from the word 0.
- The `crc32` instruction of the processor, which these plans do not use, is the better way for CRC-32C.

### Tests
`test/bytes_run.c` compares the seven entries with values that Lean computes (`test/ByteExpected.lean`), for lengths 0 to 5000, at the end of a page. Under qemu-user 7.2, which has no AVX-512: 875175 calls, 0 failures.
The kernels for blocks ran under Bochs with the same values, 15159 calls for each entry, 0 failures. **None of them has run on a real x86-64 processor.**

### Not done
- No wrapper for a word in the compiler, and no theorem about one; `build-exe` does not use these entries.
- No search finds the `BFold` of a compiled function: the instances name it, with a short proof of `F.Is f`.
- No blocks for more than one state word (Adler), for steps that are not of the form above (FNV-1a), for CRCs with the high bit first, or for CRCs of 64 bits (over 3200 parts).
- A table that is not linear over GF(2) becomes a chain of comparisons; a large one gets no entry.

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
| `test/Axioms.lean`, 212 theorems | propext, Classical.choice, Quot.sound |
| `tamper NAME`: each byte of an entry with all 255 other values | `emit_u32_Erv3_0_v`, `emit_u32_Tamv3_1_`, `emit_u32_Lv1000_xv5_`, `total_u32_u64_0_v`, `join_max_u32_u32_0_v`: 543 to 1185 bytes, 1157445 changes, 0 accepted |
| `test/time/time.py`: against stock Lean and C, and `--steps` for the instructions for each element | needs `lean-native` and clang; no numbers here, they depend on the machine |
