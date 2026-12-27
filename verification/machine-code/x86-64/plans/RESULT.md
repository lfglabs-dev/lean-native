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
| `tamper NAME`: each byte of an entry with all 255 other values | `emit_u32_Erv3_0_v`, `emit_u32_Tamv3_1_`, `emit_u32_Lv1000_xv5_`, `total_u32_u64_0_v`, `join_max_u32_u32_0_v`: 543 to 1185 bytes, 1157445 changes, 0 accepted |
| `test/time/time.py`: against stock Lean and C, and `--steps` for the instructions for each element | needs `lean-native` and clang; no numbers here, they depend on the machine |
