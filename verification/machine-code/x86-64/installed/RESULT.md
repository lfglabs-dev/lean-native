# From the linked file to the result on x86-64

Package `installed`: `../../image` joined with `../lower`. No sorry, `native_decide`, `bv_decide` or new axiom.
## Theorems (`Installed/Call.lean`)
- `call_correct`: `compile k` gives the bytes; `Image.check` accepts the linked file; `m` is a memory with `Image.Loaded`; the machine agrees
  with `m` (`Agree`); `k.inBounds xs`; RIP is at a branch that the checker reports; the caller has done its part (`Ready`, System V). Then
  every run gets to the return with `K.denote k xs`: the word in RAX, or the pointer in RAX and the bytes in the buffer (`Done`).
- `callFast_correct`: the same for `compileFast` and the CPU features that it reports.
- `call_total`, `callFast_total`: the same for whole machines, at the level of `compile_total`: store buffers, page faults, interrupts, other
  processors. As there, the caller's code after the return must end well, and that is a hypothesis.
- `object_call_correct`, `object_callFast_correct`, `object_call_total`, `object_callFast_total`: the same, but `call` or `jmp` is read from the object
  that the caller's compiler wrote (`ObjectCall`), not from the linked file. They also give `Image.From`: the whole function around the branch is the
  one in that object, up to the listed linker forms, and no 66 prefix shortens the branch.
## `call` or `jmp`
The checker accepts both, and the theorems cover both. The byte in memory decides (`isCall`), and it is the one in the object (`isCall_of_object`).
- `call`: control returns to the instruction after it, `site + 5`. RSP is as before. The buffer and the 8 bytes below RSP may change, nothing else.
- `jmp`, a tail call: before it RSP must point at a return address. Control goes there, to the caller's caller, **not** behind the `jmp`.
  RSP is 8 higher than at the `jmp`. Only the buffer may change.
## `apart` is gone
"No physical byte at two addresses" was a hypothesis about all addresses and is false on Linux. `compile_correct`, `compile_total` and the fast
ones now ask only (`Clear`, `once`): the buffer has no byte twice, and a store into it does not reach an input, the return address or the
code. Here the part about the code is not a hypothesis: it follows from `Installed.alone` of `check_sound`. For `call` the pushed return address must not
hit an input either (`Unpushed`), and the kernel's own bytes must not be mapped writable (`Agree`, below). All other aliases are allowed. `Before.of_apart` gives the old form.
## Still assumed about the operating system
1. `Image.Loaded` describes the Linux loader.
2. `Agree`, only at the addresses of the kernel and the branch: they are below 2^47 - 4096; the page table maps them for execution and the bytes of
   `m` are still there; nobody writes or remaps them during the call. For all pages: none is writable that is not so in `m`, and a
   writable address with the physical byte of an executable one has it in `m` too (nobody maps the program file again, shared and writable;
   a second mapping that only reads is allowed).
3. Buffer, inputs and stack are mapped with the usual permissions, and no other thread or device changes them during the call.
4. The AVX-512 state is switched on, if the code uses vectors. There is no CPU test in the code: the needed features are a hypothesis.

For `call_total` and `callFast_total` also, as in `compile_total`: the model has no other thread (`Alone`), and the calling task meets the
upstream model's `Plain`: among other things it is the only task and the first process of the model (`isRoot`, not the superuser), with no registered rseq area and no signal handlers. A process
started by glibc registers rseq, so these two do not speak of it as it is; `call_correct` and `callFast_correct` have no such condition.

Assumed about the caller: `Ready`, that is, its compiler put the arguments where System V wants them. The CPU model is trusted.
## The hypotheses can be met (`Installed/Witness.lean`)
An executable of 649 bytes is built in Lean with the bytes of `compile scaleK` (words `3 * x + c` into a buffer), a caller with `call` and one with `jmp`.
The kernel of Lean runs the checker on it (`accepted`). On a machine whose data page is mapped twice, with the input read through the second address,
`Apart` is false (`not_apart`), the checker finds a `call` and a `jmp` in the object (`object_branches`), and `call_witness` and `jmp_witness` get 20, 8, 2 in the buffer. There is no such witness for `compileFast` or for
the `_total` theorems; their extra hypotheses are those of `compileFast_correct` and `compile_total`.
## Tests
| | |
|---|---|
| build of the package after `lower` and `image` | 52 s at most |
| `test/Axioms.lean` | propext, Classical.choice, Quot.sound |
| `leanchecker`, 3 modules | exit 0 |
| `audit-spec` | 60 specs, 60 tight, 0 trivial, 0 vacuous |
| `test/link.sh DIR`: `sum_u64` (`compileFast`) and `scale_u32` (`compile`) linked by clang and lld with libc, PIE and not, run here | 2 programs, 1204 cases each, 0 failures |
| the same, `test/tamper.py`: each kernel byte with 3 changes, each branch byte with all 255 | 14808 programs, 0 accepted, 0 wrong messages |
The counts of `test/link.sh` with running programs, `leanchecker` and `audit-spec` are from the merge with `image` at 1860ea2f. With main at da43e7cd
(the final `image`) the build, the axioms, `leanchecker` and `test/tamper.py` were repeated with the same results; the programs were not run there (no AVX-512).
The same was done once more after `Agree.phys` was weakened and the strict-aliasing error in `test/main.c` was repaired.

## What this uses of `image` (names as on main da43e7cd; since then `check` also takes the allowed callers)
- In statements: `check`, `Report` (`view`, `addr`, `calls`, `sites`), `View.machine`, `Machine.x86_64`, `Loaded`, `Memory` (`byte`, `w`, `x`, `phys`), `Installed`,
  `Reaches`, `signed`, and new `From`, `Caller` (`call`, `byte`), `isCall`.
- In proofs of `Call.lean`: `check_sound`, `callers_sound`; `Installed.bytes`, `.perms`, `.alone`, `.calls`; `From.copied`, `Copied.kind`; `Reaches` and `check_ok` taken apart
  by position; `branch` and `isCall` unfolded; `quiet_pos`.
- In `Witness.lean`: also `view`, `view_loads`, `goodLoad` (by position), `Seg`, `View`, `Quiet`, `byteAt`, `Object.file`, `uses`, and `check` run by the kernel on a fixed file.
  `loaded_exists` is not used. The tests use the output of `image object` and `image check`.
## What this needs and `image` does not give
1. `0 < code.size`: still taken from `check_ok` and `quiet_pos`. A field of `Installed` would do.
2. That control gets to `site` with the arguments in place: RIP = `site` and `Ready` are hypotheses. The file now holds the function that the compiler wrote, but no
   theorem here runs it up to the branch, or on from `site + 5`.
3. Addresses below 2^47 - 4096 (`Loaded.fits` says 2^64), and all of `Agree`: `Loaded` is about the memory after the start, not about the page table during the call.
Closed by the repair: `call` or `jmp` as in the object; a 66 prefix before the branch; an unknown program in PT_INTERP (the known dynamic linkers stay trusted).
