# From the linked file to the result on x86-64

Package `installed`: `../../image` (unchanged) joined with `../lower`. No sorry, `native_decide`, `bv_decide` or new axiom.
## Theorems (`Installed/Call.lean`)
- `call_correct`: `compile k` gives the bytes; `Image.check` accepts the linked file; `m` is a memory with `Image.Loaded`; the machine agrees
  with `m` (`Agree`); `k.inBounds xs`; RIP is at a branch that the checker reports; the caller has done its part (`Ready`, System V). Then
  every run gets to the return with `K.denote k xs`: the word in RAX, or the pointer in RAX and the bytes in the buffer (`Done`).
- `callFast_correct`: the same for `compileFast` and the CPU features that it reports.
- `call_total`, `callFast_total`: the same for whole machines, at the level of `compile_total`: store buffers, page faults, interrupts, other
  processors. As there, the caller's code after the return must end well, and that is a hypothesis.
## `call` or `jmp`
The checker accepts both, and the theorems cover both. The byte in memory decides (`isCall`).
- `call`: control returns to the instruction after it, `site + 5`. RSP is as before. The buffer and the 8 bytes below RSP may change, nothing else.
- `jmp`, a tail call: before it RSP must point at a return address. Control goes there, to the caller's caller, **not** behind the `jmp`.
  RSP is 8 higher than at the `jmp`. Only the buffer may change.
## `apart` is gone
"No physical byte at two addresses" was a hypothesis about all addresses and is false on Linux. `compile_correct`, `compile_total` and the fast
ones now ask only (`Clear`, `once`): the buffer has no byte twice, and a store into it does not reach an input, the return address or the
code. Here the part about the code is not a hypothesis: it follows from `Installed.alone` of `check_sound`. For `call` the pushed return address must not
hit an input either (`Unpushed`). All other aliases are allowed. `Before.of_apart` gives the old form.
## Still assumed about the operating system
1. `Image.Loaded` describes the Linux loader.
2. `Agree`, only at the addresses of the kernel and the branch: they are below 2^47 - 4096; the page table maps them for execution and the bytes of
   `m` are still there; nobody writes or remaps them during the call. For all pages: none is writable that is not so in `m`, and two
   addresses with one physical byte have one in `m` too (nobody maps the program file again, shared and writable).
3. Buffer, inputs and stack are mapped with the usual permissions, and no other thread or device changes them during the call.
4. The AVX-512 state is switched on, if the code uses vectors. There is no CPU test in the code: the needed features are a hypothesis.

Assumed about the caller: `Ready`, that is, its compiler put the arguments where System V wants them. The CPU model is trusted.
## The hypotheses can be met (`Installed/Witness.lean`)
An executable of 726 bytes is built in Lean with the bytes of `compile scaleK` (words `3 * x + c` into a buffer), a caller with `call` and one with `jmp`.
The kernel of Lean runs the checker on it (`accepted`). On a machine whose data page is mapped twice, with the input read through the second address,
`Apart` is false (`not_apart`), and `call_witness` and `jmp_witness` get 20, 8, 2 in the buffer. There is no such witness for `compileFast` or for
the `_total` theorems; their extra hypotheses are those of `compileFast_correct` and `compile_total`.
## Tests
| | |
|---|---|
| build of the package after `lower` | 26 s, one module at a time |
| `test/Axioms.lean` | propext, Classical.choice, Quot.sound |
| `leanchecker`, 3 modules | exit 0 |
| `audit-spec --tight` | 54 specs, 0 trivial, 0 vacuous |
| `test/link.sh DIR`: `sum_u64` (`compileFast`) and `scale_u32` (`compile`) linked by clang and lld with libc, PIE and not, run here | 2 programs, 1204 cases each, 0 failures |
| the same, `test/tamper.py`: each kernel byte with 3 changes, each branch byte with all 255 | 14808 programs, all refused but the 8 below, 0 wrong answers |
## What this uses of `image` (on its head dcbc12fd; listed by a program from the compiled modules, only small helpers left out)
- In statements: `check`, `Report` (`view`, `addr`, `sites`), `View.machine`, `Machine.x86_64`, `Loaded`, `Memory` (`byte`, `w`, `x`, `phys`), `Installed`, `Reaches`, `signed`.
- In proofs of `Call.lean`: `check_sound`; `Installed.bytes`, `.perms`, `.alone`, `.calls`; `Reaches` taken apart by position (4 fields); `branch` unfolded; `check_ok`
  taken apart by position, and `quiet_pos`. The last four are not on the list of names and shapes that stay: a change there needs a small repair here.
- In `Witness.lean`: also `view`, `view_loads`, `goodLoad` (by position), `Seg`, `View`, `Quiet`, `Shows`, `byteAt`, `Object.file`, and `check` run by the kernel on a fixed file.
  `loaded_exists` is not used. The tests use the output of `image object` and `image check`.
## What this needs and `image` does not give
1. `0 < code.size`: not in `check_sound` or `Installed`, so it is taken from `check_ok` and `quiet_pos`. A field of `Installed` would do.
2. `call` or `jmp` as in the caller's object. The checker accepts one bit that turns one into the other (the 8 programs above). The theorems stay true, since `isCall`
   reads the final file, but then `Ready` would not hold. If the repair refuses these, `test/tamper.py` must expect 0 accepted, and perhaps another message.
3. That control gets to `site`, at the start of an instruction, with the arguments in place, and goes on well at `site + 5`. RIP = `site` and `Ready` are hypotheses. With a
   66 prefix before e8 the CPU starts one byte earlier, so the theorem would say nothing. Comparing the calling function closes the gap in the file, not the hypothesis.
4. Addresses below 2^47 - 4096 (`Loaded.fits` says 2^64), and all of `Agree`: `Loaded` is about the memory after the start, not about the page table during the call.
5. That the program named in PT_INTERP is the usual dynamic linker: part of the trust in `Loaded`.
Not needed here: read permission on code (only `x` and not `w` are used), `.dynsym`, AArch64 alignment.
