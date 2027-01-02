# Proposal for the text of `TRUSTED.md`

Only a proposal: this branch does not change the text of `TRUSTED.md`. `lean-native lint --fix` wrote one number there, the line count of `BuildExe.lean`.
New lines need the quorum of `docs/GOVERNANCE.md`, and the prototype should not be merged before they are decided, because with the option on
one sentence of today's text is false.

## 1. The false sentence

"Trusted by every Lean program and native build" says: "On the static link `leanc` chooses what is linked: … `libleanrt` (with mimalloc) …". With `--runtime-bitcode` the driver chooses two objects and
puts them in front of the library. Proposed, after the sentence that ends with "`libpthread_nonshared.a`.":

> With `build-exe --runtime-bitcode` (off by default, ARM64 Linux) two members of `libleanrt`, `mimalloc.cpp.o` and `object.cpp.o`, are not linked. The driver links two objects in their place that the toolchain's `clang` made from
> preprocessed text of the same sources, and the linker optimizes them together with the program. Trusted then: that the texts are Lean's `runtime/mimalloc.cpp` with mimalloc 3.4.5 and `runtime/object.cpp`, with the macros and header
> declarations of Lean's release; that clang compiles them rightly, without type-based aliasing, which Lean's release uses; that allocator, runtime, stock C and native code together have no undefined behaviour that only the border of an object made
> harmless; and that the linker's optimizer keeps their meaning when it sees them together. `LeanNative/Driver/RuntimeBitcode.lean` holds the SHA-256 of the texts, of the objects and of the library that they belong to, and links as without the option when one of them
> is another. No theorem speaks about any of this.

## 2. The entry of the driver

In the entry "Constant reads, project FFI calls, toolchain modules and their second compile", under **Does:**

> With `--runtime-bitcode` the link step is `RuntimeBitcode.linkWith` (`LeanNative/Driver/RuntimeBitcode.lean`): it checks the digests, compares the symbols of a new object with the member of `libleanrt.a`, gives the linker on ARM64 the
> target features of C code for functions that name none (`-mattr=+v8a,+outline-atomics`), reads the linker's trace, and links again as without the option when something is not right.

Under **Trusted:**

> - `RuntimeBitcode` links only objects with a pinned digest. `sha256sum`, `nm` and the linker's `--trace` say what is there.

Under **Not tested:**

> - `--runtime-bitcode` under ThreadSanitizer or AddressSanitizer, on x86-64, and on a processor or kernel other than the one of `docs/proof-plans/runtime-bitcode/RESULT.md`.

## 3. Sizes

- Entries: five, as today. `max_trusted_file_entries` stays 6.
- `verification/continuity/TRUSTED_SIZE.md`: naming `RuntimeBitcode.lean` adds one file to "Named in `TRUSTED.md` without an entry", with all its lines. `trusted_size.py --write` then counts it.
- One row by hand under "Trusted without a size here": the two texts (2,402,564 and 3,991,914 bytes), wherever they are kept. No lint sees a `.ii` file.

## 4. What the user decides

1. Whether the texts come into the repository (0.5 MB as `xz`), a release asset, or are made by each user with `scripts/runtime_bitcode.py` (five downloads and a checkout of Lean).
   They hold parts of headers under LGPL, GPL with the syscall note and the LLVM exception; whether and with which notices they may be shipped is a legal question that was not answered here.
2. Whether the premises P1 to P5 in `PREMISES.md` are acceptable for an option, and whether for the default.
3. The text above.
