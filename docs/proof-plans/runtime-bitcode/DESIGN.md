# Lean's allocator and object runtime as bitcode: design

Lean 4.37.1 (`6be762c4`), base `c6db9bd0`, option `build-exe --runtime-bitcode`, off by default. Evidence is from this repository, the
release archives for ARM64 and x86-64, or a run on the ARM64 machine of this task. Results are in `RESULT.md`.

## 1. Sources, compiler, place

| Text | From | SHA-256 | License |
|---|---|---|---|
| `src/runtime/object.cpp` | `leanprover/lean4` tag v4.37.1 | `7a0bb593…cf40e` | Apache-2.0 |
| `src/runtime/mimalloc.cpp` | same | `8abc4dd6…9f92d` | Apache-2.0 |
| mimalloc, all of `static.c` | `microsoft/mimalloc` tag v3.4.5 (`acf2fdd3`), the tag in Lean's `CMakeLists.txt` | git commit | MIT |

Both checkouts are unmodified (`git status` is empty), and Lean's build applies no patch to mimalloc (`FetchContent` with the tag alone).

**What a user has.** README asks for Lean, `clang` >= 16, `binutils` and Python. The Lean toolchain brings its own clang 23.1.3 that can
compile C++ (`--driver-mode=g++`), but no C++ standard library headers, no C library headers and no `gmp.h`. So the `.cpp` files cannot be compiled
on a user's machine without more packages. **Preprocessed** texts can: they need no header, and contain no path of a machine.

| Way | For | Against |
|---|---|---|
| compiled when the package is installed | once | `lake build` would need C++ and GMP headers, or the texts anyway |
| objects as a release asset | no compile | the repository has no release assets or provenance for them; binaries must be trusted as such |
| **texts, compiled at first use, cached (chosen)** | the user's own clang; result has a pinned digest | 6.4 MB of text (0.5 MB as `xz`) must reach the user |

`scripts/runtime_bitcode.py` makes the texts from the pinned sources, compiles them, compares them with the release and prints the pins. The texts also
hold declarations and inline functions of libc++ (Apache-2.0 with LLVM exception), glibc 2.27 (LGPL-2.1+), GMP (LGPL-3+ or GPL-2+) and Linux
(GPL-2.0 with syscall note); preprocessing drops the notices, so they must be shipped beside the texts. This is no legal review.
The prototype does **not** commit the texts; it looks for them in `bitcode/<target>/` under the runtime search directories of `lean_native_rt.c`.

**Cache policy.** GOVERNANCE.md and TRUSTED.md have no rule about binaries or caches. CI switches the remote caches off
(`TURBO_LEAN_REMOTE_CACHE: ""`, `LAKE_ARTIFACT_CACHE: "false"`). `ArtifactCache` allows a local cache whose hits are checked again.
The objects go to that same local folder (`resolveCacheDir`), are never uploaded, and each hit is checked against the pin in the compiler,
not against a digest beside the file. With `LEAN_NATIVE_CACHE_DISABLE=1` they are compiled for each build. Nothing in the policy changes.

## 2. Flags

Lean's `CMakeLists.txt`: `-std=c++20 -O3 -DNDEBUG -DLEAN_USE_GMP -DLEAN_MULTI_THREAD -DLEAN_EXPORTING -ffp-contract=off -fPIC -ftls-model=local-exec`, for mimalloc
also `-DMI_SHARED_LIB -DMI_SHARED_LIB_EXPORT -DMI_MAX_ALIGN_SIZE=8 -DMI_SECURE=0`. The preprocessor flags are fixed in the text. **Check:** with these and `-fPIE`
the toolchain's clang gives the shipped `mimalloc.cpp.o`: 527 of 527 functions and all data are identical on ARM64, 524 of 524 functions on x86-64. Of `object.cpp.o` 243 of 268
functions are identical on ARM64 and 263 on x86-64; the others differ in registers, order or a few instructions. I did not find the cause.

| Point | Lean's release | Here |
|---|---|---|
| assertions, `NDEBUG`, `MI_SECURE`, `MI_DEBUG` | off | same, fixed in the text |
| C++ exceptions | on | on |
| thread-local model | local-exec | same |
| position independent | member matches `-fPIE`; where the flag comes from was not found | `-fPIE` |
| page size (ARM64: 16 KiB here) | asked at start, `sysconf(_SC_PAGESIZE)` | same |
| `LEAN_USE_GMP` | on | on. The experiment's `leanrt.sh` leaves it out: then `mpz` has another layout than in the other members, and two symbols are missing |
| **type-based aliasing** | on | **off**, `-fno-strict-aliasing` |
| **target features at the link (ARM64)** | none for `lnir.o` | `-mattr=+v8a,+outline-atomics`, only on a link with the bitcode |

The last two are deliberate. LLVM inlines a function only into callers with all its target features; clang gives these two to C code, the functions of `lnir.o` name none. Without the flag the linker
inlined the allocator into **no** native function, and the option gained nothing; a test reads the linker's remarks. Aliasing: in the release the allocator and the code that writes object headers are in different objects. Optimized together, type rules let LLVM
move a header's store over the allocator's store to its free list; a small test showed such a move. The repository compiles its own shims without type rules for the same reason (`runtimeBitcodeArgs`).

## 3. What is trusted more

1. The two members no longer come from Lean's release but from **our** compile of texts that **we** preprocessed, with headers of Ubuntu 18.04 and 24.04 and lean-llvm in place of Lean's nix packages.
2. clang's optimizer now sees allocator, runtime and program as **one** unit. Undefined behaviour in the runtime, or a wrong assumption at a call, was limited by the border of the object; now it can change the program.
3. The driver module that holds the pins and decides what is linked.

The exact premises are in `PREMISES.md`; no theorem of the repository speaks about them. **TRUSTED.md would have to change** in two places (full text in `TRUSTED-PROPOSAL.md`): the paragraph on the static link, which says that `leanc`
chooses what is linked and names `libleanrt` (with mimalloc), is **not true** for a build with the option; and the entry of `BuildExe.lean` must name the new module. **Entries:** five stay five, no sixth is needed. **Files in the count:** one more,
`LeanNative/Driver/RuntimeBitcode.lean`, among those "named without an entry", and one more row "without a size here" for the 6.4 MB of text. The lint does not see `.ii` files, so it would not
report the texts if they were committed; the row must be written by hand. A new line of TRUSTED.md needs the quorum of GOVERNANCE.md. This change makes none.

## 4. One heap, one copy of each global

- **Only on the static link** (`leanc`, `receipt.staticRuntime`) with the toolchain's clang and ThinLTO with `stock.o`. `libleanshared.so` has a heap of its own, so a program that links it never gets the bitcode.
- **Link order.** Our two objects stand before `-lleanrt`. A linker takes an archive member only for a symbol that is still undefined, and ours define everything that the two members define, so neither is taken.
- **Symbol sets compared, automatically:** names and kinds from `nm` of our machine code against the members in the user's `libleanrt.a`, each time an object is compiled, and in the script. Both sides are pinned by digest, so a cache hit needs no second comparison.
- **Duplicates.** If a member came in all the same, LLD refuses two strong definitions. Independently each link is traced (`--trace`): both objects must be in it, neither member may be. Otherwise the program is linked again as today.
- **Others that could bring a copy:** no other library of the toolchain that `leanc` links defines `mi_malloc`, `mi_free` or `lean_mark_mt` (`libmimalloc_paranoid.a` does and is not linked). `build-exe` links no C file or object of the user; `@[extern]` names are resolved in the toolchain's libraries.
- **Stock C** calls the same functions; `lean.h` inlines only the call to `lean_alloc_small_object_core`. **Threads and tasks:** task manager and thread-local heap are in these two texts, so there is one of each. **`--from-olean`** has no LTO by default and keeps today's link; with `--lto=thin` the rules above hold.

## 5. What fails safely

Every case but the damaged cache gives one line on stderr, the reason in the receipt (`runtime_bitcode`), and today's link with today's bytes and policy digest.

| Case | Noticed by |
|---|---|
| other Lean build, other target | no pin for this commit and target. Only ARM64 Linux has one; x86-64 was compared but not run |
| other `libleanrt.a` | its digest |
| other LLVM version | the objects' digests: another compiler gives other bytes |
| text missing; text damaged | no such file; its digest. Checked before clang reads it |
| cached object damaged | its digest; it is made again |
| clang or the link fails | exit code; the second link without bitcode reports the program's own errors |
