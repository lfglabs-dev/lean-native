# What a build with `--runtime-bitcode` assumes that a build without it does not

No theorem of the repository speaks about `libleanrt.a`, mimalloc, the linker or ThinLTO. So these premises are in **no** theorem, and no theorem became stronger or
weaker. That is not the same as "nothing more is assumed": each of the sentences below must be true for a program built with the option to do what it does without it.

The laws of `docs/runtime-laws.md` are premises about the C functions that a module calls. Their statements did not change. With the option they are assumed of other
machine code: of two objects that we compiled, inlined into their callers. Their theorems therefore depend on P1 to P5 when one applies them to such a program.

## P1. The texts are Lean's source

*Statement.* `mimalloc.ii` (SHA-256 `c91479f8…d4d840`) and `object.ii` (`4158ec9f…79842c`) are what the preprocessor makes of `src/runtime/mimalloc.cpp` and `object.cpp` of Lean 4.37.1
(`6be762c4`) and of mimalloc 3.4.5 (`acf2fdd3`) with the macros and the header declarations of Lean's release build for ARM64 Linux.

*Why not derived.* Lean's release holds no source digest for its objects, and its headers come from nix packages that we did not use. Ours come from Ubuntu's `libc6-dev` 2.27, `linux-libc-dev` 4.15,
`libgmp-dev` 6.3.0 and from lean-llvm 23.1.3.

*Evidence.* `scripts/runtime_bitcode.py`, run from fresh downloads, gives the two digests. Compiled with Lean's flags, the texts give the same instructions as the release for 527 of 527 functions of
`mimalloc.cpp.o` and 243 of 268 of `object.cpp.o`. In the other 25 registers, order or a few instructions differ; the cause was not found. The symbols are equal: 497 of 497 and 424 of 424.
x86-64: 524 of 524 and 263 of 268; not run, and not enabled.

## P2. clang compiles the two texts rightly with our flags

*Statement.* The machine code and the bitcode that the toolchain's clang 23.1.3 makes of the texts with `compileFlags` have the meaning of the C++ text. Without the option the same is assumed of the compile in Lean's release.

*Why not derived.* There is no semantics of C++ or of LLVM's optimizer here. `compileFlags` is not Lean's list: it adds `-fno-strict-aliasing` and the two flags of fat LTO.

*Evidence.* `-fno-strict-aliasing` only takes assumptions away from the optimizer. The object's digest is pinned, so each user gets the object that was tested.

## P3. The optimizer may see both sides of these calls

*Statement.* The allocator, the object runtime, `stock.o` and `lnir.o` together have no undefined behaviour that did no harm only because an object border hid it, and LLD's ThinLTO keeps the meaning of their union.

*Why not derived.* It is about all of mimalloc, all of `object.cpp` and LLVM. In Lean's release these calls are opaque to the optimizer. This is the largest of the premises. Known points at the border:

- *Types.* The allocator keeps its free list in the bytes of freed objects. With type rules a store into a new object can be moved over the allocator's store into the same bytes; a small test showed it. Hence `-fno-strict-aliasing`.
- *`malloc` attribute.* `lean.h` and mimalloc mark allocation functions so. LLVM may then assume that the result points to memory that nothing else reaches, while inside the allocator the same bytes are the free list. Without the option the callers
  see the attribute too, but never the allocator's own accesses next to it.
- *Exceptions.* `object.cpp` throws for object tags that cannot occur (`lean_unreachable`); `-fno-exceptions` is not used. But `stock.o` and the shims are C, where clang marks calls of the runtime as calls that do not
  throw. Without the option the throw is hidden from the optimizer behind the border of the object. With it the optimizer sees throw and call together and may assume that this does not happen. So no exception of the runtime may reach C code.
- *Target features.* On ARM64 the linker gets `-mattr=+v8a,+outline-atomics`, so that it inlines into functions of `lnir.o`, which name no features. Those are then compiled with the two features that
  all C code of the program has: every ARM64 processor has the first, the second calls a helper that asks the processor.

*Evidence.* The tests in `RESULT.md`: the repository's runtime, tail-call and ownership tests with the objects forced into every static link, programs with threads and tasks, and the answers of all measured programs at nine orders of their functions.
Tests of some programs do not prove it for others.

## P4. Threads

*Statement.* mimalloc's use of atomics for memory freed by another thread, and the task manager's use of locks and atomics, are right under the C++ memory model itself, not only in the machine code of Lean's release.
The thread-local variables of the allocator exist once for each thread in the whole program.

*Why not derived.* The repository has no model of C++ atomics, and its theorems about threads (`LeanNative/Proofs/Par`) assume the allocator.

*Evidence.* One copy: the link trace shows each object once and neither member, and LLD refuses two strong definitions. `RuntimeBitcodeTests` runs memory freed on other threads in both directions with a bound on growth,
shared objects, chained tasks and big numbers in tasks. ThreadSanitizer was not run.

## P5. The driver links what was tested

*Statement.* `LeanNative/Driver/RuntimeBitcode.lean` uses an object only when its SHA-256 is the pinned one, for a library with the pinned SHA-256, and a linked program has both objects and neither member.

*Why not derived.* It is `IO` code that runs `sha256sum`, clang and LLD; it was not proved. It has no `unsafe`, `partial`, `extern` or `axiom`, so the lint does not list it by itself.

*Evidence.* `RuntimeBitcodeTests` has a case for each row of point 5 of `DESIGN.md`, and mutants of the real text that the symbol comparison must refuse. The comparison is of names and kinds: it does not see a wrong body. The digests do.

## Not assumed

No new C, assembly or LLVM text, axiom, `extern` or foreign call in Lean code. No change for a build without the option: its link gets the same arguments as before.
