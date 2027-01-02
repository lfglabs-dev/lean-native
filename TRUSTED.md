# Trusted code

Everything `lean-native` trusts and does not prove in the pure Lean kernel is listed here.
A property of a compiled binary or optimization certificate is only as strong as this list.
Add an entry in the same change that adds trusted code.

Each entry names its files with their exact line counts, which `lean-native lint --fix` writes and
`lean-native lint` checks (rules `trusted-listed` and `trusted-size`), followed by:

- **Does:** what the code does.
- **Trusted:** what a reader takes on trust beyond the Lean 4 kernel.
- **Not tested:** remaining gaps.

`lean-native lint` also enforces `no-sorry` (`0 sorry`, `0 admit`, `0 sorryAx`), `no-forbidden-tcb`
(`0 native_decide`, `0 +native`, `0 ofReduceBool`, `0 ofReduceNat`, `0 trustCompiler`), `twins`
(zero replacement twin declarations or comments retaining replaced code), and `layering`
(executable Core `LeanNative` modules never import proofs, tests, or opt-in GPU/embedded targets).

**Which files are trusted.** One question decides: if this file were wrong, could a build give a program that
computes something else than its Lean source, without a theorem or an independent check that notices? These rules
go with it:

- A test by example is no such check. Another trusted file is one only if the line that checks is known.
- A theorem is such a check also if it assumes laws about the C file. The laws are then trusted with the C file.
- A definition that only stands between two theorems is not trusted: what one says about it the other one uses. A
  definition at the end of the chain is: what LLVM code means, how it is written, what a term of Lean means.
- A program that runs out of stack or memory and is stopped does not count as computing something else. One that ends
  early as if it were finished, leaves out an effect or gives another exit code does.
- That Lean compiles this compiler as its source says is trusted for all files alike.

An entry is a duty, not a file. Five files have a line with their count above "Not trusted"; the other files that
carry a part of a duty are named where it is described. In all these are 46 files of this repository, the C file among
them. 39 of them matter without any option but `--backend`, which chooses the route (`lnir` if it is not given). The
other 7 matter only with `--simd`, `--cpu` or `--dataflow-workers`. `TRUSTED_SIZE.md` in `verification/continuity`
lists them with their lines. `report.py` there fails if the compiler has a module that is neither named above "Not
trusted" nor in its own list of modules that are not trusted, with a reason for each. It reads the imports at the top of
each file that git tracks, starting at `LeanNative/Driver/Main.lean`, and refuses an import that it cannot read. It does
not look into the packages that it knows by the first part of a name (Lean's own and lean-sys), nor at what Lake builds
besides, and whether a reason is true, only a reader can tell. Three modules of the package lean-sys are also part of the compiler, because
`LeanNative/IR/Types.lean` imports `LeanSys.Par`; no code of the compiler uses what they define.

## Trusted by every Lean program and native build

The Lean 4 (`v4.37.1`) kernel, elaborator, LCNF compiler frontend, and runtime (`lean.h`,
`libleanshared` with `libLake_shared`, or the static link of the toolchain's `leanc`),
`clang` / LLVM (`llc`, `lld`, `objcopy`, `nm`), the operating system, and the host CPU hardware.
LLVM guarantees that a recursive cycle of `musttail` calls does not cause unbounded stack growth; that a self call in tail position takes
constant stack rests on this. `lowerDeclToFn_musttail` proves which calls carry the word. Our semantics (`LLVMAst.Eval`) has no stack and
treats the mark as computationally inert, so no theorem speaks about stack use. LLVM also requires that both sides have the same prototype
and ABI attributes (`isSelfTail` checks it, and `selfTail_attrs` proves that the attributes stay equal for a function whose name does not start with `llvm.`; LLVM need not report a violation),
and that the callee uses no stack slot of its caller; the code of the lowering has no `alloca` (`lowerDeclToFn_no_alloca`), and a slot of
an inlined runtime C function is dead when that function returns (C semantics, not proved). LLVM 18's RISC-V backend can reject a surviving
`musttail` call when arguments are passed on the stack, as observed at `-O0` with nine `i64` arguments on `riscv64` and five on `riscv32`.
Optimization may eliminate the call before instruction selection.
A program built with `--cpu` runs correctly only on a CPU of that level: glibc 2.37 or newer refuses to
start it on a lower x86-64 level (2.33 to 2.36 may overlook missing BMI1 and BMI2); elsewhere it can end with an illegal instruction.
`LeanNative/Driver/CpuLevel.lean` makes the flags for `--cpu`. Trusted: `-ffp-contract=off` goes with every level but the default `x86-64`, which passes no flag; without it
clang may compute `a * b + c` with one rounding instead of two, and the level and the features that it passes on are those
that clang resolved. `CpuLevelTests` and CI build programs at each level of the machine at hand; other processors are not tested.
On the static link `leanc` chooses what is linked: the toolchain's start-up objects, `libleancpp`,
`libLean`, `libStd`, `libInit`, `libleanrt` (with mimalloc), `libLake`, `libLeanExport`, `libcadical`,
`libc++`, `libc++abi`, `libunwind`, `libgmp`, `libuv`, `libssl`, `libcrypto`, the clang builtins, and
the glibc stubs with `libc_nonshared.a` and `libpthread_nonshared.a`. The link runs without the
caller's environment, except `TMPDIR`, `LEAN_STACK_SIZE_KB` and `MIMALLOC_ARENA_RESERVE`; the compile
steps inherit it, as does a link with a `clang` from outside the toolchain or on macOS.

## Native C runtime shim

### `lean.h` ABI forwarding shim and Stage C1 scalar pool

`runtime/lean_native_rt.c`, 577 lines

- **Does:** Exports 168 non-inline C symbols (`lean_native_rt_*`) in 1-to-1 bijection with
  `LeanNative/Backend/RuntimeAbi.lean` forwarding `static inline` helpers from Lean 4's `<lean/lean.h>`
  (scalar boxing/unboxing, reference-count `lean_inc`/`lean_dec`, tagged-scalar-safe exclusivity probe
  `lean_native_rt_is_exclusive_obj`, constructor allocation, Perceus in-place conditional slot reuse
  `lean_native_rt_reuse_or_alloc_ctor`, `uint8`/`uint16`/`uint32`/`uint64` field getters/setters,
  closures, shallow cell deletion `lean_native_rt_del_object`, array linearity propagation
  `lean_native_rt_array_propagate_mark`, and `Nat`/`Int`/`String`/`Array`/`ByteArray`/`ST.Ref`/`IO`
  primitives) so `LLVMAst`
  modules emitted by `LeanNative.Backend.LLVMLower` link cleanly against Lean's runtime ABI. It
  declares the prototypes of 12 `libleanshared` exports that `lean.h` does not declare
  (`lean_byte_array_copy_slice`, `lean_get_stdin`/`stdout`/`stderr`, `lean_io_getenv`, `lean_io_rename`,
  `lean_io_mono_ms_now`/`nanos_now`, `lean_st_ref_ptr_eq`, `lean_string_to_utf8`,
  `lean_string_validate_utf8`, `lean_string_from_utf8_unchecked`). `BuildExe` compiles
  `runtime/lean_native_rt.c` to bitcode. `BuildExe.compileWithRuntime` links the bitcode with the
  generated module into `lnir.o` (clang's `-mlink-bitcode-file` for the module,
  `-mlink-builtin-bitcode` for the shims). The C file is compiled with `-fno-strict-aliasing`: an
  aligned load of the shims then sees an earlier store to the same bytes, also when the C types
  differ. The test `RuntimeBytesTests` shows it.
- **Trusted:**
  - Each `lean_native_rt_*` C function forwards its `<lean/lean.h>` primitive unchanged, so
    ownership is the primitive's own (the `b_lean_obj_arg` / `lean_obj_arg` / `lean_obj_res`
    spellings are documentation macros for `lean_object *`), and matches the closed signature table
    in `LeanNative/Backend/RuntimeAbi.lean` (checked in CI by `scripts/check_runtime_abi_sync.py`).
    The Wave 1 shims' slot types were read from each `@[extern]` declaration's impure signature in
    the 4.37 toolchain, the same signature `LCNFIngest` lowers the call site from.
  - The proved loop pass `RangeSpec` states what it needs from these primitives as `RangeShimSpec`
    (`NatCountdownSpec` and its narrower `NatShimSpec` remain in the proof library as standalone material,
    retired from `defaultPasses`): `box`, `unbox`, `Nat` arithmetic
    and comparison with arguments and result below 2^63, conversions between words and `Nat`s below 2^63
    (nothing is assumed about a word of 2^63 or more, for which the C code allocates), and sizes: an array
    has at most 2^61 - 1 elements, a byte array or string at most 2^63 - 1 bytes (the allocator gives no
    larger object on the supported 64-bit systems). It assumes the scalar test for objects only (small and
    big `Nat`s, pointers): it reads the lowest bit, so for a word or `box(0)` as unit nothing is assumed.
    `ObjExt`: a C function outside the module that is called with objects where its signature has them
    returns an object where the signature has one, and stores only objects in object fields. That the C
    code meets them is trusted here, not proved.
    The theorem about the whole pipeline (`PipelineUp.optimizeModule_refinesUp`) assumes five more laws, also
    not proved for the C code. Two are about the C functions that the module calls, on entry or after the first
    two stages: a call depends only on live cells (`ExtDeadOn`), and the result does not depend on the addresses
    of the objects (`ExtRenameOn`). The third is about every C function: if each word among the arguments and in
    the object fields of the heap is within the width of its type, so is each word that the call returns or
    leaves in an object field (`ExtNorm`; it says nothing about scalar fields). `ExtDeadOn` is false for functions
    that look at addresses, and `ExtRenameOn` for `lean_native_rt_unbox` and `_unbox_uint32` on a pointer;
    `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md` names these functions. Read literally, both laws are also false
    for `lean_native_rt_get_stdin`, `_get_stdout` and `_get_stderr`: they return the address of an object that the Lean
    runtime holds, and the laws also speak of heaps in which that object has another address. So the theorem
    does not apply as stated to a module that calls one of the three both on entry and after the first two
    stages, as a program with `IO.println` in it normally does. No wrong output from this is known; that such a
    module is compiled correctly is trusted here. `optimizeModule_refinesUpFrom` covers such a module if the two
    laws hold for all renamings that keep the objects held before the start; that the C code meets these laws is
    trusted here. The fourth is about the setters
    `lean_native_rt_ctor_set_uint8`, `_uint16`, `_uint32` and `_uint64`: a store at an aligned offset of a
    fresh object takes a word of exactly the type of the field, changes that one field only and returns unit
    (`SetterSpec`). The fifth is about the eleven array shims `lean_native_rt_mk_empty_array_with_capacity`,
    `_mk_array`, `_array_push`, `_array_fget`, `_array_fget_borrowed`, `_array_uget`, `_array_uget_borrowed`,
    `_array_fset`, `_array_uset`, `_array_size` and `_array_get_size` (`ArrayShimSpec`, used by
    `UnboxScalarArray` and `BitpackArray` and bypassed via `arrayRep_eq_of_idle` when neither stage changes
    the module): allocation creates a fresh exclusive array of tagged immediate scalars, `array_push` on an
    exclusive all-immediate array appends in place or reallocates freeing the old cell, `fget`/`uget` read
    an immediate slot and `array_size`/`array_get_size` report `usize` or tagged length below 2^63 without
    changing the heap, `array_fset` on any valid array yields an exclusive array whose target slot holds the
    written immediate while preserving array length and all non-target slots (`fsetPost`, including shared or
    persistent copy-on-write arrays and mixed pointer+immediate arrays) and on an exclusive array overwrites a
    verified immediate slot in place (`fsetReplaceImm`), and
    `array_uset` on an exclusive all-immediate array overwrites an in-bounds `usize` slot in place.
    A build runs the stage `UnpackLoops` before that pipeline (`UnpackLoopsPass.optimizeAll_refinesUp`). For a module
    that this stage changes, the theorem assumes one more law, and it assumes `ExtDeadOn` and `ExtRenameOn` also for
    `lean_native_rt_ctor_set`. The law is `ObjSetterSpec`: on a live constructor object (tag below 244) with one
    reference and at most 255 fields, `lean_native_rt_ctor_set` with an index in range stores the object in that
    field, changes no count and nothing else, and returns unit. It holds also for a pointer to an object that is gone
    or to the object itself. `RuntimeLawTests` tests it; it is not proved for the C code. For a module that the stage
    leaves as it is, nothing is added.
  - The 12 `libleanshared` prototypes match the declarations `EmitC` emits for the same functions
    (world tokens erased).
  - `lean_native_rt_is_exclusive_obj` checks `!lean_is_scalar(a0) && lean_is_exclusive(a0)` before
    reading `m_rc`, matching `OmniEval`'s `evalPrimOp .isShared` and `evalGuard .isUniqueObj` on
    both heap pointers and tagged scalar immediates.
  - `clang -O2 -DNDEBUG` lowers `runtime/lean_native_rt.c` faithfully to the LLVM IR whose core
    `box`/`unbox`, `box_uint32`/`unbox_uint32`, `is_scalar`, `is_exclusive_obj` (tagged scalar and
    heap `m_rc` branches), and `ctor_get_uint64`/`ctor_set_uint64` bodies are proved in
    `RuntimeShimLLVMProofs`. `ParsedObjRuntime` models the 8-byte `HeapMemS` header (unconstrained
    `m_cs_sz`), fresh allocation and single-threaded RC fast path. Heap stays L2: C forwarders
    delegate to the linked Lean runtime; linked allocation, shallow cell deletion
    `lean_del_object` (field `del` of `ShimAgreeOn`: where `heapDelShallow` has a result, that is for a
    tagged scalar, which stays, and for a live cell of any kind and count that is not marked persistent,
    which is freed without decrementing its fields; the C frees every object that is no tagged scalar and tests
    none of this), and recursive `lean_dec` / `lean_dec_ref` remain trusted.
- **Not tested:** Concurrent multi-threaded `m_rc < 0` (`MT`) atomic reference-count transitions
  inside `OmniEval`, which models single-threaded positive reference counts (`rc ≥ 1`).

**Scalar pool (same runtime file).**

`ln_pool_sumsq` is a separate hybrid project entry, outside the 168 lean.h
forwarders. Trust its 17 UInt64 arguments (n, W and 15 padded interior cuts),
its unsigned square/add loop and ordered slot reduction at L1 only. Trust POSIX
`pthread_create`/`pthread_join`, the OS online CPU count and scheduler, and C11
atomics: one CAS reserves the team including the caller, each worker publishes
its own result with release, and the caller acquires after joining. A failed
join aborts because stack ownership cannot safely be recovered. An unavailable
team, including nested entry, returns zero for inline sequential replay.

Workers receive only C stack slots, never `lean_object*`, shared mutable heap
objects or borrowed `ByteArray` slices. Future buffer support requires parent
`lean_inc_ref` before dispatch, strictly read-only `const` views, no worker RC
and parent `lean_dec_ref` only after all joins. No shared RC proof is assumed.

**Equal-work pool (same runtime file).**

`ln_pool_eqwork` is a second separate hybrid project entry, again outside the 168
lean.h forwarders. Trust its 17 `UInt64` arguments (n, W and 15 padded interior
cuts), the `__attribute__((noinline, used))` SplitMix64 chunk kernel
`ln_eqwork_chunk` with its `#pragma clang loop vectorize(disable)` loop, and the
ordered slot reduction at L1 only. Trust the same POSIX
`pthread_create`/`pthread_join`, OS online CPU count and C11 atomics assumptions as
`ln_pool_sumsq`: one CAS on `ln_eqwork_active` reserves the team including the
caller, each worker publishes its own slot with release, and the caller acquires
after joining. The `W = 1` arm runs that same kernel inline with no team, so both
measured arms execute one compiled loop. `ln_eqwork_status` is thread-local
(`_Thread_local`, `thread_local` under C++) and is written only by the calling
thread (`ln_pool_eqwork` and `ln_eqwork_refuse`), never by a worker; every
success path sets it to 0 explicitly, a refusal publishes its reason code on the
caller's thread and returns the sentinel 0, and it is read back by
`ln_pool_eqwork_status(uint64_t ignored)`, whose argument the C entry discards.
A nested refusal on a worker thread therefore cannot overwrite the outer
caller's code. No worker receives a `lean_object*`, a shared mutable heap object
or a borrowed buffer, so the future-buffer precondition above is still not
exercised.

**Threads started by generated code.** On x86-64 Linux with glibc, `build-exe` may emit calls to
POSIX `pthread_create` and `pthread_join` for a loop whose parallel form is proved equal to the
sequential one. The linked calls, `abort` included, resolve at run time to the implementations in
the glibc of the host, with the System V C calling convention; no symbol of the program, generated
or linked, replaces them. Trusted, beyond the entries above:

- (1) *Start.* The effective default attributes at every creation specify `PTHREAD_CREATE_JOINABLE`,
  and no other code in the process changes that. Called in an initialized process with valid,
  aligned, writable storage for the thread id, a null attribute pointer and a function of type `ptr
  (ptr)`: if `pthread_create` returns 0, that function runs exactly once on the given pointer, in a
  joinable thread. If it returns another value, the function never runs, and of the storage
  described by the heap model only the thread id word may have changed (`errno` and libc's own state
  may change too).
- (2) *Join.* The starter is the sole joiner. It reads the thread id word, unchanged since that
  successful creation, passes it to `pthread_join` together with a live, aligned, writable result
  slot, and uses it for nothing else. With normal worker termination, no cancellation, detach or
  join cycle, and progress, `pthread_join` returns 0 after the function has returned and stores the
  pointer it returned. Generated code tests for another value (such as `ESRCH`, `EINVAL`, `EDEADLK`)
  and then calls `abort`, followed by `unreachable`; that case is outside the claim of equality.
- (3) *Order.* What the caller did before a successful `pthread_create` happens before the function
  starts, and the end of the thread happens before the successful `pthread_join` returns.
- (4) *Result word.* On x86-64 System V LP64 Linux with glibc, with integral 64-bit LLVM pointers in
  address space zero and a 64-bit `pthread_t`, the generated wrapper carries every defined `i64`
  unchanged through `inttoptr`, the pointer return, the storage by `pthread_join` and an aligned
  `i64` load. The pointer is never dereferenced and carries no attribute about its validity.
- (5) *Isolation.* The model evaluates each worker on its own. That the machine gives the same
  result when workers and caller overlap in time is not proved; it is trusted under these
  conditions, whose generated-code obligations the final checker must establish for every accepted
  program; noninterference by other agents is an environmental assumption. A worker writes only its
  own stack. It reads only the words of its `args`, an object without pointer fields, and its own
  stack; additional reads are confined to live immutable storage whose initialization happens before
  the worker starts. Each successful start has its own live, correctly sized and aligned `args` and
  cell until its join completes, and their bytes do not overlap. Between start and join only the two
  pthread operations and the generated join sequence access the cell, and nobody writes `args`. Of
  the modeled heap, writes attributable to `pthread_create`, successful or not, are confined to its
  thread-id word, and writes attributable to `pthread_join` to its result word. Neither operation
  invalidates other modeled storage. No other agent accesses the protected storage in conflict with
  these conditions.
- (6) *Environment.* Nothing cancels or detaches the caller or these threads. A signal handler that
  interrupts them returns and leaves their storage alone; no asynchronous transfer of control, and
  no child of a `fork`, continues the sequence in generated code. The available stack covers thread
  start-up, wrapper, worker and the runtime's own needs. The system lets started threads finish.

Not covered: other targets, and workers that allocate, count references, write shared memory or call
the runtime.

These files make that code, only with `--dataflow-workers`. The last check of the module, `threadsOk`, has a theorem;
what it does not see is trusted here. `StockCodegenWorkerTests` builds programs with the option in CI and compares their
output with stock's; `verification/par-threads` and `verification/par-bytes` are run by hand.

- `LeanNative/Backend/ParLower.lean` lowers the module with the worker and turns the thread operations into calls of
  three fixed functions. Trusted: it leaves every other function of the module as the lowering made it. `threadsOk`
  compares the parallel function, its sequential form, the worker and the three fixed functions with fresh ones. Of
  the others it checks only which names they use, and the form and the types of each call of the parallel function.
- `LeanNative/Driver/ParHeads.lean` gives the library loops from which a sum is written back, each as a term for the
  kernel and as a value for the proof. Trusted: the two are the same (`both%`). The proof takes this from how they are made.
- `LeanNative/Driver/ParStack.lean` reads the finished program with `objdump` and bounds the stack of a worker.
  Trusted: the bound, for an overrun need not end in a clean stop. It assumes that `objdump` shows what runs and that
  the code writes no lower than the red zone allows; it sees a breach only at `rsp` plus a constant. It does not count
  signal handlers.
- `LeanNative/Driver/Par.lean` and `LeanNative/Driver/ParRecognise.lean` choose the function, call the checks above
  and look at the symbols of the linked program. Trusted: that all of this is asked. The code of the chosen function may
  call only functions without effects (`quiet`), but this is not asked about a function that `markPar` recognises by its
  definition alone. Both files matter without the option too, see "Replacement
  gate".

## Compiler CLI driver

### Initializer execution for frontend elaboration

- **Does:** `LeanNative/Driver/BuildExe.lean` (listed below with its line count) calls
  `unsafe Lean.enableInitializersExecution` at three places, each directly before the step that needs
  it: `withElaboratedFile` before it elaborates a user's `.lean` file, with `BuildExe.elaborateFile` or
  `SourceRewrite.elaborate`, and `withImportedOlean` before `LCNFIngest.importCompiled` and `toolchainOnly` before
  `Lean.importModules`. Each import that
  Lean starts clears the flag when it ends. All commands of the CLI reach the frontend, and an import
  that loads extensions, only through these three. `KernelRoute.writeTable` and the replacement gate's
  `accept` import with `loadExts := false`, which runs no initializer.
- **Trusted:** `Lean.enableInitializersExecution` is Lean 4's standard driver hook enabling builtin
  parser/elaborator initializers when hosting the frontend inside a standalone CLI binary. `BuildExe.elaborateFile`
  runs `Lean.Language.Lean.process`, reports and takes the last environment, like the part of `Lean.Elab.runFrontend` that
  is used for a file without output files, but without the log of the code quality linter; it keeps the environment after the imports, too.
  Pure compilation passes (`LCNFIngest`, `InlineCases`, `CopyForward`, `UnboxScalarTuple`,
  `PerceusReuse`, `WordPeephole`, `UnboxScalarArray`, `BitpackArray`, `RangeSpec`, `LLVMLower`, `VeIRValidator`,
  `FastCheck`, `Lint`) do not use `unsafe` or `partial`.
- **Not tested:** Elaborating untrusted third-party metaprograms that execute arbitrary `IO` inside
  `initialize` blocks during compilation.

### Constant reads, project FFI calls, toolchain modules and their second compile

`LeanNative/IR/LCNFIngest.lean`, 1425 lines\
`LeanNative/Driver/BuildExe.lean`, 1556 lines

- **Does:** A call to a nullary non-extern constant becomes a call to `__lnir_const_<sym>`, and
  `BuildExe.constReadWrappers` appends `LEAN_EXPORT <cType> __lnir_const_<sym>(void) { return <expr>; }`
  to `stock.c` for each constant a native declaration reads. An `@[extern]` declared outside the
  toolchain is called directly by its C name. A module belongs to the toolchain if its resolved
  `.olean` lies under `<sysroot>/lib/lean`, decided by `LeanNative/IR/ToolchainOrigin.lean`; its name
  plays no part. The same test exempts toolchain modules from the library symbol collision check.
  The `driver_main.c` of `--backend=lnir` runs the initializer of `Init` and none of the program's module. So that backend refuses a
  module that imports any other module than the toolchain's `Init`, or loads one that is not the toolchain's with it
  (`BuildExe.refuseImports`), that has an entry in Lean's tables
  of `[init]` and `[builtin_init]` (`BuildExe.refuseStartup`; not if the file is a `module` and the entry is marked `meta`), or that has a constant with Lean code that stock's C code would
  compute at start-up. Of those, only boxed values that the compiler makes for a closed term are left out without a refusal, and
  only if no native code reads them. `LCNFIngest.isCompilerConst` tells closed terms and these values from the program's constants.
  An `unsafe` declaration is not lowered, with one closed exception (`LCNFIngest.loopTemplates`):
  the specialized `_at_` copies that the compiler makes of eight loop helpers of the toolchain —
  `repeatM.erased` (of `Init.While`),
  `Array.foldlMUnsafe.fold`, `Array.foldrMUnsafe.fold`, `Array.forIn'Unsafe.loop`, `Array.mapMUnsafe.map`
  and `Array.anyMUnsafe.any` (of `Init.Data.Array.Basic`), and `ByteArray.forInUnsafe.loop` and
  `ByteArray.foldlMUnsafe.fold` (of `Init.Data.ByteArray.Basic`) — where they are code of a safe definition
  (the pure `Array`/`ByteArray` functions reach their helpers through the toolchain's own `@[implemented_by]`
  bridges, whose semantic equivalence to the safe specifications is part of the trusted toolchain above).
  `BuildExe.whileCopies` compiles that safe definition again in the fresh environment described below, after the
  definitions, theorems and types of the file that it uses, and accepts the copies that it reaches only if stock's
  normalized LCNF code is identical and each copy stands at a position where the fresh compile made a copy or a part
  of the same `LoopTemplate` identity (`loopTemplateOfCopy?`). Everything
  else that the definition uses must come from a module of the toolchain and from no other. A definition of the file under
  a name that the toolchain has, too, is refused: a `module` file does not see the private names of `Init` and can
  declare them itself. So is a type whose `casesOn` is not the one that Lean makes for it, and a constant for which
  the table that Lean's compiler reads holds something else than the kernel's. For each template `LCNFIngest.loopRefusal?`
  asks for its expected toolchain module (`Init.While`, `Init.Data.Array.Basic` or `Init.Data.ByteArray.Basic`) in the
  toolchain, for the exact template code this compiler was built with (`expected_*_loop_code`), and for no
  `implemented_by`, `extern` or `csimp` redirection on the template itself. It refuses every unspecialized template
  and every copy that comes from a compiled `.olean` module, also of the program itself, or from a definition without a
  safe origin. The compiler's table must hold each piece of code under that code's own name,
  once, and where a lookup finds it: otherwise ingestion stops the build, because the check looks code up by its name
  and ingestion takes all that the table lists.
  The code of the copy is then read and checked like any other. The proofs speak about runs that end; for a loop that does not end they say nothing.
  A declaration that Lean marks safe can hold code of an `unsafe` definition: a specialized copy, or a definition
  into which `implemented_by` or `csimp` brings it. `LCNFIngest.policyDecls`, which ingest and its validator share,
  refuses each definition from which an `unsafe` definition of the program or of a library can be reached along these
  steps: the constants that a non-theorem definition's body names, `implemented_by`, `init`, a
  `partial`-marked definition `f._unsafe_rec` beside `f` and the definition that such a name stands for, the constructors
  of a type, and every constant whose type is an equation `f = g`, whether `csimp` is in force or not. It does not ask
  whether the compiler really moves the code. Types and proofs inside a definition's body count too, so it also
  refuses definitions that hold no such code. It refuses every definition in three cases: an equation for a function
  of the toolchain, or a definition under a name that the compiler gives to its own parts, leads to `unsafe` code; no
  one environment shows all code of the libraries; or the program or a library has a constant `f._unsafe_rec` of which
  `LCNFIngest.isForgedRec` holds. When none of the three holds, and no
  definition of the program or of a library is `unsafe` or itself leads by one of those steps to an `unsafe` definition
  of the toolchain, nothing is refused. If anything is refused, then so is each definition under a name that the compiler gives to its own
  parts, and a part that the compiler made is accepted only if accepted code calls it and the definition whose name it
  bears is not refused, or if it is the `_boxed` part of an accepted function and calls no other function. The
  check does not follow the steps into a definition of the toolchain. `unsafe` code of the toolchain that a definition
  reaches only through other definitions of the toolchain is therefore accepted, as far as Lean's own marks allow: a
  copy that the compiler made of a safe definition of the toolchain can hold such code and be compiled natively. A
  definition of the program or of a library that itself leads by one of those steps to an `unsafe` definition of the
  toolchain is refused.
  Before this, `IngestValidate.refuseTakenName` stops the build on a constant outside the toolchain that the compiler can
  take for another: one of which `isForgedRec` holds, or one with a name that the compiler gives to a part of an existing
  constant or knows from another module (`LCNFIngest.UserCode.rivals`), if the two are of one package or some file outside the
  toolchain can mean both by that name (`LCNFIngest.UserCode.clash`). A name that a library of another package hides from a
  file is therefore ignored there, unless code or an `implemented_by` that the file can see names it. A proof passes this test
  by names, however it is declared, and counts as a constant without parts, unless it is `extern` or `export`; for
  `isForgedRec` see below. The build also stops if the code of a library cannot be read.
  The check goes by names; it does not establish what Lean generated. `isForgedRec` accepts a `partial`-marked `f._unsafe_rec`
  only beside an `f` of the same module and type that is neither `unsafe` nor marked `partial`. If that type is a proposition,
  any body passes: both are proofs, and Lean's compiler erases these. For any other type it relies on a record: if
  `Lean.Elab.Structural.eqnInfoExt`, `Lean.Elab.WF.eqnInfoExt` or `Lean.Elab.PartialFixpoint.eqnInfoExt` has an entry for `f`,
  the body must be the one in the entry, up to proofs. A metaprogram that changes this entry or the compiler's own tables
  passes. Lean keeps an entry also for an `opaque` `f` that is recursive by itself. Beside an `opaque` `f` without an entry any
  body passes that names no other `partial`-marked definition than an `_unsafe_rec`.
  `BuildExe.withImportedOlean` also invokes `unsafe Lean.enableInitializersExecution` before
  `LCNFIngest.importCompiled` when hydrating impure LCNF from pre-elaborated `.olean` artifacts
  (`--from-olean` / `LEAN_NATIVE_USE_PREBUILT_OLEAN=1`): this imports the program's module with all that it holds itself and,
  if it is a `module`, without what its libraries hide. And
  `BuildExe.toolchainOnly` does so before it imports the toolchain's modules alone, to compile a
  definition again with the toolchain's own passes: for dataflow and the replacement gate below
  (`stockCandidates`), and for the eight toolchain loop templates (`whileCopies`). There is no second import for a
  source file that `BuildExe.elaborateFile` elaborated, that is no `module` and whose imports, with all that these import, were loaded
  from the toolchain's library: then this is the environment that the file itself had after its imports and before its first command, without the store of
  `Lean.Meta.realizeConst`, which the later environments of the file share.
- **Trusted:**
  - Lean's compiler puts code into a definition only along the steps that `policyDecls` follows. This was read off the
    sources of the pinned toolchain, and nothing proves it. What can deceive the check: a compiler pass of the program or
    of a library, a metaprogram that changes the compiler's own records (its code for a declaration, its `csimp` table),
    a library file that does not come from Lean, and another version of Lean with a new step or with new names for
    compiled parts (`isMadeName` lists them). The check is about code that is compiled into native functions. A native
    function can still call stock C that holds `unsafe` code, through an `extern` name for example.
  - `<expr>` is the expression `EmitC.emitLeanFunReference` emits for the constant: the
    `const lean_object*` of a simple ground value, `lean_<ty>_once(&sym, &sym_once, _init_sym)` for a
    closed term, and the global `sym` (set by the module initializer) otherwise.
  - A folded constant is not read: `ConstFold.foldDecls` puts a literal in its place. The theorems
    `fold_sound` and `ingest_sound_folded` are about a source program whose oracle is `srcExt`: for a folded
    constant it runs the LCNF body that Lean's compiler keeps. That stock's C reads the value of this body is
    a condition of the theorems and not proved. It rests on Lean's compiler, which is trusted above: `EmitC`
    computes a closed term that the compiler extracted from that body, by `_init_sym` at the first read.
    Two tests together therefore choose what is computed. `ConstFold.foldable` admits such closed terms, none
    with an `extern`, `init`, `export` or `implemented_by` attribute, and imported functions of `Int*` and
    `ISize` for which `EmitC` calls the function of `lean.h` with the same name. Of these functions
    `ConstFold.scalarFap` computes `ofNat`, `neg`, `add`, `sub` and `mul`, and no other. A constant that the
    source declares or imports is read as described above.
  - A project FFI function's C signature is its impure signature with erased and world parameters
    dropped, as in the call `EmitC` emits.
  - `resolveLeanSysroot` (`LEAN_SYSROOT` unless empty, else `lean --print-prefix`, else this version's
    directory under `ELAN_HOME`, `~/.elan` or two fixed directories of our machines), `Lean.findOLean`
    and `realPath` find the toolchain directory and the `.olean` that was imported, and nobody else
    writes in that directory. If the test fails, the module counts as user code, and the program is
    linked with the shared library.
  - The second compile of a candidate, in a fresh environment with the toolchain's modules and
    default options, gives the code stock Lean gives for that definition when no module of the user's
    interferes. Its comparison with the code stock C is printed from leaves out what `EmitC` does not
    print: names of variables, names of the helpers (numbered by first use), level parameters and the
    inline mark. It also leaves out the order of the parameters of a join point, which the compiler takes from
    a hash table: both sides list them by first use, at the join point and at each jump. For the eight toolchain loop
    templates (`whileCopies`) the
    definition may use others of the file; they are compiled there first, with their marks for inlining and
    specialization, with any `SourceRewrite` equation and temporary `_takes` export mark installed in that file,
    and definitions that have no code of their own, such as `match` functions, are unfolded. The
    only other mark set there is Lean's `markSparseCasesOn`, for the function that Lean makes for a match with a case
    for all other constructors: the compiler reads the cases from its type and ignores its value. It is set if
    `Lean.Meta.mkSparseCasesOn`, run there, makes the same universe parameters, type and value. A marked function that
    Lean's table of such functions does not have, such as the eliminator of one constructor, is compiled there from its
    value, without the mark. The comparison
    includes the attributes `EmitC` reads for each of these functions and for each toolchain function they call,
    except the export name of the candidate itself.
  - With ThinLTO an object holds machine code and bitcode, both from one run of `clang`. The symbol checks read
    the machine code and LLD links the bitcode: both name the same symbols.
- **Not tested:** Executing project FFI calls (`lean-sys`, `lean-ui`): `build-exe` does not link
  project C libraries, so those calls are exercised only by the coverage census.

The same duty, from the source to the program, is carried by these files. Unless a line says something else, they are
tested by programs whose output is compared with that of stock Lean, which is no proof for other programs.

- `LeanNative/Driver/Main.lean` reads the command line and chooses the route. Trusted: that the checks of the chosen
  route run and that options that exclude each other are refused. Not tested: most pairs of options.
- `LeanNative/Driver/BackendMode.lean` reads `--backend`. Trusted: that the route is the one that was asked for, for each route
  rests on other files of this list.
- `LeanNative/IR/IngestValidate.lean` reads the code of each function a second time and drops a function whose ingested
  form differs. Trusted: the tables that it shares with `LCNFIngest` (types, primitives, names, callees), for which it is no
  second opinion; and the refusal of two functions with one symbol (`exportSymbolCollision?`, not for `lake-llvm`, and
  `toolchainSymbolCollision?`), which it alone makes before the link.
- `LeanNative/IR/ConstFold.lean` folds constants as described above. Trusted: `foldable` and `localImpureDecls`, which
  choose the constants; no theorem is about them, and the validator reads the same folded code.
- `LeanNative/IR/Types.lean` holds the types and the targets. Trusted: the width of each scalar type, and the triple and the
  data layout of each target; the host is taken for the target. Not tested: the targets that CI does not run.
- `LeanNative/Backend/LLVMLower.lean` turns a module into LLVM code. Theorems such as `pipeline_emit_llvm_rt_from` cover the
  functions that meet their premises. Trusted: the lowering of all others. A build does not ask which ones these are.
- `LeanNative/Backend/LLVMAst/Syntax.lean` and `LeanNative/Backend/TargetIR.lean` hold the LLVM code as data, and sizes,
  alignments, offsets and memory. Trusted: that these numbers are those of LLVM for our targets.
- `LeanNative/Backend/LLVMAst/Eval.lean` says what LLVM code means. The theorems about emitted LLVM code end here.
  Trusted: that LLVM means the same. `verification/lean-mlir-bridge` proves for arithmetic, comparison, conversion and
  choice of integers that another model of LLVM (`opencompl/lean-mlir`) agrees; CI compares only the copies of our
  files and the pinned version, and does not build that proof. Not compared with it: floating point, vectors, calls
  and branches.
- `LeanNative/Backend/LLVMAst/PP.lean` writes the LLVM text. `ppModule_roundtrip` shows that our own parser reads the
  same module back if it is `WellFormed`, and the build compares the two itself. Trusted: that LLVM reads it as we do. clang refuses a text with wrong syntax, but not one with
  another meaning.
- `LeanNative/Backend/ExtAttrs.lean` marks narrow unsigned arguments and results `zeroext` where the C calling convention
  of the target extends them. Trusted: the table of targets (`extendsNarrowArgs`). Our semantics does not see these marks.
- `LeanNative/Backend/SimdFnLower.lean` and `LeanNative/Backend/SimdLower.lean`, only with `--simd`, replace the loops of a
  function that they recognise by vector code. Trusted: that this code computes the same. Theorems cover some instruction
  sequences and example functions, not every function that is replaced; for the counting of bits
  (`swarPopcount64VecInstrs`) only one example. They compare the loop with the forms in
  `LeanNative/Transform/SimdLoopSpecialize.lean`. Trusted: that each form is the loop that the vector code stands for.
  `Wave8SimdSelectTests` and `Wave12LoopSimdTests` test the choice and the vector code of loops that they write down
  themselves. CI builds no program with the option.

### Rewrites of definitions

`LeanNative/Driver/Silent.lean`, 673 lines

- **Does:** `build-exe --backend=hybrid` may give later code a function `f._fused` for the program's function `f`;
  `--no-rewrites` turns this off. Lean's kernel checks `f = f._fused`, with no axiom besides
  `propext`, `Classical.choice` and `Quot.sound`. `Silent` decides what the equation does not say: whether anybody can see
  that a function is called at another time, or not at all. It follows the definitions that the function can run, and in
  the toolchain also `implemented_by` and `csimp`, to C functions of the toolchain on numbers, strings and arrays. All of
  `f` has to pass, not only what the rewrite moves. `Silent` also reads what Lean's compiler made of `f` and `f._fused`. To a
  caller both have to look the same: they use the same parameters, borrow the same ones, and Lean knows the same about the values
  that they return, for by these it drops and moves work in a caller. `f` may not read anything that takes work and that Lean
  computes once for the program, but for constants of the source that hold no function and that `f._fused` reads too; a range is no work here, however long. And `f._fused` may not call anything more
  often, on the longest or the shortest way through the code or in all branches together, where a call in a loop counts as 1000.
  Functions that call each other, or themselves through a loop of the library, count as one step each. And no two calls in one function
  that Lean's compiler makes and that can have code of `f._fused` (`isMade`) may be able to run the same function of the program, for `f` could have shared it
  (`twice?`). A call of a stored function counts as any, and a constant that can hold a function as a call of it. Of the library only the
  calls in that code itself are compared, and neither C functions nor the reversal with which
  the loops of `List.map` and `List.filter` end, for `wanted` takes no source that names one of these loops.
  A table (`BucketTable`) starts and becomes a list with two functions that no source can name (`Silent.ofTable`). They are not counted, for
  together they stand for the loop over the buckets; what a bucket starts with is counted. On the shortest way this loop has no round by the
  count, but a table has 128 buckets or more, so there the functions of the library are not compared if there is a table. `Array.set` counts
  as a small step, although it copies an array that is shared.
  The two are `started` and `listed` in `LeanNative/Driver/BucketLaws.lean`.
  A walk (`TreeWalk`), a paired divisor fold (`LeanNative/Driver/DivisorFold.lean`), a Kadane segment scan (`LeanNative/Driver/SegmentScan.lean`), a dyadic parity butterfly (`LeanNative/Driver/ParityButterfly.lean`), a Slicing-by-8 GF(2) byte fold (`LeanNative/Driver/LinearBitFold.lean`), a fixed-size vector scalarization (`LeanNative/Driver/VectorScalarize.lean`), a sorted threshold binary search (`LeanNative/Driver/SortedSearch.lean`), or a unit-stride transposed matrix multiplication (`LeanNative/Driver/MatrixTranspose.lean`) is not compared inside of `f._fused`. For the checks above, each loop that it replaces is a function of its own in
  `f._fused` (`Mode.apart`). A walk is compared with this function alone (`Silent.longer?`), where no other call that goes away can hide one: for each constructor
  of the tree alone, by the name of each called function, also the small ones, on the longest way and in all branches together. In both, what the
  function of a round gets is a variable, so Lean cannot leave out a step in one of them only. If Lean makes a copy of this function for a function or an instance that it gets, the two are
  compared with that one too. At a node the walk may start 10 loops of `Nat.fold` for the data, each with one comparison and one subtraction per round, and make 10 values
  per round. Its calls of the old function on a node without subterms count for one node. The installed walk gets the same variables, with only the functions and instances in their place, and Lean makes no
  copy of it for certain arguments (`nospecialize`). How a constructor falls apart into fields is decided with all of them as variables.
  A paired divisor fold tests at most `sqrt n` candidates (zero rounds when `n = 0`) using `Nat.fold` over a fixed-width / `Nat`/`Int` primitive scalar step (`onlyFixedScalarOps`, refusing loops, `*.pow`, `O(m)` container/string comparisons, custom runtime `Decidable`/`BEq` decision procedures, pre-loop partial-application work, non-scalar `let` or curried beta-redex arguments, arbitrary-precision `Nat`/`Int` products, and divisor-dependent `Nat`/`Int` additive or `max`/`min` weights referencing unbounded external `Nat`/`Int` inputs, while divisor-independent `"count"` updates apply the identical step without divisor-order dependence), and a Kadane segment scan restricts its element projection and matched scalar operands/guards/bounds/initial states to fixed-width / `Nat`/`Int` primitive scalar steps (`onlyFixedScalarOps` / `onlyFixedToolchainOps`) before definitional equality checks, evaluating the element projection at most once per index on `Int` and width-bounded `Int64` scans, and on checked `Int64` scans (`n > 3`) once in `absSumFitsI64` plus once in Kadane (or the original quadratic scan on overflow; for `n ≤ 3` it runs the original scan directly). A dyadic parity butterfly, Slicing-by-8 GF(2) byte fold (`n ≥ 4096`, where `8n ≥ 32,768 > 16,384` dynamic-polynomial table-setup bit steps, falling back to bytewise `slowFold32` for `n < 4096`), fixed-size `Vector α K` (`1 ≤ K ≤ 16`, `C ≤ 24` unrolled constant rounds, `≤ 1024` scalar updates via `VectorLaws.slet`, binding every non-trivial element produced by `#v[…]`, `Vector.set`, and `Vector.zipWith` once at its definition site so only SSA variables or verified closed literals are substituted into downstream scalar/loop reads, binding non-trivial helper arguments once via `let` and unfolding only fixed-cost scalar helpers in scalar positions, requiring complete `Vector` elimination on scalar-returning functions, and running whole-function `Silent.moreWork?` when `vector-scalarize` is the sole algorithmic rule while relying on `Mode.apart` loop isolation when combined with other algorithmic rules) scalarization, proof-guided sorted threshold binary search, and unit-stride transposed matrix multiplication likewise restrict their matched scalar steps, capacities, bounds, and canonical global toolchain typeclass instances via sequential `onlyFixedScalarOps` / `isCanonicalToolchainInst` guards before definitional equality checks; for `MatrixTranspose`, `scrubMatched` / `scrubGetBang` exempt only the two verified inner-product array reads `A[i * K + k]!` and `B[k * N + j]!` (only when `GetElem?` and `Inhabited` are syntactically identical to the global default `synthInstance` in an empty local context and `Silent`-clean) from `Silent.still?`'s `Array.get!Internal` check because `fastInBoundsMatMul` runs only under `4 ≤ M ∧ 4 ≤ K ∧ 4 ≤ N ∧ M * K ≤ A.size ∧ K * N ≤ B.size` (where both indices are strictly in bounds and tiny or `K < 4` outer-product shapes stay on `slowMatMul`) and falls back verbatim to the original loop expression at the identical control-flow point (`Silent.sameApart`) otherwise; `SourceRewrite.define?` also checks `Silent.still?` on the rewritten body itself.
  And `f`, compiled once more with each such loop as a function of its own, has to do the same
  as before (`Silent.sameApart`): the same steps between the same tests of the same values, in all functions that Lean's compiler makes for it (`Silent.shapeOf`). Else Lean uses something at the loop that it
  cannot know in the extracted loop, and may leave out work, or do it in one branch only.
- **Trusted:**
  - Lean's compiler applies a `csimp` theorem as it is stated, which Lean needs for its own library too.
  - A C function for which `isPureC` holds has no effect, does not panic and ends, but for memory that runs out (read from the calls in the runtime library of Lean 4.37.1). So does the toolchain's code under a
    definition that Lean accepts without `partial_fixpoint`, and under the `implemented_by` functions that `step` follows.
  - A value of a type for which `isData` holds runs no code of its own.
  - The code of a function of the program is that of its definition. So `wanted` (`LeanNative/Driver/SourceRewrite.lean`) takes
    only sources that import nothing but `Init` and `Std`, have none of its words anywhere, such as `implemented_by`,
    `csimp`, `extern`, `macro`, `dbg`, `unsafe`, `markLinear`, `Ptr`, `Exclusive`, `ShareCommon` and `initialize`, that say `inline` in attributes only, whose attributes are all in `plainAttributes`, that name no command with `#` but `plainCommands`, for others list the environment, and that set no option but `plainOptions`, for others change the compiled code or show it (`trace.Compiler`). All
    others go to `BuildExe.elaborateFile`.
  - A program sees only through these words which values are one object in memory, or how many were made (`withPtrEq`, `withPtrAddr`,
    `withIsExclusive`, `ptrEq` of references, `ShareCommon`, heartbeats): `f._fused` can return one object where `f` returns two that are equal. The
    other functions of `Init` and `Std` 4.37.1 that reach such an operation run the same code of the program either way
    (`mapMono` and the caches of `bv_decide`; a search through their definitions).
  - Lean 4.37.1 lets a function with `@[export]` take all its arguments. `takes` in the same file sets this mark while it compiles an
    identity `f._takes`, and removes it again, so that `f._fused` takes an array that `f` took.
  - The compiled code that Lean stores for a function shows which parameters its callers have to compute (`getMonoDecl?`), and
    which it borrows, what it returns, what it calls, and what is a constant that is computed once (`impureExt`, `getFunctionSummary?`). `define?` refuses a function that
    Lean copies into its callers or their loops: by an attribute, or because an instance goes in or out.
  - `define?` and `elaborate` in the same file install a theorem only after these checks, and otherwise elaborate the source as
    `Lean.Elab.runFrontend` does. `LeanNative/Driver/FoldFusion.lean` hands every function and value that it moves to `Silent`,
    `LeanNative/Driver/BucketTable.lean`, `LeanNative/Driver/TreeWalk.lean`, `LeanNative/Driver/DivisorFold.lean`, `LeanNative/Driver/SegmentScan.lean`, `LeanNative/Driver/ParityButterfly.lean`, `LeanNative/Driver/LinearBitFold.lean`, `LeanNative/Driver/VectorScalarize.lean`, `LeanNative/Driver/SortedSearch.lean` and `LeanNative/Driver/MatrixTranspose.lean` all code of the loops that they replace. All keep work that is done once before a loop out
    of it. If Lean's compiler moves it into the loop, `Silent.repeated` and `Silent.shallowest` refuse
    `f._fused`: what a loop that Lean made of it calls with nothing that changes from round to round, `f` has to call as well, and not in fewer loops of the library.
    Beside a table it has to be one loop more, because the loop over the buckets is gone. A test that could decide without the
    key gets no table (`compares`), for the table computes the key of each element. Nor does one that Lean leaves out: `f` is compiled once
    more with a name for the key, and has to call it in both loops (`inBothLoops`).
  - `started` and `listed` do what `Silent` takes them for: one loop over the buckets that calls only the function that it gets, and
    one conversion to a list.
  - `LeanNative/Driver/Carried.lean` writes the definitions and theorems of these rules into the program's environment, where the
    kernel checks them again, and compiles `f._fused` and the other new functions. Trusted: a name that it finds there already is the same
    definition, and each new function keeps the marks `noinline` and `nospecialize`, without which Lean could make other code of it in a caller.
- **Not tested:** Running out of memory or stack, which the new definition does at other sizes. The count of the calls is no proof of
  the cost: it does not know how often a loop runs or how much work an argument makes.

### Replacement gate

`LeanNative/Driver/ReplaceGate.lean`, 1020 lines

- **Does:** `build-exe --backend=hybrid` may replace a user's function `f` by a proved kernel `lower f k`;
  `--no-kernel` turns this off. `build-exe` looks for `k` and a proof, and `kernel-install`, a second
  process, decides. The file holds the checks:
  - `accept`: the theorem `f = K.denote k`. It copies the `.olean` files that a table names into a private
    directory, compares their digests with the table's, and reads only those copies. It reads compacted
    `.olean` regions and their extension entries with `unsafe` casts, rebuilds the constants and has Lean's
    kernel check them again. It refuses any other form of statement, any axiom besides `propext`,
    `Classical.choice` and `Quot.sound`, and attributes that give `f` or what it reaches other code. It
    returns the `k` it decoded and the C names that the modules claim.
  - `acceptEquation homes`: the same checks for a theorem `f = s`. `s` must be a definition of a module in
    `homes`, and everything it depends on must be in `homes` or in the gate's base: `Init`, `Std` and
    `LeanNative.Transform.Replace.Kernel`. It returns the name `s`. The check `verification/gate-equation`
    and the program `x86-entry` of `verification/machine-code/x86-64/entry` call it; no command of the compiler
    does.
  - `loudCall?`: the compiled code of `f` reaches only functions in the list `quiet`. `followsStock`: that
    code is what the toolchain alone makes of the definition. Both run in `build-exe`. `x86-entry` calls them
    too, and gives `loudCall?` a second list, for functions on arrays; `build-exe` gives none.
  - `programRefusal`, with `nameRefusal`: `f` has parameters, one declaration in the module, one definition
    in stock's C text and a symbol that nothing else claims, and nothing takes its address.
  - `closedRefusal`, after the optimizer: the declaration `f` is `lower f k` (`exactEq`), its address is not
    taken (`callsOnly`), and the declared types agree from each binding to each use (`callsWithWords`,
    `wordCalls`), so that each call of `f` passes one `i64` for each parameter. That covers jumps, returns,
    and arguments and results of every call; a call of a function whose signature is not known
    (`outsideSig?`) is refused. A scalar read from an object counts with the type that the read names; the
    check does not compare it with the type that was stored.
  - `textRefusal`: the LLVM text is the one made of that module, and only calls `f` (`onlyCalled`).
- **Trusted:** One assumption: the replacement is right. If it is not, the program can give wrong results
  without any error, and no later check compares the kernel with `f`. No theorem is about these checks,
  except that `Replace.every_call_words` and `Replace.installed_program` show what `callsWithWords` gives in
  the semantics of `LNIR0`. They assume that a function outside the module, the runtime among them, returns a
  word of its scalar type in `externSigs` or `runtimeSig?` when it is called with words of the scalar types
  there, and that code outside the module that enters one of its functions passes words of the scalar types
  of the parameters. They assume and show nothing about the type of an object. In the semantics a stored
  `usize` or `i1` can be read only at its own type, and an `i1` only where an `i1` is stored. Such a read at another
  type has no result, so they say nothing about a run with it; the compiled code reads a `usize` and an `i64`
  alike and would pass the 64 stored bits on. Other reads, also of a `usize`, give the stored bytes if enough follow.
  Taken on trust in this file:
  - What `accept` accepts is a theorem of Lean's kernel about the function in the hashed file, and the
    attributes it reads name every C symbol that a module claims.
  - A caller of `acceptEquation` chooses `homes`, puts digests that it knows for these modules into the table,
    and decides whether `s` is what its replacement computes. `Replace.every_call_words` and
    `Replace.installed_program` say nothing about such a replacement.
  - No function in `quiet` has an effect that Lean's equality does not see, and the refusals above are
    enough for the calls in the module, in stock's C text and in closures to reach the kernel.
  - Lean's kernel and runtime and `/usr/bin/sha256sum` are right, and nobody else writes in the gate's
    private directory.

  Outside this file, each with its reason:
  - The handover (`LeanNative/Driver/KernelRoute.lean`, `attempt` and `install`, which also call the checks):
    `build-exe` gives `kernel-install` the module it ingested, its fallbacks and stock's C text, and they are
    those of the program in the hashed `.olean`. `kernel-install` does not authenticate them and nothing
    compares them, so a valid proof about one artifact (the hashed `.olean`) authorizes a replacement in
    another (the program handed over). The receipt of a replacement says so. The process that hands over has
    run the program's elaboration code.
  - The entry into the module: stock's C code, initializers, the entry point and closures give each scalar
    parameter of a function a word of its declared type. A closure enters by the boxed form (`_boxed`), which
    must unbox each argument at that type before it calls the function. To reach the right symbol is not
    enough. The theorems take this as a premise (`args`), and no check compares it with the code that enters.
  - `find` (`LeanNative/Driver/KernelOffer.lean`) offers only what `loudCall?` and `followsStock` let pass:
    they need the environment of the elaboration, which `kernel-install` does not have. It offers nothing for a program
    with actions that run before `main` (`hasStartup` in `LeanNative/IR/LCNFIngest.lean`); nothing asks this again.
  - `K.decode` (`LeanNative/Transform/Replace/Decode.lean`), compiled, computes the function its theorem is
    about. `install` and `callsOnly` (`LeanNative/Transform/Replace/Install.lean`), compiled, are those of
    the theorem `install_ok`. They stay beside the definitions that the proofs import. `callsOnly` finds the addresses that
    are taken with `takenAddrs` and `cWords` (`LeanNative/Transform/ParCheck.lean`); no theorem says that these find all.
  - The digests of the toolchain's modules and of `Kernel.olean`, taken when this compiler was built
    (`LeanNative/Driver/KernelBase.lean`), are those of an honest Lean 4.37.1. That file is data, made by
    the build.
  - `reachedCalls`, `stockCandidates` and `extractExportedDefSym?` in `LeanNative/Driver/BuildExe.lean` (the
    entry above), `addFresh` in `LeanNative/Driver/ParRecognise.lean` and `mangleDeclName` in
    `LeanNative/IR/LCNFIngest.lean` do what their names say: code that the ordinary or the parallel build uses as
    well. `exactEq` is not trusted: `Decl.exactEq_sound` proves that it holds only for equal declarations.
  - The passes after `install`, `assembleModule` and LLVM keep the meaning of the program, as in every build.
- **Not tested:** CI does not run the attack suite of `accept`, which takes longer than ten minutes. A change
  of the gate needs a run by hand. An elaborator of the user's that attacks the process it runs in, and with
  it the handover.

## Not trusted

`benchmarks/ordinary/programs.c`, 1235 lines

C counterparts of the programs in `benchmarks/ordinary/programs`, compiled only
by `benchmarks/ordinary/bench.py` as standalone executables. They are measured
data: nothing links them into the compiler or into a user's program, and no
proof relies on them. Only the reported timings and answer comparisons depend on
them.

`LeanNative/Tests/Wave1CoverageTests.lean`, 194 lines

Regression test for extern ingestion. It declares real `@[extern c inline "…"]`, `@[extern "…"]` and
`@[extern inline "…"]` probes and asserts at elaboration time that `calleeInfo?` rejects the `c`-backend
`inline` and `adhoc` entries core's `EmitC` cannot mirror, while `standard`, `opaque` and `none` still
lower. No probe is called at runtime. Only `LeanNativeTests` imports it; neither the compiler nor any
kernel proof does.
Not tested: an `@[extern]` (adhoc) declaration in a C-compiled module, which core's own `EmitC` refuses to
emit (`failed to emit extern application`); the adhoc entry is installed on a real declaration with
`Lean.externAttr.setParam` and the environment is restored afterwards.

`LeanNative/Tests/AxiomConeTests.lean`, 265 lines

Rejection test for the axiom audit. It declares a local `axiom coneProbeAxiom` and asserts at elaboration
time that `auditCone` rejects a theorem reaching it through an instance and an auxiliary definition, and an
inductive reaching it through its constructor list. A smoke test also checks that the walk reaches it from
the inductive's recursor; this does not isolate the `recInfo.all` edge, because the recursor's type already
names the inductive. The axiom is not in `pureKernelTheorems`, and no shipped or registered declaration
depends on it. Only `LeanNativeTests` imports the file; `LeanNative` and `LeanNativeProofs` do not.

`benchmarks/G10Pool.lean`, 114 lines

Standalone WL-PAR-SUMSQ pool benchmark fixture compiled by `benchmarks/g10_pool_scaling.py`
through `lean-native build-exe --backend=hybrid`. Declares `@[extern "ln_pool_sumsq"]` to
invoke the Stage C1 bounded pthread pool in `runtime/lean_native_rt.c` and uses `partial`
for its CLI shot loop. Neither the compiler nor any kernel proof imports or relies on this
fixture; outputs are checked against an independent Python digest oracle.

`benchmarks/G10EqWork.lean`, 158 lines

Standalone WL-PAR-MIXSUM equal-work pool benchmark fixture compiled by
`benchmarks/g10_eqwork_scaling.py` through `lean-native build-exe --backend=hybrid`.
Declares `@[extern "ln_pool_eqwork"]` and `@[extern "ln_pool_eqwork_status"]` to
invoke the Stage C2 equal-work pool in `runtime/lean_native_rt.c`, and uses `partial`
for its CLI shot loop. The status extern passes one `UInt64` argument that the
C entry declares and discards, so the call site cannot be constant-folded.
The CLI takes exactly `<mode> <n> <workers> <shots>` and refuses a missing,
malformed, zero or oversized argument instead of defaulting it.
Neither the compiler nor any kernel proof imports or relies on this fixture; its
digests are checked against an independent Python oracle and against its own
pure-Lean `ref` fold.

`benchmarks/g10_progressive.c`, 117 lines

Standalone OpenMP benchmark compiled by `benchmarks/g10_progressive_bench.py`.
Only the measurements rely on GCC, OpenMP and the host clock. The driver checks
native results against serial computations and a Lean affine fixture.

`runtime/lean_native_par_rt.c`, 81 lines

Standalone G10 measurement driver, compiled only by `benchmarks/g10_scaling.py`.
It is not linked into the compiler or its generated executables. Neither the kernel
proofs nor compiler correctness rely on this driver. Its results depend on the host
C compiler, POSIX threads and clock, and are checked against an independent oracle.

Checked directly in the pure Lean 4 kernel (`only [propext, Classical.choice, Quot.sound]`):
- `OmniEval` meta-theory (`OmniEval.mono`, `OmniEval.nonempty`, `OmniEval.conj`),
- Observational value-tree refinement (`RefinesOn.refl`, `RefinesOn.trans`, zero-rollback
  `RefinesOn.guard_intro`, `RefinesOn.guard_intro_general`),
- Two-Mode Equivalence meta-theorems (`refines_of_disposable_spec`, `equiv_of_disposable_spec`,
  `cutpoint_extern_call_step`, `cutpoint_inline_internal_step`),
- Pass & mutant theorems (`inlineAndCasesCtor_refines`, `unbox_box_roundtrip_i64`,
  `unbox_box_roundtrip_i32`, `rcBorrowCancel_refines`, `perceusSafeUpdate_refines`,
  `aliasedReuseMutant_not_refines`),
- `VeIRValidator ↔ LLVMAst` agreement and poison mutant refutation (`veir64_add_agrees_llvmAst`,
  `veir64_xor_agrees_llvmAst`, `veir_unmaskedShiftMutant_not_refines`),
- Lossless `LLVMAst` pretty-printer/parser inversion (`ppModule_roundtrip`,
  `lowerModuleChecked_parse_pp`, `lowerDeclChecked_parse_pp`),
- Closed `RuntimeAbi` registry uniqueness and fail-closed validation (`allRuntimeShimAbis_noDup`,
  `validateRuntimeShimCall_sound`, `validateRuntimeShimCall_rejects_bad_arity_and_ret`),
- Interprocedural `ObjPipe` `ByteMem` (`HeapMemS`) simulation across internal scalar DAG callees and
  parsed `<lean/lean.h>` core runtime shim LLVM IR (`pipeline_lower_sim_fn_obj_calls_mem`,
  `sipRoundV1Boxed_pipeline_bytemem_correct`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`,
  `coreRuntimeShimsLL_parses`, `unmaskedExclusiveMutantLL_parses`,
  `rt_llvm_box_unbox_uint32_roundtrip`, `rt_llvm_box_unbox_uint64_roundtrip`,
  `rt_llvm_is_exclusive_obj_tagged_scalar_safe`, `rt_llvm_is_exclusive_obj_heap_rc`,
  `rt_llvm_ctor_set_get_uint64_roundtrip`, `rt_llvm_ctor_set_get_uint64_offset_roundtrip`,
  `rt_llvm_is_exclusive_unmasked_mutant_refuted`),
- Two-sided mutant refutation (`forcedTrueGuardMutant_not_refines`),
- External formal bisimulation bridges (`verification/lean-mlir-bridge` against `opencompl/lean-mlir`,
  `verification/lnsym-bridge` against `leanprover/LNSym`, and `verification/sail-riscv-bridge`
  against `opencompl/sail-riscv-lean`).
