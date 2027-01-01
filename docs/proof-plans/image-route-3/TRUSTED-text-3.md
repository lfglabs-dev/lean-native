# NOT IN FORCE: text proposed for TRUSTED.md

**This is a proposal. TRUSTED.md is unchanged. The text describes code that is not written yet.**
Each sentence must be checked against the code in the change that lands it. `N` stands for the line count that `lean-native lint --fix` writes, `D` for the digest.

What the change needs besides the text, all in `verification/continuity/report.py`, all by the owner's decision:
- `TRUSTED_FILES`: three more names. `TRUSTED_TEXT`: the new digest, by hand.
- `max_trusted_file_entries`: 6 → 8. `max_trusted_subsections`: 5 → 6. `max_trusted_sections` stays 3.
- `verification/machine-code/MANIFEST.md` says "The limit of six entries in `TRUST_RATCHET` stays" and "The models are no entries of `TRUSTED.md` yet". Both sentences have to change.

To keep five headings, "Initializer execution for frontend elaboration" could become a part of the entry of `BuildExe.lean`, whose calls it describes. Then only the limit of entries changes. I would not do it in the same change.

Part A stands without the image route. It lists what decides today already.

---

## Part A. Two entries for files that decide today (7 entries)

Under the heading `### Replacement gate`, after the entry of `LeanNative/Driver/ReplaceGate.lean`. The points "The handover" and "`find`" of its list "Outside this file" move here with their words.

> `LeanNative/Driver/KernelOffer.lean`, N lines
>
> - **Does:** `find` runs in `build-exe` and decides whether the code of a user's function `f` may be replaced. It refuses a program with
>   imports beyond `Init` and `Std`, one that is a `module`, one with `initialize` or `builtin_initialize` (`hasStartup`), a function that is
>   `main`, has a C name of its own or an unusual name, or is `unsafe` or polymorphic in universes, one that is not called or whose address is taken, one whose code reaches a function outside `quiet`
>   (`loudCall?`), and one whose code is not what the toolchain alone makes of its definition (`followsStock`). Then it looks for a kernel and a proof.
> - **Trusted:** That it offers nothing that these checks refuse. Nothing repeats `hasStartup`, `loudCall?` and `followsStock` later: they need the
>   environment of the elaboration, which `kernel-install` does not have. They run in a process that has run the program's elaboration code. The kernel
>   and the proof that it finds are not trusted: the gate checks them.
> - **Not tested:** An elaborator of the user's that attacks the process it runs in.
>
> `LeanNative/Driver/KernelRoute.lean`, N lines
>
> - **Does:** `writeTable` and `attempt` hand the program, the theorem and their digests to a second process, `kernel-install`. There `install` calls the
>   checks of the gate in their order, puts the kernel into the module, and has `finishBuild` (`LeanNative/Driver/Main.lean`) link it. The work is marked as
>   done after the link and before any output is moved; without the mark `build-exe` goes on with the ordinary build.
> - **Trusted:** The handover: `build-exe` gives `kernel-install` the module it ingested, its fallbacks and stock's C text, and they are those of the
>   program in the hashed `.olean`. `kernel-install` does not authenticate them and nothing compares them, so a valid proof about one artifact (the hashed
>   `.olean`) authorizes a replacement in another (the program handed over). The receipt of a replacement says so. The process that hands over has run
>   the program's elaboration code. Also trusted: `install` leaves out none of the checks, and `finishBuild` keeps the order of link, mark and move.
> - **Not tested:** As for the gate, an elaborator that attacks the handover.

## Part B. The image route (8 entries)

### B1. In the entry of `LeanNative/Driver/ReplaceGate.lean`

Under **Does**, after `acceptEquation`:

>   - `acceptImage`: the same checks for a theorem `Entry.ComputesArray size bytes mask f`. The first three arguments must be literal numbers, and `mask` may
>     have only the bits 0 to 4. `f` must be a constant of the module `Main` of the table and the function that is replaced. `ComputesArray` must have the
>     meaning that was reviewed: the gate writes every constant that its meaning uses, down to the base, as a text and compares the SHA-256 with `D`. A
>     constant that is missing is a refusal. In the same way it compares `Image.check` and `Entry.bytesOf` with digests that were taken from this compiler's own source when it was built.
>     It returns `size`, `bytes` and `mask`.

Under **Trusted**, in the list "Taken on trust in this file":

>   - `ComputesArray` (`verification/machine-code/x86-64/plans/Plans/Computes.lean`) says what we want: when a caller that did its part calls the code, it comes back with the array `f xs`, or
>     with the answer 0 and nothing written but the return address. The second only if the array has 2^59 elements or more, or a feature in `mask` is missing. Its meaning
>     rests on definitions in 17 files of this repository and on the processor model (entry below). People have to read them; `D` only holds them fast. The function that makes the text
>     covers everything that decides the meaning: it leaves out proofs, names of bound variables and hints for unfolding.
>   - No function in the list for arrays has an effect that Lean's equality does not see.

Under "Outside this file":

>   - `Image.check` and `Entry.bytesOf` (`verification/machine-code/image/Image`), compiled, compute the functions that the theorem speaks of.
>   - The number that holds the routine for the feature word, compiled, is the one of the theorem `routine_makes`.

### B2. In the entry of `LeanNative/Driver/KernelOffer.lean`

> The same function decides for an image (`--image`, off by default), with a second list for functions on arrays. It also refuses an `f` that is a fallback. The search for the code and its proof is a
> program outside the compiler. It is not trusted, but it runs with the user's rights before the gate does.

### B3. In the entry of `LeanNative/Driver/KernelRoute.lean`

Under **Does**:

> For an image, `install` gives the declaration `f` the name `f__ordinary` and changes nothing else in the module. Two objects are linked besides: one with the wrapper `f`
> (`LeanNative/Transform/Replace/ArrayWrapper.lean`) and the reader of the feature word, one with the bytes of the theorem and the routine for the feature word. Both are machine code and the link has `--lto=off`.
> The new names must occur nowhere else in the module or in stock's C text. Before the mark, `Image.check` must find in the linked file the bytes of the theorem, called only by `f`, and the bytes of the
> routine, called only by the reader or, where LLVM copied the reader into it, by `f`. An image that is refused is an ordinary build. The mark holds the SHA-256 of the linked file, and `build-exe` compares its output with it.

Under **Trusted**:

> The handover above, now for programs with an image too: the code that runs when the image declines is that of the module handed over. For an image also:
> - The declaration of `f` says rightly whether `f` owns its argument, and code that enters from outside passes a live array of boxed `UInt32`.
> - `lean_native_rt_array_size`, `lean_native_rt_usize_to_nat` and `lean_native_rt_mk_empty_array_with_capacity` do what `Contracts` in
>   `LeanNative/Proofs/Replace/ArrayWrapperProof.lean` says, and an array of `UInt32` has the layout that `ComputesArray` reads and writes.
> - LLVM compiles the calls in the wrapper and the reader by the System V convention, as `machineCall` in `verification/machine-code/x86-64/entry/Entry/Joined.lean` says.
> - No object that `Image.check` was not given, no library and no computed jump enters the code.
> - Nobody writes to the argument, the new array or the return address during the call.
>
> A program with an image may need memory for one more array of the size of the argument. No theorem says that the code keeps MXCSR and the x87 state.

### B4. A heading and an entry for the processor

> ### Processor and loader under an image
>
> `verification/machine-code/x86-64/manifest.json`, N lines
>
> - **Does:** It names the 535 files (80,677 lines) of the model of x86-64, a port of a published model, with the SHA-256 of each, the 276 instruction forms that our code uses, and the evidence for each form.
>   The theorem about an image says what this model does with the bytes. Only a build with an image relies on it.
> - **Trusted:**
>   - A processor does for these forms what the model says.
>   - `UserConfig.Valid`: the machine is set up as Linux does it, CPUID and XCR0 tell the truth, and all its processors report the same features, as long as the program runs.
>   - `Image.Loaded` (`verification/machine-code/image/Image/Loader.lean`): Linux and the dynamic linker make of the program's file the memory that it describes.
>   - `Agree` (`verification/machine-code/x86-64/installed/Installed/Call.lean`): the code lies below 2^47 - 4096, nobody writes or remaps it, and the file is not mapped again, shared and writable. The
>     file that runs is the file that was checked.
> - **Not tested:** Processors other than AMD Zen 5; no Intel processor has been tested. Faults, page tables, other cores, interrupts, self-modifying code and the order of memory accesses. The tests are a finite sample,
>   not a proof about the processor.
