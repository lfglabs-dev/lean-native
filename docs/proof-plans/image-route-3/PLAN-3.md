# Plan 3: steps for the image route

Nothing here is done unless it says so. Each step is one pull request that can be read alone. "False inputs" are tests that must fail in the named way.
Every step: `lake build`, `lean-native self-test`, the axiom tests, `lean-native lint`, and no benchmark or program name in the compiler.

## Part 1. No change of trust; can land before the approval

### Step 1. CI builds the machine-code proofs
- **Why first:** today CI runs only `fetch.sh` and `manifest.py` for `verification/machine-code` [read: `roadmap-conformance.yml`]. Every later step rests on proofs that nobody builds regularly.
- **Does:** a job builds `image`, `installed`, `entry` and `plans` for each change below `verification/machine-code` and of the files of the root that they import, and runs their axiom tests.
- **Proves:** nothing new.
- **False inputs:** a branch with one wrong byte in a proof, and one with an extra axiom; both must fail.
- **Cost:** `plans` with all it needs took 1 min 10 s here with 4 threads, after the root was built [measured, ARM64].

### Step 2. Two repairs of today's kernel route
- **Point 6:** `begin` in `runKernelInstall` writes the SHA-256 of the linked file into the mark (today the mark is empty). `attempt` compares it with the output file before `build-exe` ends. If they differ, the build ends with an error that says so.
- **Limit of the gate:** `attempt` gives the child a limit of time and memory, ends it, **waits until it is dead**, and then looks for the mark. No mark: the ordinary build. The child must be dead first, or it could write the mark after the look.
- **Changes** `KernelRoute.lean` and `Main.lean`. The trust does not grow; both are checks more.
- **False inputs:** a stand-in for `kernel-install` that writes the mark and no file; one that leaves an old executable in place; one that runs without end; one that ends by a signal before and after the mark.
  A theorem of the kind `one-bit-type` (probe b): the gate must end at the limit, and the build must be the ordinary one.

### Step 3. `bytesOf` moves, and the digest is computed
- **Does:** `bytesOf` goes from `plans` into a small module of the package `image`, unchanged. The function that writes the meaning as text (probe b, `ImageGate.lean`) gets a place outside the compiler. CI computes the digests of `ComputesArray`,
  `Image.check` and `bytesOf` from the real constants and compares them with a file.
- **Proves:** nothing. It makes a change of the meaning visible in review.
- **False inputs:** for each of these a changed digest: another bound in `Takes`, a field of `ObjectCall` more, another constant of the processor model; a constructor or recursor changed; a name without a constant (MISSING). And the same digest after a change of a comment, a variable name or a proof.

### Step 4. The routine and the reader for the feature word
- **Does:** `MakesFeatureWord` and `routine_makes` from probe (c) go into `entry` with an entry in the axiom tests. The number of the routine becomes one constant. A reader in LNIR0 without memory: 0 below a fixed number of elements, else the call of the routine.
- **Proves:** the routine as a number makes a true feature word in every file that `Image.check` accepts (**proved already, in the probe**). New: a witness that the premises can hold together; and that the reader gives 0 or what the routine gives, which is the field `cpuWord` of `Contracts`.
- **False inputs:** one bit of the number changed (does not compile, shown in the probe); one byte less (the premise is false, shown in the probe); a routine that gives a constant 31, for which the statement must be refuted on a machine without AVX-512.
- **To measure, on x86-64:** the number of elements from which the call pays.

### Step 5. The producer
- **Does:** a program outside the compiler takes `Main.olean` and a name, searches `c` and `g` with `f = emit c g`, chooses the plan, and writes one plain module `Proof` with `ComputesArray size bytes mask f`. No `unsafe` shortcut. No trust.
- **Proves:** for each function found, `f = emit c g` by the search, and the rest by `computes_array`. Probe (b) did it for one function that was written by hand.
- **Tests:** programs of the class that are nobody's benchmark: filters, maps, chains, with `let`, with helper functions, with `if`. What is not found must say why. Time and memory of the search are recorded.
- **False inputs:** functions near the class: a fold, a filter with an index, an array of `UInt64`, `partial`; each must give "no offer", not a wrong one.

### Step 6. The layout, as a function and a theorem
- **Does:** a pure function on `LNIR0.Module` that gives the declaration `f` the name `f__ordinary`, makes `f` an outside function, and returns the wrapper as a module of its own. It refuses if a new name occurs anywhere. Not called by the compiler yet.
- **Proves (to do):** if `f` computed `F` in the old module, then `f__ordinary` computes `F` in the new one. With `arrayWrapper_ok` it follows that the wrapper computes `F`, under `Contracts`. This takes a part of row 11 of the trust diff away.
- **False inputs:** a module where `f__ordinary` exists, or occurs in C text; `f` that calls itself; `f` that is a fallback; `f` whose address is taken. And a run with `-mllvm -inline-threshold=100000` (probe a), which must still give an accepted file.

### Step 7. Ordered folds over bytes
- **Why before the decision:** it shows whether the route reaches a program that somebody runs (DESIGN-3, section 7).
- **Does:** terms and plans for a loop with a state over the unboxed bytes of a `ByteArray`, and a statement `Computes…` from bytes to a word. Two registers come back (point 13), so the wrapper needs a small routine or an other result form.
- **Proves (to do):** the class theorem for it, a witness, and that a wrong function is refused.
- **Done when** the plan covers a table-driven or a multiplying checksum that is not in the benchmarks. `crc32c` is then one instance. If this fails, I would not ask for the trust for S1 alone.

## The decision

### Step 8. Part A of TRUSTED-text-3: seven entries
`KernelOffer` and `KernelRoute` become entries. No code changes and nothing more is trusted, but the limit in `report.py` must go from 6 to at least 7. **Owner.** This is right also if the image route is refused.
If the image route is approved, the owner decides here on 8 and on the sixth heading.

## Part 2. After the approval; each step changes TRUSTED.md with the code

### Step 9. The gate accepts `ComputesArray`
- **Does:** `acceptImage` in `ReplaceGate.lean`, with the digests and the mask; a command for tests. No build uses it.
- **Proves:** nothing; this is trusted code. About 150 lines [estimate from the 136 lines of the probe].
- **False inputs:** the 12 refused cases of probe (b), each with the line that must refuse, and the one without an answer, which must end at the limit. Also: an argument that is a literal only after unfolding,
  universe parameters, a theorem with a premise, a private name that prints like `ComputesArray`, a literal digest that is wrong by one character.

### Step 10. Installation behind `--image`
- **Does:** `KernelOffer` gets the list for arrays; `KernelRoute.install` uses steps 4 and 6; `BuildExe` takes two more objects; `Image.check` runs on the linked file before the mark. The receipt has the theorem, the bytes, both reports and `program_authenticated: false`.
- **Proves:** nothing new; joins the theorems of steps 4, 5, 6.
- **False inputs:** the linked file with one changed byte in the code, in the routine, and in the call; a second caller of the code; the wrapper as bitcode with `--lto=thin`; `-z noseparate-code`; a function in the list for arrays that prints; `initialize` in the program;
  the search program changes `Main.olean` after the digest; it writes a proof for another function; it leaves a process behind. Each must end as the ordinary build with its reason, and with the same output as without the flag.
- **On x86-64, which this machine cannot do:** the same outputs as the ordinary build for sizes 0 to some thousands, with and without AVX-512, shared and unshared arrays, and the gain in time. Also on an Intel processor: none has been tested.

### Step 11. Speed
- The library of the proofs as one file in the base of the gate: 5.0 s instead of 22.4 s [measured, probe b]. It needs a build of the compiler in two stages, because the root cannot build `plans`. Then the digest function and the literal go away. Rows 3 and 4 of the trust diff change.
- Only then can a default be discussed. No cached verdict in any step.

## What would stop the plan

- Step 3 shows that the digest changes between two builds of the same source. (The probe got the same value on each run on one machine; another machine was not tried.)
- Step 7 finds no class that reaches a real program.
- The owner keeps six entries. Then steps 1 to 7 are still of use: proofs, repairs and the producer stay outside the product.
