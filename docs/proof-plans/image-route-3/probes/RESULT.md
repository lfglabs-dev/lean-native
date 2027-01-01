# Results of the probes

Machine: ARM64, 32 cores, 127 GB, Lean 4.37.1, base commit 6a7da1cb. **No x86-64 code ran.** The x86-64 proofs were built and checked there.
Nothing here is part of the product. `W` in the logs is the work directory.

## (a) Both arms from one module: `a/`, log `a/run.log`

`a/run.sh CLONE WORK`. The program `SameModule.lean` uses the product's own functions. It takes the module that `build-exe` makes, gives the declaration of `f` the name
`f__ordinary`, adds the wrapper `arrayWrapper` under the name `f`, and links. Stock's C text is not edited, except that the product's `stripOverriddenCDefs` also gets the name `f`.
The machine code is a stand-in for ARM64 of two instructions that always answers 0, and a word that is always 1. So every call above 3 elements goes through the wrapper, the
"machine code", and the declining arm.

Two forms: `same` puts the wrapper into the program's module, `own` into an object of its own.

| Question | Result (measured) |
|---|---|
| Does it build and run? | Yes, both forms, for `keep`, `scale`, `chain`. Output equal to that of the ordinary build for 0, 3, 10 and 1000 elements |
| Is the declining arm the same LLVM text as the ordinary function? | Yes, but for the name: 22, 7 and 31 lines, in all three programs and both forms |
| Does other text change? | Only in functions that called `f`: 4 of 18, 1 of 11, 1 of 15. `f` is no longer inlined there |
| Does `Image.check` accept the linked file with `allowed = [f]`? | Yes, both forms with normal flags |
| The same with `-mllvm -inline-threshold=100000` | Form `same` is refused: `l_main___boxed may not call the kernel`. The inliner copied the wrapper. Form `own` is still accepted |
| `f` is a fallback (`stock.lean`): its body is only in stock's C text | The form does not apply. Refused before anything changes |

So form `own` is the one to take. Form `same` fails closed, but a compiler option decides whether it works.
Read in the machine code of the wrapper: it allocates the second array, so it has the out-of-memory and size-overflow ends of the runtime.

## (b) The gate against forged constants: `b/`, log `b/run.log`

`b/run.sh CLONE WORK`. `ImageGate.lean` is the statement step that DESIGN-3 describes. Everything else is the product's `Gate.check`, unchanged. `Merge.lean` is the producer: it writes one plain
module `Proof` with all constants that the theorem needs. `Cases.lean` has the forged constants. A forged constant takes the real name, and the real one is renamed to `Real.…`.
The function is `keep = filter (x % 3 == 0)` with its 518 bytes. Times are of the first run.
A second run from the shipped files (`b/run-2.log`) gave the same verdict in every case; the times differ by at most 5 s.

| Case | Verdict | Line that refuses | Time | Peak memory |
|---|---|---|---|---|
| good (17,139 constants, 111.7 MB) | ACCEPTED | – | 22.4 s | 2.23 GB |
| forged `ComputesArray`: says `True` | MEANING | ImageGate.lean:133 | 0.3 s | 0.48 GB |
| forged `bytesOf` | MEANING | ImageGate.lean:133 | 22.6 s | 2.27 GB |
| forged `Image.check` | MEANING | ImageGate.lean:133 | 1.0 s | 0.65 GB |
| forged `f`: the theorem is about another function | SHAPE | ImageGate.lean:119 | 22.3 s | 2.26 GB |
| forged `f`: defined beside the proof, not in the program | HOME | ImageGate.lean:120 | 22.4 s | 2.27 GB |
| forged `f`: the proof module defines `keep` again | SHADOW | ReplaceGate.lean:593 | 1.5 s | 0.98 GB |
| forged `f`: the program's `keep` has `% 5` | KERNEL | ReplaceGate.lean:682 | 22.9 s | 2.22 GB |
| one bit of the code changed everywhere | KERNEL | ReplaceGate.lean:682 | 19.6 s | 1.75 GB |
| one bit changed only in the last theorem | **no answer in 180 s**, stopped by `timeout` | – | – | 34.8 GB in an earlier run of 634 s |
| a constant left out | MISSING | ReplaceGate.lean:585 | 1.5 s | 1.00 GB |
| mask with bit 60, so that the code may always decline | MASK | ImageGate.lean:122 | 23.2 s | 2.27 GB |
| the number of the bytes as a named constant | SHAPE | ImageGate.lean:117 | 22.9 s | 2.26 GB |
| an axiom | AXIOM | ReplaceGate.lean:589 | 0.5 s | 0.65 GB |

No forged case was accepted. The case without an answer is a finding: **the replay has no limit of time or memory** (`replayUser`, ReplaceGate.lean:678). A false theorem can make Lean's kernel
compute for very long. That is no wrong acceptance, but the gate needs a limit whose end means refusal.

Second form, with the library in the base of the gate (`BaseMain.lean`): a merged file `ImageLibrary.olean` with 18,047 constants, whose digest the gate knows. The proof is then 9 constants, 22 KB.

| Case | Verdict | Time | Peak memory |
|---|---|---|---|
| base-good | ACCEPTED | 5.0 s (base loaded in 0.3 s) | 1.85 GB |
| base-forged-computes | SHADOW, ReplaceGate.lean:593 | 0.3 s | 0.59 GB |
| base-f-other-program | KERNEL, ReplaceGate.lean:682 | 5.8 s | 1.84 GB |

`files.tsv` lists the modules whose constants stand behind the statement: 239 for `ComputesArray` (222 of the x86-64 model, 17 of ours with 4,737 lines as whole files), 6 for `Image.check`.

## (c) The routine for the feature word, over a checked file: `c/`, log `c/run.log`

`c/run.sh CLONE WORK`. Not asked for, but it closes a part of point 12. `cpuWord_true` is about bytes at an address. `FeatureWord.lean` states `MakesFeatureWord size bytes` in the form of
`ComputesArray`, for every file that `Image.check` accepts, and proves `routine_makes` for the 175 bytes as one literal number.

- **Proved**, in the probe: axioms `propext`, `Classical.choice`, `Quot.sound` only; 1.9 s.
- With one bit of the number changed the file does not compile. With one byte less the premise is false (an `example` in the file).
- It is under the condition `UserConfig.Valid` of the CPU model, like `cpuWord_true`.
- Not done: a witness that the premises can hold together, and an entry in the axiom tests.
