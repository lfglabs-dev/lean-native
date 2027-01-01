# Design 3: the image route over today's handover

Base 6a7da1cb. A proposal: nothing here is in force. Marks: **[P]** proved in Lean, **[M]** measured here (ARM64, `probes/RESULT.md`), **[R]** read in the code, **[A]** assumed or planned.
The machine is ARM64. The x86-64 proofs were built on it; no x86-64 code ran.

## 1. Decision

1. **The image goes into `kernel-install`**, the process that decides today. No third process, no clean compile. The gate gets one more statement step: `Entry.ComputesArray size bytes mask f`.
2. **Both arms come from one module.** The declining arm is the ordinary function of the program under the name `f__ordinary`. The wrapper takes the name `f`, in an object of its own.
   No line of C text is renamed.
3. **The gate knows the statement by a digest of its meaning**, over every constant outside the base, and knows `f` by its name and its home in the table.
4. **Eight entries.** Today TRUSTED.md lists five. `KernelOffer` and `KernelRoute` decide too and are counted: seven. The model of the x86-64 processor is the eighth.
   Stricter readings give nine or ten (section 5). The limit in `report.py` is six, so the owner has to approve eight, and one more heading.
5. **Behind a flag, off by default.** One function costs the gate 22 s and 2.3 GB here [M]. No verdict is cached.
6. **Points that come back:** 10 and 11 rest again on the process that ran the user's code. 4, 5 and 8 do not come back. 6, 12 and 14 need small repairs that are described here. 13 concerns S2 only.
7. **A new finding:** the replay of the gate has no limit. A false theorem can run for very long [M]. The gate needs a limit whose end is a refusal.

**What approval buys:** for the loop itself, LLVM and the linker leave the trust. **What it costs:** a processor model of 535 files, 14 new assumptions and 9 wider ones (`TRUST-DIFF-3.md`).
**What it reaches now:** one of 13 native-benchmarks with S1, and no ordinary program that was read [R, CLASSES.md].

## 2. Where it hooks in

Today [R]:

```text
build-exe (has run the user's elaboration code)
  BuildExe + LCNFIngest: module, fallbacks, stock's C text      Silent: may a rewritten definition stand for f (earlier, apart)
  KernelOffer.find:      imports, hasStartup, names, callers, loudCall?, followsStock;  search for k
  KernelRoute.attempt:   Main.olean, KernelProof.olean, table.json with digests;  starts:
      kernel-install (runs nothing of the program)
        ReplaceGate.accept -> programRefusal -> classifyFromIngested, with install of `lower f k` -> closedRefusal -> textRefusal
        Main.finishBuild: link into <stage>/exe -> sha256 -> mark -> rename
  no mark: the ordinary build, with the reason.      mark: build-exe ends with the exit code of the child
```

With the image route; `+` is new [A]:

```text
build-exe
  KernelOffer.find       + may f get an image? the same checks; loudCall? with the list for arrays
  KernelRoute.attempt    + digest of Main.olean first, then the search: a program outside the product, no trust, writes Proof.olean
      kernel-install
        + Gate.check with the statement step `computes`  -> size, bytes, mask, f
          programRefusal: its part that does not need k   + `f` is no fallback   + the new names occur nowhere
        + classifyFromIngested with `f` marked `recursive`, then the declaration gets the name f__ordinary
        + wrapper object: arrayWrapper, and the reader of the feature word;  image object: bytesOf size bytes, and the routine
          Main.finishBuild: link into <stage>/exe
        + Image.check on <stage>/exe, twice: for the code and for the routine     <- before the mark
          sha256 -> mark (+ with this sha256) -> rename
      + build-exe compares the output file with the sha256 in the mark
```

An error before the mark is an ordinary build. This is better than #428, where a refusal of the linked file ends the build [R]. The check can stand in the action `begin`, which `finishBuild` gets
from its caller and runs after the link [R, Main.lean:455-503]. So `Main.lean` gets no new decision.

| | #428 [R] | OPTION-C [R] | Here |
|---|---|---|---|
| Who decides | `x86-entry accept` and `x86-entry check`, programs outside the product | the gate, with a statement about bytes | `kernel-install` |
| Theorem | `f = spec` and plans known to the helper | `C size bytes f` | `ComputesArray size bytes mask f` |
| Declining arm | `renameInC` and a rename in the module | – | rename in the module only |
| Wrapper | object of its own | – | object of its own |
| Receipt | `program_authenticated: true` | – | `false`, as today |

Taken from #428: the offer, the untrusted search program, the wrapper object, the test that a new name occurs nowhere. Taken from OPTION-C: one theorem that names `f` and the bytes, one plain proof module,
the statement step. Not taken: trusted decisions in `x86-entry`, `renameInC`, the limit 13, the clean process.

### The layout of the two arms

Probe (a) [M], three programs: it builds, the results are those of the ordinary build, and **the LLVM text of the declining arm is the text of the ordinary function but for the name** (22, 7 and 31 lines).
`BuildExe` needs: two more objects, the name `f` in the list for `stripOverriddenCDefs`, and a look with `nm` that the wrapper object defines `f`. If `f` is a fallback, its body is only in C: refused.
The wrapper must not be in the program's module: with a high inline threshold LLVM copied it into `f___boxed`, and `Image.check` refused the file [M]. In an object of its own it stays apart.
The objects are machine code, never bitcode, and the link has `--lto=off`; `runKernelInstall` adds that already unless another value is given [R]. Any other value must be a refusal [A].

## 3. The theorem, and how the gate knows what it says

```lean
theorem installed : Entry.ComputesArray 518 2239… 3 keep      -- three raw literals and one constant
```

The definition is in `verification/machine-code/x86-64/plans/Plans/Computes.lean` [R]:

```lean
def ComputesArray (size bytes mask : Nat) (f : Array UInt32 → Array UInt32) : Prop :=
  ∀ (file symbol : ByteArray) (allowed callers : List ByteArray) (rep : Image.Report),
    Image.check file symbol (bytesOf size bytes) allowed callers = .ok rep → rep.view.machine = .x86_64 →
  ∀ (P n : Nat) (m : Image.Memory), Image.Loaded P file rep.view n m →
  ∀ site ∈ rep.sites, ∀ (h : UserConfig) (fp : Footprint) (v : View) (mem : Contents),
    Agree (Used (n + rep.addr) size (n + site)) m fp v mem →
  ∀ (a : Vec.Registers) (back : U64) (xs : Array UInt32), a.int.rip = Bits.ofNat 64 (n + site) →
    ObjectCall h fp v (isCall m (n + site)) back xs a mem →
    Vec.Reaches h fp v (Back mask v (isCall m (n + site)) (n + site) back xs (f xs) a mem) a mem
```

It speaks of **every** file that `Image.check` accepts with these bytes. So the proof is made before the link, and the product evaluates `Image.check` on the real file.
`computes_array` proves it for every plan of `emit c g` [P].

**`f` is the user's constant.** Four checks; each refused its forged case [M]:
- the last argument is a constant, equal to the function that is replaced (`f-another`: SHAPE);
- this constant is at home in the module `Main` of the table (`f-beside`: HOME);
- no module defines a name twice (`f-again`: SHADOW, ReplaceGate.lean:593);
- the kernel checks the theorem again with the definition in `Main` (`f-other-program`: KERNEL, line 682).

That the hashed `Main.olean` and the module handed over belong together stays today's assumption.

**`ComputesArray` and all below it are ours.** I take the digest. The gate walks from `ComputesArray` over every constant that its meaning uses: types, values, constructors, recursors. It leaves out proofs,
names of bound variables and hints. It writes them as text and compares the SHA-256 with a literal in `ReplaceGate.lean`. It covers 9,594 constants [M].
It is enough, because:
- every constant outside the base is in the text, with its full name and term, and a name without a constant is a refusal;
- the constants of the base (`Init`, `Std`, `Kernel.olean`) are only named, and the recorded manifest fixes those files, as today;
- the digest is compared as a whole string, and a name without a constant or a "?" for a digest never equals it (point 7).

Trusted in this: the function that makes the text (about 90 lines in the probe), and that people read the definition. CI must compute the literal again from the real constants.
Without that the literal is only a number that somebody wrote.

*The alternative*: the library stands in the base of the gate, and the constant is compared by name. Then no digest function and no literal are needed, and the gate takes 5.0 s instead of 22.4 s [M].
I do not take it first, for two reasons. The root package cannot build that library, because `plans` needs `entry`, `installed` and the root [R]. And the real files cannot be listed one by one,
because they import 1,302 modules of `Lean` [M]; one merged file must be made. It is the better second step for speed (PLAN-3, step 11).

**`Image.check` in the product is the one of the theorem.** The package `image` needs no other package [R], so the root can import it. When the compiler is built, the same digest is taken of the constants
`Image.check` and `bytesOf` in the environment from which the executable is compiled, like `record_base%` does for the base. The gate compares it with the same constants in the proof module.
A changed `Image.check` in the proof was refused [M]. What stays: Lean's compiler translates `Image.check` rightly, as it must for `K.decode` today. `bytesOf` has to move into the package `image`.

**Mask.** `ComputesArray` promises the result if all bits of `mask` are in the feature word. A mask with a bit that no processor sets would allow code that never works. The gate takes only bits 0 to 4 [M: MASK].

## 4. The 14 points

| # | Point | State | By what |
|---|---|---|---|
| 1 | `uses` ignored `sh_link` | solved | `uses_complete` [P] |
| 2 | `check` did not name callers | solved | `Report.calls`, `calls_allowed` [P]; the gate passes only the wrapper as `allowed` |
| 3 | the object with the kernel is excepted | solved | `kernel_undefined`, and it must not be in the list [P] |
| 4 | the ordinary arm was not what was compared | **solved by the layout** | it is the function that the ordinary build runs [M]. That it follows the definition rests on the handover and `followsStock`, as today |
| 5 | `noMatchers` was empty without extensions | gone | `loudCall?` and `followsStock` run in `build-exe` with the full environment [R] |
| 6 | an old executable can stay in place | open, repair known | mark with the SHA-256; the parent compares it with the output file. The kernel route gains too |
| 7 | `meaning` skipped constants, "?" passed | solved in the probe | MISSING, MEANING [M] |
| 8 | `renameInC` could do nothing | gone | no C text is renamed [M] |
| 9 | code that always declines | solved | `mask` and `2^59` in the statement [P], and the check MASK [M] |
| 10 | comparison of C text is a lexer without a theorem | **comes back as today's trust** | `followsStock` in `build-exe`; counted under `KernelOffer` and `BuildExe` |
| 11 | `hasStartup` only in the elaborating process | **comes back as today's trust** | `KernelOffer.find` checks it [R]; `kernel-install` cannot repeat it |
| 12 | the routine for the feature word; place of its write | theorem now exists, rest open | below |
| 13 | S2 returns two registers | open | not part of S1; S2 needs its own wrapper |
| 14 | names can collide | open, repair known | the test of #428: the new names occur nowhere in the module or in C; and `nm` |

**Point 12.** `cpuWord_true` spoke of bytes at an address. Probe (c) proves `MakesFeatureWord 175 …`, the same about every file that `Image.check` accepts [P, in the probe]. In the product the number is a constant.
The theorem is about this very constant and is built by CI, like `install_ok` for `install`. So the gate needs no second rule.
For the place of the write I propose: **no write**. `CpuReader` keeps the word in two global variables, and its safety for two threads is what LLVM's manual says, not a proof [R].
A reader without memory gives 0 below a fixed size and calls the routine above it. It is a plain LNIR0 declaration. It costs about 1.7 µs for each call above that size (1,744 ns, authors' figure for a virtual machine [R]).
The size has to be measured on x86-64. A cache can come later with its own argument.

## 5. Who decides

| # | File | Duty | Entry today | If it is wrong |
|---|---|---|---|---|
| 1 | `runtime/lean_native_rt.c` | runtime functions; the wrapper uses three, and the release of an object | yes | wrong results, memory errors |
| 2 | `LeanNative/IR/LCNFIngest.lean` | reads Lean's compiled code, also who owns the argument | yes | wrong code; an array freed twice or never |
| 3 | `LeanNative/Driver/BuildExe.lean` | splits C and module, compiles, links; new: two objects | yes | another function runs under the name `f` |
| 4 | `LeanNative/Driver/Silent.lean` | effects that an equation for a rewrite does not show | yes | not used by the image route |
| 5 | `LeanNative/Driver/ReplaceGate.lean` | **evidence**: what is a theorem, and about what; new: the second statement and its digest | yes | a false or foreign theorem installs code |
| 6 | `LeanNative/Driver/KernelOffer.lean` | **permission**: may the code of `f` be replaced at all (effects, startup, stock's code) | no | `f` loses an effect; the proof is about a definition that the code does not follow |
| 7 | `LeanNative/Driver/KernelRoute.lean` | **handover and installation**: what goes to the gate, what is linked, the check of the final file, mark and rename | no | a right theorem for code that is not in the file |
| 8 | `verification/machine-code/x86-64/manifest.json` | the processor model | no | the theorem is true of no real processor |

**Is eight honest?** Files 5, 6 and 7 hold both routes, but each has one duty that is the same for both. Nothing is moved to reach a number. Readings that give more:
- *The installation of an image is a duty of its own* (wrapper, objects, `Image.check`): nine. I keep it in 7, as the image form of the same step. If that part grows above about 250 lines, it should be a file and an entry.
- *`Image/Loader.lean` is a model of the world like the processor*: nine. It says what Linux makes of the file. I name it under 8, in the text of that entry.
- *`LeanNative/Driver/Main.lean` orders check, mark and rename*: nine. It does so for the kernel route today. I name it under 7.
- With two of these, ten; with all three, eleven.

The alternative that saves an entry: no image route. Then the honest number is seven, which is already above the limit of six. **The correction to seven is due without this design.**
An ARM64 route would need its own model and be number nine.

**All files that must be right.**

| | Files | Lines |
|---|---|---|
| Today, by the last vote (I did not count again) | 33 | 15,765 |
| Without options | 27 | 14,069 |
| More for a build with an image, ours: 17 files behind the statement | 17 | 4,737 as whole files; only their definitions count [M] |
| `ArrayWrapper.lean`, the reader, the number of the routine | 3 | 67, and about 100 [A] |
| **Ours with an image** | **53** | **about 20,700**, and growth in files 3, 5, 6, 7 of about 500 [A] |
| The processor model by its manifest | 535 | 80,677; the statement reaches 222 of them [M] |

A build without an image trusts none of the rows below the second, except that files 3, 5, 6 and 7 are longer. An overlap of the 17 with the 33 was not checked, so 53 is an upper count.

## 6. S1: what exists, what is missing

Exists: the plans and `computes_array` [P], the search for `f = emit c g` [R], the checker with its theorems [P], the wrapper with `arrayWrapper_ok` [P, under `Contracts`], tests on AMD Zen 5 [R].
Missing: the statement step in the gate, a producer without `unsafe` shortcuts, the installation, the list of harmless functions, the repairs of points 6, 12, 14, a limit for the gate, CI.
**CI builds none of the machine-code proofs today** [R: only `fetch.sh` and `manifest.py` run]. This must change first, because the literal digest and the routine's theorem rest on it.

Steps 1 to 7 of PLAN-3 need no change of trust and can land before the approval. `compaction` is one instance; the gate knows neither it nor its plan. The list `quiet` decides which functions may be called:
it must get, once and with a reason for each, the array reads and writes and the operations of `UInt32`, not one name for each program.

## 7. Does it matter beyond three benchmarks?

| | Byte arrays to a word | Unboxed arrays |
|---|---|---|
| Layout in Lean | `ByteArray` is unboxed already, bytes from offset 24 | an `Array UInt64` holds pointers to boxes; only `ByteArray` and `FloatArray` are unboxed. The pass `UnboxScalarArray` removes small local arrays, it does not change the layout of others [R] |
| Theorems that exist | folds over `ByteArray` in the source (`Proofs/Par/Fold/Source.lean`), byte buffers in the loop language [R]; none in the x86-64 entry, wrapper or plans | none for a changed layout; for `Array UInt64` every read follows a pointer |
| Missing | terms and plans for unboxed bytes, a statement, a wrapper with a word as result (point 13) | a change of the representation in the whole program, with its proof; or new statements with the heap in them |
| Programs (source read, held-out programs not opened) | `crc32c`, `utf8_decode`, parts of `json_parse` | `poly_eval`, `merge_sort`, `state_monad`; `kmeans` for floats |
| Hard part | `crc32c` and `utf8_decode` are ordered folds; the plans split the array and join, so they do not fit | the plan is not the problem, the representation is |

**Byte arrays first.** The layout is right already, no buffer is needed, and no change of the compiler. But sums of bytes alone reach no program of ours. The class pays only with **ordered folds**:
a loop with a state, one element after the other. That step decides whether the route matters, and it is proof work that needs no approval.
**My advice: do steps 1 to 7 of PLAN-3, then decide about the trust with an ordered fold over bytes in hand.** With S1 alone the price is high for what it reaches.

## 8. Cost, flag, cache

| | Time | Memory |
|---|---|---|
| Gate with the digest, one function [M, ARM64] | 22.4 s | 2.23 GB |
| Gate with the library in the base [M, ARM64] | 5.0 s | 1.85 GB |
| Earlier figures on another machine [R, OPTION-C] | 42 to 83 s | 1.8 to 3.1 GB |

The time goes into checking 17,000 constants again, and most of them are the same for every function. The time of the search and of `Image.check` on a big program was not measured.

- **Flag, off by default.** Default only after the library form, a measurement on x86-64, and a gain that a user sees.
- **Limit.** The child gets a limit of time and of memory. When it ends, there is no mark, so the build is the ordinary one. Without it one forged case used 34.8 GB before I stopped it [M].
- **No cached verdict.** A file that says "accepted" in the user's cache would be trusted, and the user's elaboration code can write there. A key by content does not help: it says what was checked, not who checked it.
  It would add the assumption "nobody else wrote into this directory", which today holds only for a private directory during one build.
  What may be cached without trust: the proof module and the search result. They are checked again. What may be recorded when the compiler is built: the digest of the library, like the base today.

## 9. Open

1. The owner: entries 6 → 8, headings of TRUSTED.md 5 → 6, and whether S1 alone is worth it.
2. Not built: everything marked `+` in section 2. The probes use the product's functions, but no build runs the whole way.
3. Not shown: that the compiled wrapper calls as `machineCall` says; that the runtime does what `Contracts` says; both are assumptions.
4. Not tested anywhere: processors other than AMD Zen 5.
5. `LEAN_ABORT_ON_PANIC` and the limits protect the gate against its input, not against a process of the same user that writes into its directories. That is as today.
