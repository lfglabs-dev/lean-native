# Map of proof continuity

<!-- Made by verification/continuity/proof_map.py --write from verification/continuity/map.json. -->

From a Lean declaration to the bytes that run. This page is generated: change `verification/continuity/map.json`, then run `python3 -I verification/continuity/proof_map.py --write`.

It extends the inventory in `report.py`, which takes its theorem lists from the same file. The theorems for the one program
`SipRound` (all premises shown for that program) stay in `report.py`, `SLICE_INSTANCES`.

How to read it: a chain is as strong as its weakest edge. No route has a chain of proved edges from the source to the file.
For each program the edges `lcnf`, `object`, `stock` and `link` are trusted.

What the checks say:

- `--check` (Python only): each function of the call path exists and its caller names it; each theorem exists once, and is in
  `AxiomAudit` or has a written reason why not (the packages outside the main one, and single steps); the class of an edge
  agrees with the premises of its theorems; this page is what the data gives.
- `--check-premises` (needs Lean and a build): Lean reads the hypotheses of each compiled theorem, also those inside the
  definitions of its conclusion, and compares name, place and text with the data, in both directions. It also reads the axioms of each theorem.
  Where a theorem asks for a structure of `BUNDLES` (`RuntimeLawsFrom`, `RtLawsOn`), each field of it is read as a premise of its own.
- A premise that is called closed (given by `step` or `run`) must have, letter by letter, one of the texts in `CLOSED_FORMS` in `proof_map.py`.
  So a law of the runtime or a condition on the program cannot be called closed by a change of this data alone.
- Tables in `proof_map.py` fix what the premise check looks into: `RESULT_SHAPES`, the definitions that describe a
  result and are not entered; `PACKAGES`, where Lean runs, what it imports, where the sources stand and which modules count as ours;
  `DATA_TYPES`, the types that an argument may have without being listed as a premise; `CARRIERS`, the types of data that hold a
  condition, so that an argument of such a type is a premise; `OUTSIDE`, the names in what a theorem gives that are not looked into. The name of a
  theorem gives its package, and its file must be a source of that package. So a condition cannot be hidden in one of these ways by a
  change of this data alone.
- No check: whether the sentence for a premise is a good description of its Lean text, which of the open laws it belongs to,
  whether a theorem speaks about the function that production runs, and which theorems of an edge are its general ones. Only the
  premises of the general ones are listed as open. These were done by reading. `report.py` pins this data, so a change is seen.
  An edge may be called proved only with the general theorems that `PROVED` in `proof_map.py` names.
- No check in the map: what a definition inside a premise or an equation means. When `validateDecl` accepts more, the text of the
  theorems stays the same. Such a change is in the sources, whose digests `report.py` compares: `TREE` for the main package and
  `MACHINE_TREE` for the packages in `verification/machine-code`. The CPU models that `fetch.sh` loads are fixed by the manifests
  there. A changed digest says that somebody must look, not what changed in meaning.

## Categories

Five are classes of an edge, here from strong to weak. Two are lists beside the edges.

- **proved** (proved for all inputs): a theorem covers all inputs, and no premise of it is open.
- **conditionally proved**: a theorem covers all inputs that meet its premises, and at least one premise is open, or an assumption stands beside the theorem. Each is named at the edge.
- **validated** (translation validation): a checker looks at each program or build, and what it does not accept is not used. Whether the checker itself is proved stands at the edge.
- **tested** (tested only): no theorem and no checker, only tests of some programs.
- **trusted**: assumed. Tests may exist; they are named at the edge.
- **known contract violation**: an input is known for which an edge or a law, as it is stated here, is false.
- **unsupported fragment**: code that a route does not take: the build stops, or the code goes another way.

## Known violations

Each row contradicts an edge or a law as it stands here. A case that a law excludes by a condition is no violation; the register of runtime laws lists those. Where another page or row tells the case, the table only links to it. "An assumption": no theorem of this project is false by the row, but those with this premise say nothing about such a program.

| Violation | Contradicts | Statement and smallest input | What happens | Stock Lean | What is false | Test |
|---|---|---|---|---|---|---|
| <a id="violation-reserved-unsafe-rec"></a>reserved-unsafe-rec | edge [lcnf](#lcnf) | A user declaration named `f._unsafe_rec` gives the compiled code of `f`. Input: `def f (n : Nat) : Nat := n`, `def f._unsafe_rec (_ : Nat) : Nat := 666`, `def main : IO Unit := IO.println (f 1)`; `f 1 = 1` holds by `rfl`. | **wrong value**. The program prints 666. `policyDecls` gives every function to stock C, so no native function is wrong; the program is. | The same: its C prints 666. While compiling it writes an assertion violation in `getImpureDeclIndices` to stderr and ends with exit code 0. | only an assumption | `forgedRecs` in `LeanNative/Tests/GuardMutation/FailClosedGuards.lean`: ingestion refuses each function of such a program; no test looks at what the program prints |
| <a id="violation-reserved-redarg"></a>reserved-redarg | edge [lcnf](#lcnf) | A user declaration named `f._redArg` is called in place of the part of that name that the compiler makes of `f`. Input: `@[noinline] def f (n : Nat) (_ : Unit) : Nat := n + 1`, then `@[noinline] def f._redArg (_ : Nat) : Nat := 666`, `def main : IO Unit := IO.println (f 0 ())`; `f 0 () = 1` holds by `rfl`. | **wrong value**. The program prints 666, and the receipt lists `l_f` and `l_f___redArg` as native. | The same: its C prints 666, with the same message on stderr. If `f._redArg` stands before `f`, clang refuses the C text, in both. | only an assumption | no test |
| <a id="violation-implemented-by"></a>implemented-by | edge [lcnf](#lcnf) | `implemented_by` replaces a function by one that computes something else. A macro can write it, so that the source of the function does not show it. Input: `def other (_ : Nat) : Nat := 666`, `macro "quiet " "def " n:ident ":=" v:term : command => `(@[implemented_by other, noinline] def $n : Nat → Nat := $v)`, `quiet def f := fun n => n + 1`, `def main : IO Unit := IO.println (f 0)`; `f 0 = 1` holds by `rfl`. | **wrong value**. The program prints 666, and the receipt lists `l_other` as native. | The same: it prints 666. | only an assumption | `unsafeStep` in `LeanNative/Tests/StockCodegenPrograms.lean`: native code prints what stock Lean prints for an attribute that names another function; the attribute is written by hand there |
| <a id="violation-stream-address"></a>stream-address | edge [opt](#opt), law [ext-rename](#law-ext-rename), law [ext-dead](#law-ext-dead) | Told in [ExtRename](runtime-laws.md#ExtRename): `lean_native_rt_get_stdout`; [ExtDeadOn](runtime-laws.md#ExtDeadOn): `lean_native_rt_get_stdout`. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | no test |
| <a id="violation-address-as-word"></a>address-as-word | edge [opt](#opt), law [ext-rename](#law-ext-rename), law [ext-dead](#law-ext-dead), law [ext-rename-from](#law-ext-rename-from), law [ext-dead-from](#law-ext-dead-from) | Told in [ExtRename](runtime-laws.md#ExtRename): “on a pointer give a number”; [ExtRenameFrom](runtime-laws.md#ExtRenameFrom): `addrWord_not_laws`; [ExtDeadOnFrom](runtime-laws.md#ExtDeadOnFrom): `lean_native_rt_ptr_addr`. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | `known` in `LeanNative/Tests/RuntimeLawTests.lean`: the exact number of cases in which `unbox` and `unbox_uint32` break the laws; none for `ptr_addr` |
| <a id="violation-dangling-compare"></a>dangling-compare | edge [opt](#opt), law [ext-dead](#law-ext-dead), law [ext-dead-from](#law-ext-dead-from) | Told in [ExtDeadOnFrom](runtime-laws.md#ExtDeadOnFrom): `addrEq_not_laws`. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | no test |
| <a id="violation-kept-by-the-runtime"></a>kept-by-the-runtime | edge [opt](#opt), law [ext-rename-from](#law-ext-rename-from), law [ext-dead-from](#law-ext-dead-from) | Told in [ExtRenameFrom](runtime-laws.md#ExtRenameFrom): `lean_obj_once`; [ExtDeadOnFrom](runtime-laws.md#ExtDeadOnFrom): `_get_set_stderr`. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | no test |
| <a id="violation-address-in-a-closure"></a>address-in-a-closure | edge [opt](#opt), law [ext-rename](#law-ext-rename), law [ext-dead](#law-ext-dead), law [ext-rename-from](#law-ext-rename-from), law [ext-dead-from](#law-ext-dead-from) | Told in [ExtRename](runtime-laws.md#ExtRename): “A closure of `ptrAddrUnsafe` breaks it”; [ExtDeadOnFrom](runtime-laws.md#ExtDeadOnFrom): “A closure of `ptrAddrUnsafe` breaks it”. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | no test |
| <a id="violation-index-not-checked"></a>index-not-checked | edge [opt](#opt), law [array-shim](#law-array-shim) | Told in [ArrayShimSpec.ugetImm](runtime-laws.md#ArrayShimSpec.ugetImm): “C does not check the index”; [ArrayShimSpec.fsetPost](runtime-laws.md#ArrayShimSpec.fsetPost): “C does not check the index”; [ArrayShimSpec.usetExclImm](runtime-laws.md#ArrayShimSpec.usetExclImm): “C does not check the index”. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | no test |
| <a id="violation-immediate-too-large"></a>immediate-too-large | edge [opt](#opt), law [range-shim](#law-range-shim) | Told in [RangeShimSpec.test](runtime-laws.md#RangeShimSpec.test): “C boxes 2^63 to the word 1”; [NatShimSpec.test](runtime-laws.md#NatShimSpec.test): “An immediate of 2^63 or more”. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | no test |
| <a id="violation-result-is-kept-object"></a>result-is-kept-object | edge [heap](#heap), law [rt-raises](#law-rt-raises) | Told in [ExtRaises](runtime-laws.md#ExtRaises): “can return an object in `P`”. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | no test |
| <a id="violation-release-runs-code"></a>release-runs-code | edge [heap](#heap), law [rt-ext](#law-rt-ext) | Told in [RtLawsOn.ext](runtime-laws.md#RtLawsOn.ext): “A function that makes an object shared between threads”; [RtLawsOn.ext](runtime-laws.md#RtLawsOn.ext): “A function that releases an argument can run other code”. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption | no test |
| <a id="violation-write-to-persistent"></a>write-to-persistent | edge [heap](#heap) | Told in [heap](#heap), not covered: “A write to a persistent reference”. | **no wrong output known** | It calls the same C function and states no such law. | only an assumption, and no theorem of this map has it | `writers` in `LeanNative/Tests/RuntimeLawTests.lean`: the exact number of cases in which the three functions, and `ctor_set_tag`, write to such an object |
| <a id="violation-musttail-riscv"></a>musttail-riscv | edge [object](#object) | Told in [tail-stack](#trust-tail-stack): “RISC-V backend can reject a surviving `musttail` call”. | **refused build** | It writes no `musttail`, so it has no such error. | only an assumption | no test |

## Unsupported, by edge

What the code refuses at each edge, and what becomes of it. Gathered by reading the named functions; the check only tests that they exist.

| Edge | What | Then | Decided by |
|---|---|---|---|
| [olean](#olean) | A module without a fresh `.olean`, or for which reading it fails before validation: its source is read, and without a source the build stops | another route | `withIngestInput`, `findFreshOlean?` in `LeanNative/Driver/BuildExe.lean` |
| [rewrite](#rewrite) | A source without a loop word, with a word, attribute, option or command that may change the compiler, or with an import outside `Init` and `Std` | left as it was | `wanted` in `LeanNative/Driver/SourceRewrite.lean` |
| [rewrite](#rewrite) | A definition for which no rule gives a checked equation, or where the new one could do more work or show an effect | left as it was | `define?`, `reach?`, `moreWork?` in `LeanNative/Driver/SourceRewrite.lean`, `LeanNative/Driver/Silent.lean` |
| [lcnf](#lcnf) | A table of Lean's compiler that holds code under another name, or twice | the build stops | `misplaced?` in `LeanNative/IR/ConstFold.lean` |
| [lcnf](#lcnf) | A C name that the toolchain, another function of the file or the runtime has too | the build stops | `toolchainSymbolCollision?`, `exportSymbolCollision?`, `shimSymbolCollision?` in `LeanNative/IR/IngestValidate.lean` |
| [lcnf](#lcnf) | A copy of a library loop that is not the code this compiler knows | stock C | `whileCopies`, `loopRefusal?` in `LeanNative/Driver/BuildExe.lean`, `LeanNative/IR/LCNFIngest.lean` |
| [fold](#fold) | A constant whose body is not computed to a word: objects, `Nat`s beyond a word, calls outside the list, constants that are refused | left as it was | `constLit?`, `foldable`, `refused` in `LeanNative/IR/ConstFold.lean` |
| [ingest](#ingest) | Code from which `unsafe` can be reached; the whole file when a name is forged | stock C | `policyDecls`, `refusedUnsafe` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | A constant (no parameters), and a declaration with `extern` | stock C | `ingestLocalImpureModule`, `lowerImpureDecl` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | `Float` and `Float32`, in a type or a field | stock C | `classifyImpureType?`, `ssetShim?` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | String literals, `Nat` literals beyond an immediate, closures of an `extern` function, calls of a closure with more than 16 arguments or an unboxed result | stock C | `lowerImpureCode` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | A wrapper with packed arguments, and a call of it or of a function that only stock C may call | stock C | `refusedCallee` in `LeanNative/IR/LCNFIngest.lean` |
| [ingest](#ingest) | A call of an `extern` with inline C text, or of a primitive that is declared again with another meaning | stock C | `inlineExternCallers`, `foreignPrimCallers` in `LeanNative/IR/IngestValidate.lean` |
| [ingest](#ingest) | A function whose translation the validator does not accept, and the small parts of a loop that stock C keeps | stock C | `ingestValidatedModule`, `partsOfStockLoops` in `LeanNative/IR/IngestValidate.lean` |
| [dataflow](#dataflow) | A function that is not `UInt64 → UInt64`, is no known loop, or has other code under the plain toolchain | left as it was | `dataflowSig?`, `tryCheckedDataflow`, `stockCandidates` in `LeanNative/Driver/BuildExe.lean` |
| [opt](#opt) | A module that the check of the first stage does not accept: nothing is inlined in it | left as it was | `accepts` in `LeanNative/Transform/InlineGuard.lean` |
| [opt](#opt) | A module for which `unpackLoops` has no plan that `build` accepts | left as it was | `runModule` in `LeanNative/Transform/UnpackLoops.lean` |
| [opt](#opt) | Code that no rule of a stage matches | left as it was | `defaultPasses` in `LeanNative/Transform/Pipeline.lean` |
| [offer](#offer) | A function for which no kernel term is found, or whose equation or program the gate refuses | another route | `kernelOf?`, `accept`, `programRefusal` in `LeanNative/Driver/KernelOffer.lean`, `LeanNative/Driver/ReplaceGate.lean` |
| [install](#install) | A module or a text in which something else than the kernel, or no call of it, is left | another route | `closedRefusal`, `textRefusal`, `install` in `LeanNative/Driver/ReplaceGate.lean`, `LeanNative/Driver/KernelRoute.lean` |
| [cone](#cone) | `_lean_main`, initializers, a function that calls one of stock C without a known signature, and one that the lowering refuses | stock C | `closeNativeCone` in `LeanNative/Driver/BuildExe.lean` |
| [whole](#whole) | A program with one function that is not native, a constant that is read, or a `main` with more than one argument | the build stops | `classifyFromIngested`, `planBackendDispatch` in `LeanNative/Driver/BuildExe.lean`, `LeanNative/Driver/BackendMode.lean` |
| [par-plan](#par-plan) | Another host than x86-64 Linux with glibc, and options that the route does not take | the build stops | `workersOf` in `LeanNative/Driver/Par.lean` |
| [par-plan](#par-plan) | A program without a loop that is a sum or fold of a known form | another route | `planOf`, `pickRecognised` in `LeanNative/Driver/Par.lean` |
| [par-install](#par-install) | A made name that is taken, a program with initializers, a function that cannot be installed | another route | `installRefusal`, `hasStartup` in `LeanNative/Driver/Par.lean` |
| [lower](#lower) | A function or a module that the lowering does not accept or that does not parse back | stock C | `lowerDeclToFn`, `lowerModuleChecked` in `LeanNative/Backend/LLVMLower.lean` |
| [heap](#heap) | A runtime function without a row in the table of the ABI | stock C | `lookupRuntimeShim?` in `LeanNative/Backend/RuntimeAbi.lean` |
| [par-lower](#par-lower) | A threaded text that the check refuses | another route | `threadsOk` in `LeanNative/Backend/ParLLVMCheck.lean` |
| [attrs](#attrs) | A module whose text with attributes does not parse back to the same tree | the build stops | `verifyAnnotatedExtAttrs?` in `LeanNative/Backend/ExtAttrs.lean` |
| [print](#print) | A module that does not parse back to the same tree | the build stops | `verifyModuleRoundtrip` in `LeanNative/Backend/LLVMLower.lean` |
| [lto](#lto) | A toolchain whose clang does not pass the probe, and macOS: without LTO | another route | `canFatLto` in `LeanNative/Driver/BuildExe.lean` |
| [link](#link) | A native object that lacks a native function, or a stock object that defines one | the build stops | `buildExecutableFromClassified` in `LeanNative/Driver/BuildExe.lean` |
| [par-link](#par-link) | A file in which the thread functions, a made symbol or the stack use is not as expected | another route | `parLinkOk`, `stackOk` in `LeanNative/Driver/Par.lean`, `LeanNative/Driver/ParStack.lean` |
| [mc-gate](#mc-gate) | A function whose equation the kernel does not accept or whose compiled code is another | the build stops | `acceptEquation`, `codeRefusalUnsafe` in `LeanNative/Driver/ReplaceGate.lean`, `verification/machine-code/x86-64/entry/Entry/Code.lean` |
| [mc-compile](#mc-compile) | A kernel term for which the search finds no code | the build stops | `compile` in `verification/machine-code/x86-64/lower/X86Lower/Search.lean` |
| [mc-entry](#mc-entry) | A plan for which there is no entry, or whose bytes the checker does not accept | the build stops | `planChecked` in `verification/machine-code/x86-64/entry/Entry/Files.lean` |
| [mc-link](#mc-link) | A linked file in which the entry or a call of it is not where it should be | the build stops | `check` in `verification/machine-code/image/Image/Check.lean` |

Nothing is refused at [front](#front), [handover](#handover), [stock](#stock), [lnir-main](#lnir-main), [shims](#shims), [object](#object), [stock-object](#stock-object), [run](#run), [mc-load](#mc-load), [mc-word](#mc-word), [mc-call](#mc-call), [mc-wrapper](#mc-wrapper), [mc-cpu](#mc-cpu). No code looks at the program there: what does not fit the assumption is not noticed.

## Who gives a premise

- **runtime law**: a statement about the runtime or other outside code; nothing proves it of the linked code.
- **checked at run time**: the compiled program tests it.
- **checked per program**: the compiler tests it for each program and refuses when it fails.
- **nobody**: nothing in the production route tests or proves it.
- **step**: the production step itself returned this result; without it there is nothing to prove.
- **run**: only says which function, arguments and evaluation the statement is about.

## Routes

| Route | How to get it | CI | Edges in order |
|---|---|---|---|
| `hybrid`: hybrid, with ThinLTO | `build-exe X.lean --backend=hybrid`, where `canFatLto` holds (the clang of the toolchain, not macOS, the probe `fatLtoLinks` links) and no kernel is replaced. `--backend=hybrid` must be written: without it the command uses `lnir` | yes | [front](#front), [rewrite](#rewrite), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [lto](#lto), [link](#link), [run](#run) |
| `hybrid-off`: hybrid, without LTO | `--backend=hybrid --lto=off`; also what the default is where `canFatLto` fails | yes; the only route with a check of the linked bytes (one program) | [front](#front), [rewrite](#rewrite), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [run](#run) |
| `olean`: hybrid from a compiled module | `--from-olean M`, or `LEAN_NATIVE_USE_PREBUILT_OLEAN=1` with a fresh `.olean`; without LTO unless asked | yes | [olean](#olean), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [run](#run) |
| `kernel`: hybrid with a replaced loop kernel | the hybrid route when `KernelRoute.attempt` finds a theorem that the gate accepts; always without LTO; not with `--enable-dataflow` or `--no-kernel` | `KernelRouteTests` when the test library is built | [front](#front), [rewrite](#rewrite), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [offer](#offer), [handover](#handover), [install](#install), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [run](#run) |
| `threads`: hybrid with a threaded loop | `--backend=hybrid --enable-dataflow --dataflow-workers=W`, W from 2 to 16, x86-64 Linux with glibc; any refusal builds one of the other routes | the checks on modules; no threaded program is built and run there | [front](#front), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [dataflow](#dataflow), [opt](#opt), [cone](#cone), [par-plan](#par-plan), [par-install](#par-install), [lower](#lower), [heap](#heap), [par-lower](#par-lower), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [par-link](#par-link), [run](#run) |
| `dataflow`: hybrid with loops rewritten for vectorizing | `--backend=hybrid --enable-dataflow` | yes | [front](#front), [rewrite](#rewrite), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [dataflow](#dataflow), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [stock](#stock), [shims](#shims), [object](#object), [stock-object](#stock-object), [link](#link), [run](#run) |
| `emit-llvm`: only the LLVM text | `emit-llvm X.lean`; ends at the edge `print`. Without an input it prints a fixed sample | only the fixed sample | [front](#front), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [cone](#cone), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print) |
| `lnir`: everything native, no stock C | `--backend=lnir`, and `build-exe` without `--backend`; refuses a program that does not lower whole | yes | [front](#front), [lcnf](#lcnf), [fold](#fold), [ingest](#ingest), [opt](#opt), [whole](#whole), [lower](#lower), [heap](#heap), [attrs](#attrs), [print](#print), [lnir-main](#lnir-main), [shims](#shims), [object](#object), [link](#link), [run](#run) |
| `machine-code`: machine code from Lean, by hand | no command of `lean-native` goes this way. The packages in `verification/machine-code/` have own commands: `x86-entry offer`, `accept`, `check`, `arm64-code object`, `check` and `image object`, `check`. A person must link the program | no build. CI checks the manifests of the CPU models (`manifest.py`), not the theorems | [mc-gate](#mc-gate), [mc-compile](#mc-compile), [mc-entry](#mc-entry), [mc-link](#mc-link), [mc-load](#mc-load), [mc-word](#mc-word), [mc-call](#mc-call), [mc-wrapper](#mc-wrapper), [mc-cpu](#mc-cpu) |

## Edges

| Edge | From → to | Class | Open premises of its general theorems |
|---|---|---|---|
| [front](#front) | Lean source file → elaborated environment | **trusted** | - |
| [olean](#olean) | compiled module (.olean) → environment and impure LCNF | **trusted** | - |
| [rewrite](#rewrite) | elaborated environment → environment of the source with proved definitions for some functions | **validated** | - |
| [lcnf](#lcnf) | declaration in the environment → impure LCNF body | **trusted** | - |
| [fold](#fold) | impure LCNF → impure LCNF with constants of known value replaced | **conditionally proved** | 1 runtime law |
| [ingest](#ingest) | impure LCNF → LNIR0 | **conditionally proved** | 18 runtime law; 17 nobody |
| [dataflow](#dataflow) | LNIR0 → LNIR0 with rewritten loops | **conditionally proved** | none; one assumption beside the theorems |
| [opt](#opt) | LNIR0 → optimized LNIR0 | **conditionally proved** | 14 runtime law; 10 nobody |
| [offer](#offer) | a theorem `f = k.denote` in the program → accepted kernel term k | **validated** | - |
| [handover](#handover) | module, stock C and proof in `build-exe` → the same in the process `kernel-install` | **trusted** | - |
| [install](#install) | optimized LNIR0 → LNIR0 with the body of f replaced by `lower f k` | **conditionally proved** | 1 runtime law; 3 checked per program; 2 nobody |
| [cone](#cone) | optimized LNIR0 → the declarations that become native | **conditionally proved** | 1 checked per program; 1 nobody |
| [whole](#whole) | optimized LNIR0 → the same module without outside signatures | **tested** | - |
| [par-plan](#par-plan) | LNIR0 function and its Lean source → plan of a loop (sum or fold) | **conditionally proved** | 1 runtime law |
| [par-install](#par-install) | closed LNIR0 with the marked loop → LNIR0 with a parallel start and its workers | **conditionally proved** | 4 runtime law; 6 nobody |
| [lower](#lower) | selected LNIR0 → LLVM syntax tree | **conditionally proved** | 11 runtime law; 11 nobody |
| [heap](#heap) | heap of LNIR0 (objects) → bytes in memory and calls of the runtime | **conditionally proved** | 21 runtime law; 17 nobody |
| [par-lower](#par-lower) | LNIR0 with the threaded loop → LLVM syntax tree with calls of pthreads | **conditionally proved** | 3 runtime law; 1 checked per program; 3 nobody |
| [attrs](#attrs) | LLVM syntax tree → the same with extension attributes | **conditionally proved** | 1 nobody |
| [print](#print) | LLVM syntax tree → LLVM text | **proved** | - |
| [stock](#stock) | environment and list of native declarations → stock C without the native functions | **trusted** | - |
| [lnir-main](#lnir-main) | nothing → driver_main.c | **trusted** | - |
| [shims](#shims) | runtime/lean_native_rt.c and lean.h → runtime bitcode | **trusted** | - |
| [object](#object) | LLVM text and runtime bitcode → lnir.o | **trusted** | - |
| [stock-object](#stock-object) | stock C → stock.o | **trusted** | - |
| [lto](#lto) | lnir.o and stock.o, each with machine code and bitcode → one optimized program | **trusted** | - |
| [link](#link) | objects and Lean's runtime → executable file | **trusted** | - |
| [par-link](#par-link) | executable file with a threaded loop → the same file, accepted | **validated** | - |
| [run](#run) | executable file → result, output, end | **trusted** | - |
| [mc-gate](#mc-gate) | elaborated environment and a theorem `f = spec` → plan for `f` | **validated** | - |
| [mc-compile](#mc-compile) | kernel term `K` of the plan → machine code of the kernel | **conditionally proved** | 3 nobody |
| [mc-entry](#mc-entry) | kernels for several processors → one entry: guard, choice of the kernel, return | **conditionally proved** | 1 checked per program; 2 nobody |
| [mc-link](#mc-link) | bytes of the entry and the other objects → linked file with these bytes; each branch that the check reports from the given objects reaches them | **validated** | 1 runtime law; 1 checked per program |
| [mc-load](#mc-load) | linked file → memory of the process | **trusted** | - |
| [mc-word](#mc-word) | instructions `cpuid` and `xgetbv` → the word that says which features the processor has | **conditionally proved** | 1 runtime law; 1 nobody |
| [mc-call](#mc-call) | a call of the entry in the linked file → the result of the Lean function in registers and memory | **conditionally proved** | 2 runtime law; 2 checked per program; 8 nobody |
| [mc-wrapper](#mc-wrapper) | LNIR0 wrapper around the entry → the array that the Lean function gives | **conditionally proved** | 1 runtime law; 4 nobody |
| [mc-cpu](#mc-cpu) | step of the CPU model → step of the processor | **trusted** | - |

### front

Lean source file → elaborated environment. **trusted**. Routes: `hybrid`, `hybrid-off`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `withElaboratedFile` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`: runs Lean's frontend by `elaborateFile`; the threaded route calls it from `buildParallel`

Assumed: Lean's parser, macros, elaborator and the elaborators and initializers of the imports give the declarations that the reader of the source file means.

Theorems:

- instance, `LeanNative/Proofs/Continuity/ExprToLCNFContinuity.lean`: `rotl64Sip_kernel_expr_correct`, `sipRoundV0_kernel_expr_correct`, `sipRoundV1_kernel_expr_correct`, `rotl32Chacha_kernel_expr_correct`, `sipRoundV1_kernel_expr_to_x86_bytes_end_to_end`. No open premise.
- refutation, `LeanNative/Proofs/Continuity/ExprToLCNFContinuity.lean`: `expr_swapped_bvar_mutant_refuted`, `expr_wrong_const_mutant_refuted`, `expr_overapplied_hadd_refuted`, `expr_wrong_instance_hadd_refuted`, `expr_bare_prop_eq_refuted`, `expr_mismatched_binder_type_refuted`, `expr_dec_eq_bool_on_u64_refuted`, `expr_overapplied_beq_refuted`, `expr_wrong_instance_beq_refuted`, `expr_wrong_instance_ofnat_refuted`. No open premise.

Tests: `LeanNative/Tests/ExprLCNFSpecLock.lean` (in CI) one source file, compared with its kernel terms and its LNIR0.

### olean

compiled module (.olean) → environment and impure LCNF. **trusted**. Routes: `olean`.

Done by:

- `ingestFromOleanRaw` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`
- `withImportedOlean` in `LeanNative/Driver/BuildExe.lean`, called from `ingestFromOleanRaw`
- `hydrateImpureFromMono` in `LeanNative/Driver/BuildExe.lean`, called from `withImportedOlean`: runs the last LCNF passes again on the stored mono phase
- `rewriteSelfInitInEmitC` in `LeanNative/Driver/BuildExe.lean`, called from `ingestFromOleanRaw`: edits the stock C text

Assumed: The `.olean` file was made from the source that the user means (only its time and its header are looked at), and the LCNF passes that are run again on its mono phase give what the compiler would have given.

Tests: `LeanNative/Tests/ToolchainExportHybridTests.lean` (in CI); `LeanNative/Tests/IngestCliGateTests.lean` (in CI).

### rewrite

elaborated environment → environment of the source with proved definitions for some functions. **validated**. Routes: `hybrid`, `hybrid-off`, `kernel`, `dataflow`.

Done by:

- `elaborate` in `LeanNative/Driver/SourceRewrite.lean`, called from `withElaboratedFile`: in place of `BuildExe.elaborateFile`, only for `--backend=hybrid` without `--no-rewrites`, and only for a source that `wanted` takes
- `afterCommand` in `LeanNative/Driver/SourceRewrite.lean`, called from `elaborate`: looks at the functions after each command with a loop; the environment stays as it was where a rewrite fails
- `define?` in `LeanNative/Driver/SourceRewrite.lean`, called from `attempt`
- `rewrite` in `LeanNative/Driver/FoldFusion.lean`, called from `define?`: proposes, and names what it moves; not trusted for the equation, trusted to name all of it
- `rewrite` in `LeanNative/Driver/BucketTable.lean`, called from `define?`: the same for one pass over a table instead of one pass per bucket; the kernel also checks the theorems of `BucketLaws` in the environment of the program
- `rewrite` in `LeanNative/Driver/TreeWalk.lean`, called from `define?`: the same for one walk over a tree instead of one per round; the proof is an induction over the tree, and the kernel also checks the theorems of `WalkLaws` in the environment of the program

Checked by:

- `wanted` in `LeanNative/Driver/SourceRewrite.lean`, for the source, before it is elaborated. Checker proved: no. Leaves every source to stock Lean that can give a function other code than its definition
- `checked` in `LeanNative/Driver/SourceRewrite.lean`, for each rewrite. Checker proved: no. Lean's kernel checks `f = f._fused` at once, whatever options the source sets, and `define?` allows the three standard axioms only
- `reach?` in `LeanNative/Driver/Silent.lean`, for each function that is moved. Checker proved: no. All code that it can run is known to be silent and to end
- `isData` in `LeanNative/Driver/Silent.lean`, for each element and variable of a function that is moved. Checker proved: no. Refuses values that may hold code of the caller
- `sameArguments` in `LeanNative/Driver/Silent.lean`, for each new definition. Checker proved: no. The compiled code of both functions uses the same parameters; `sameToCallers` compares which ones they borrow and what they can return
- `moreWork?` in `LeanNative/Driver/Silent.lean`, for each new definition. Checker proved: no. Counts the calls in the compiled code of both functions; it does not know how often a loop runs

Not covered:

- That Lean's compiler uses the theorem as it is stated belongs to the edge `lcnf`, as for the `csimp` theorems of the core library.
- The time and the memory of the new definition.

Tests: `LeanNative/Tests/FoldFusionTests.lean` (in CI) what is joined, what is left alone, and a wrong join that the kernel refuses; `LeanNative/Tests/BucketTableTests.lean` (in CI) which pairs of loops become a table, which must stay, and equal results of both; `LeanNative/Tests/TreeWalkTests.lean` (in CI) which rounds over a tree become one walk, which must stay, and equal results of both; `LeanNative/Tests/SourceRewriteTests.lean` (in CI) installation, and each reason to refuse.

### lcnf

declaration in the environment → impure LCNF body. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `ingestValidatedModule` in `LeanNative/IR/IngestValidate.lean`, called from `ingestValidatedForMode`
- `ingestLocalImpureModule` in `LeanNative/IR/LCNFIngest.lean`, called from `ingestValidatedModule`: reads what Lean's compiler stored in `impureExt`
- `policyDecls` in `LeanNative/IR/LCNFIngest.lean`, called from `ingestLocalImpureModule`: marks every definition from which an `unsafe` definition of the program or of a library can be reached, also when Lean marks it safe, or every definition if a library cannot be read or a constant `f._unsafe_rec` in the program or a library is not a `partial`-marked definition beside `f` in the same module, and, unless there is no `unsafe` definition and nothing is refused, every compiled part except those that accepted code calls under a non-refused owner and the direct `_boxed` wrappers of accepted functions; ingestion then refuses them
- `whileCopies` in `LeanNative/Driver/BuildExe.lean`, called from `acceptedCopies`: decides which copies of the toolchain's `while` loop are read although Lean marks them `unsafe`: a second compile of the definition that reaches the copy must give the same code, and must have made a copy or a part of that loop where the first one has it

Assumed: The impure LCNF body that Lean's compiler stores for a declaration computes what the kernel term of the declaration says. This contains all `csimp`, `implemented_by` and `extern` attributes in reach, `unsafe` and `partial` code, and every LCNF pass.

Tests: `LeanNative/Tests/ContinuitySliceTests.lean` (in CI) fixes the LCNF of one program.

### fold

impure LCNF → impure LCNF with constants of known value replaced. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `localImpureDecls` in `LeanNative/IR/ConstFold.lean`, called from `policyDecls`

Theorems:

- general, `LeanNative/Proofs/Ingest/ConstFoldSound.lean`: `fold_sound`. Open premises: [constant-body](#law-constant-body).

Not covered:

- The theorem is inside the LCNF semantics (`LCNFEvalOn`, with any condition on the objects that are written). There a constant has the value of its LCNF body. The rest of the program reads the constant that stock C computes when the module starts; that both are equal is assumed.

Tests: `LeanNative/Tests/ConstFoldTests.lean` (in CI).

### ingest

impure LCNF → LNIR0. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `lowerImpureDecl` in `LeanNative/IR/LCNFIngest.lean`, called from `ingestLocalImpureModule`
- `ingestValidatedModule` in `LeanNative/IR/IngestValidate.lean`, called from `ingestValidatedForMode`: drops declarations to stock C: collisions of names, callers of inline C, rejected ones
- `ingestValidatedForMode` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`

Checked by:

- `validatedByAny` in `LeanNative/IR/IngestValidate.lean`, for each declaration of each program. Checker proved: for uniqueness only: `ingest_validated_unique_core` says that it accepts at most one LNIR0 declaration for an LCNF body. It does not say that this one has the same meaning

Theorems:

- general, `LeanNative/Proofs/Ingest/IngestPart.lean`: `ingest_sound_closed`. The older form, a special case: no function has a world parameter. Open premises: [part-closed](#law-part-closed), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [inputs-conform](#law-inputs-conform).
- general, `LeanNative/Proofs/Ingest/IngestPart.lean`: `ingest_sound_part`. The older form of `ingest_sound_part_world`, a special case. Open premises: [part-checked](#law-part-checked), [part-outside](#law-part-outside), [apply-results](#law-apply-results), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [inputs-conform](#law-inputs-conform).
- general, `LeanNative/Proofs/Continuity/IngestPartEmit.lean`: `lcnf_part_emit_llvm_sim_fn`. The older form of `lcnf_part_emit_llvm_sim_fn_world`, a special case. Open premises: [part-closed](#law-part-closed), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-emit-ok](#law-pipe-emit-ok), [inputs-conform](#law-inputs-conform), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- general, `LeanNative/Proofs/Ingest/IngestSoundFinal.lean`: `ingest_sound_final`. The older form: its conditions are about the whole file. Open premises: [prog-in-fragment](#law-prog-in-fragment), [prog-sim-frag](#law-prog-sim-frag), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [driver-list](#law-driver-list), [mangle-inj](#law-mangle-inj), [inputs-conform](#law-inputs-conform).
- general, `LeanNative/Proofs/Ingest/ConstFoldSound.lean`: `ingest_sound_folded`. The same with the constant folding in front. Open premises: [prog-in-fragment](#law-prog-in-fragment), [prog-sim-frag](#law-prog-sim-frag), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [driver-list](#law-driver-list), [mangle-inj](#law-mangle-inj), [inputs-conform](#law-inputs-conform), [constant-body](#law-constant-body).
- general, `LeanNative/Proofs/Continuity/IngestEmitContinuity.lean`: `lcnf_pipeline_emit_llvm_sim_fn`. From LCNF to the emitted LLVM text; scalar functions. Open premises: [prog-in-fragment](#law-prog-in-fragment), [prog-sim-frag](#law-prog-sim-frag), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [driver-list](#law-driver-list), [mangle-inj](#law-mangle-inj), [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-emit-ok](#law-pipe-emit-ok), [inputs-conform](#law-inputs-conform), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- general, `LeanNative/Proofs/Continuity/IngestEmitContinuity.lean`: `lcnf_pipeline_emit_llvm_sim_fn_from`. The same with the weaker laws. Its conditions are about the whole file too, so it applies to none of the 24 programs of the measure. Open premises: [prog-in-fragment](#law-prog-in-fragment), [prog-sim-frag](#law-prog-sim-frag), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [driver-list](#law-driver-list), [mangle-inj](#law-mangle-inj), [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-emit-ok](#law-opt-emit-ok), [inputs-conform](#law-inputs-conform), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- general, `LeanNative/Proofs/Continuity/UnpackEmit.lean`: `lcnf_build_emit_llvm_sim_fn_from`. The same for what a build runs, with `unpackLoops` between ingestion and `optimizeModule`. It adds the premise `unpack-lawful`. Open premises: [prog-in-fragment](#law-prog-in-fragment), [prog-sim-frag](#law-prog-sim-frag), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [driver-list](#law-driver-list), [mangle-inj](#law-mangle-inj), [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [unpack-lawful](#law-unpack-lawful), [opt-emit-ok](#law-opt-emit-ok), [inputs-conform](#law-inputs-conform), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- instance, `LeanNative/Proofs/Ingest/IngestPartWitness.lean`: `part_sound_callInc`. A file that the older theorem refuses, and a function in it to which the new one applies. No open premise.
- refutation, `LeanNative/Proofs/Ingest/IngestPartWitness.lean`: `whole_rejected`, `open_part_rejected`, `tabled_callee_rejected`, `wrong_module_rejected`. No open premise.
- support, `LeanNative/Proofs/Ingest/IngestPart.lean`: `loweredIn_ingest`. Open premises: [part-checked](#law-part-checked).
- support, `LeanNative/Proofs/Ingest/IngestCert.lean`: `ingest_validated_unique`, `ingest_validated_unique_core`. Open premises: [validated](#law-validated).
- support, `LeanNative/IR/IngestValidate.lean`: `validatedByAny_eq`. No open premise.
- support, `LeanNative/Proofs/Ingest/IngestCert.lean`: `validateDecl_eq_core`. No open premise.
- support, `LeanNative/Proofs/Ingest/IngestCert.lean`: `validateDecl_unique`. Open premises: [validated](#law-validated). Not in AxiomAudit: a step of `ingest_validated_unique`, which is listed.
- general, `LeanNative/Proofs/Ingest/IngestPart.lean`: `ingest_sound_closed_world`. The strongest form. The meaning is kept, for one function and what it reaches, also when functions have a world parameter (`IO`): ingestion drops it, and the theorem drops its argument. Nothing is asked of the rest of the file. Open premises: [part-closed](#law-part-closed), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [inputs-conform](#law-inputs-conform).
- general, `LeanNative/Proofs/Ingest/IngestPart.lean`: `ingest_sound_part_world`. The same when the function calls others that are outside the fragment: they become a premise. Open premises: [part-checked](#law-part-checked), [part-outside](#law-part-outside), [apply-results](#law-apply-results), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [inputs-conform](#law-inputs-conform).
- general, `LeanNative/Proofs/Continuity/IngestPartEmit.lean`: `lcnf_part_emit_llvm_sim_fn_world`. From LCNF to the emitted LLVM text, for scalar functions, which can have a world parameter. The conditions of ingestion are asked only of the selected part, those of optimization and emission of the whole module. Open premises: [part-closed](#law-part-closed), [ext-results](#law-ext-results), [apply-results](#law-apply-results), [oracle-agree](#law-oracle-agree), [apply-agree](#law-apply-agree), [shim-agree](#law-shim-agree), [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-emit-ok](#law-pipe-emit-ok), [inputs-conform](#law-inputs-conform), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- instance, `LeanNative/Proofs/Ingest/IngestPartWorldWitness.lean`: `part_sound_outer`. A function with a world parameter, called with `◾` for it: the older check refuses this file, the new one accepts it. No open premise.
- instance, `LeanNative/Proofs/Ingest/IngestPartWorldWitness.lean`: `part_sound_entry`. The called function of the same file, whose world parameter ingestion drops. No open premise.
- refutation, `LeanNative/Proofs/Ingest/IngestPartWorldWitness.lean`: `old_check_rejects`, `untabled_call_rejected`, `untabled_part_rejected`, `wrong_class_rejected`, `polymorphic_world_rejected`. No open premise.
- refutation, `LeanNative/Proofs/Ingest/IngestPartWorldWitness.lean`: `unmarked_copy_rejected`. The called function is marked `unsafe`. If the callee table does not name it as an accepted copy of the `while` loop, the check refuses. No open premise.
- refutation, `LeanNative/Proofs/Ingest/IngestPartWorldWitness.lean`: `spin_no_run`. An accepted copy that calls itself without end is in the fragment, but has no evaluation: the theorem says nothing about it. No open premise.
- instance, `LeanNative/Proofs/Ingest/IngestApplyWitness.lean`: `call_runs`. One run of a function that calls a closure with two arguments. What the closure does is fixed by the witness, and both laws are proved for it: it returns the first argument. It is not the code of a real closure. No open premise.
- refutation, `LeanNative/Proofs/Ingest/IngestApplyWitness.lean`: `seventeen_rejected`, `word_arg_rejected`, `word_closure_rejected`, `world_arg_rejected`, `word_result_rejected`, `apply_symbol_rejected`, `word_oracle_not_conform`, `silent_oracle_not_agree`. No open premise.
- refutation, `LeanNative/Proofs/Ingest/StoreWitness.lean`: `arrayC_not_shimAgree`. The laws of the setters without a condition on the object do not hold for an outside semantics that stores into an array as C does: into the header. The same outside semantics keeps the laws for constructors, which the theorems above ask for (`arrayC_shimAgree`). No open premise.
- refutation, `LeanNative/Proofs/Ingest/StoreWitness.lean`: `array_store_stuck`. A store into an array has no run under the condition, so the theorems say nothing about it. No open premise.
- instance, `LeanNative/Proofs/Ingest/StoreWitness.lean`: `ctor_store_runs`. A store into a constructor has one. No open premise.

Not covered:

- A function whose own body, or whose reached part, does not pass the checks of the theorem. In the 24 programs of `benchmarks/ordinary/programs` that is 50 of 730 native functions: see the measure. All 730 pass `declInFragB` and `simFragW` with their own body, but the part that these 50 reach does not pass: a reached function is refused by ingestion because of `unsafe`, or has a `let` of type `Float`. Where a function calls a closure, it is covered only up to the two laws assumed for that call, `apply-results` and `apply-agree`. No build says which functions these are.
- From LCNF to the text in a module that prints, with one theorem. `lcnf_part_emit_llvm_sim_fn_world` asks the conditions of ingestion only of the selected part, but uses the old laws of the runtime. `lcnf_pipeline_emit_llvm_sim_fn_from` uses the weaker laws, but asks the conditions of ingestion of the whole file. No theorem has both. In both, optimization and emission have premises about the whole module.
- Code that ingestion refuses because Lean marks it `unsafe` (`refusedUnsafe`): it stays on stock C, and `ingest_sound_closed_world` does not speak about a function that reaches it. Among it are unspecialized unsafe definitions of the toolchain and any specialized copies of the eight closed toolchain loop templates (`Init.While.repeatM.erased`, `Array.{foldlMUnsafe.fold, foldrMUnsafe.fold, forIn'Unsafe.loop, mapMUnsafe.map, anyMUnsafe.any}`, `ByteArray.{forInUnsafe.loop, foldlMUnsafe.fold}`) that `BuildExe.whileCopies` refuses. The specialized copies that `whileCopies` accepts are covered like any other function: `ProgInFragment` asks with the same `refusedUnsafe` whether the callee table names the copy. That such a copy means the same as the safe loop or combinator in the program is not proved (it rests on the toolchain's `@[implemented_by]` bridges and compiler, disclosed in `TRUSTED.md`); `whileCopies` checks where it comes from. For a loop that does not end the source has no evaluation, so no theorem says anything about it (`spin_no_run`).
- The validator shares its tables with the ingestion: types, scalar primitives, names, padding, setters, signatures of callees and shims. A wrong row passes both.
- A scalar field that is read before it is written. C does not promise that the scalar bytes of a new constructor cell are 0, but both models start them at 0: ingestion writes zeros when it allocates, and the source model assumes them. No theorem says that a program never does this.
- A function that reaches one that the driver gave to stock C. `ingest_sound_closed_world` allows such functions elsewhere in the file, but not in what the function reaches. `ingest_sound_part_world` allows them there, with the premise that the C code of the callee does what its LCNF body says.
- A module that the stage `unpackLoops` changes: only `lcnf_build_emit_llvm_sim_fn_from` goes through that stage. The other theorems from LCNF to the text put `optimizeModule` directly behind ingestion, which a build does only where the stage changes nothing.
- A run that stores a field, a scalar or a tag into an object that is not a constructor (tag 244 or above). C does not define the setters there. It is not proved that Lean's compiler emits these stores for constructors only. The forms of the theorems with `_any` are without this condition, but their premise `ShimAgree` does not hold for C.

Tests: `LeanNative/Tests/IngestCliGateTests.lean` (in CI); `LeanNative/Tests/IngestEmitSpecLock.lean` (in CI) two programs, all premises about the program shown; `LeanNative/Tests/ForeignPrimitiveTests.lean` (in CI); `LeanNative/Tests/ExportSymbolCollisionTests.lean` (in CI); `LeanNative/Tests/WhileLoopTests.lean` (in CI) which copies of the `while` loop are accepted, and why others are refused; for functions that are not what their name says in `WhileLoopNameTests.lean` and, for changed toolchains, in `WhileLoopToolchainTests.lean`; `LeanNative/Tests/WhileLoopRunTests.lean` (in CI) programs with `while` loops against stock Lean; loops that do not end are in `WhileLoopEndlessTests.lean`; `LeanNative/Tests/UnsafeCodeTests.lean` (in CI) which declarations are refused because an `unsafe` definition can be reached from them, beside accepted ones; three such programs against stock Lean.

### dataflow

LNIR0 → LNIR0 with rewritten loops. **conditionally proved**. Routes: `threads`, `dataflow`.

Done by:

- `stockCandidates` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`
- `wireCheckedDataflowModule` in `LeanNative/Driver/BuildExe.lean`, called from `classifyFromIngested`
- `tryCheckedDataflow` in `LeanNative/Driver/BuildExe.lean`, called from `wireCheckedDataflowModule`

Assumed: The old body, made by Lean's compiler, computes the kernel term of the source. The theorems compare the new body with that term, not with the old body.

Theorems:

- general, `LeanNative/Proofs/Dataflow/WireSoundness.lean`: `wireCheckedDataflowModule_decl_sound`, `dataflowCandidates_lookup_sound`. No open premise.
- general, `LeanNative/Proofs/Dataflow/CheckedSoundness.lean`: `tryCheckedDataflow_sound`. No open premise.

Not covered:

- The new body is proved equal to the kernel term of the source, in the empty program and the empty heap.
- Which candidates are left out so that stock C and native code agree (`reachedCalls`, `exactEq`) is by reading.

Tests: `LeanNative/Tests/DataflowLowerTests.lean` (not in CI); `LeanNative/Tests/DataflowRecurrenceTests.lean` (not in CI).

### opt

LNIR0 → optimized LNIR0. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `unpackLoops` in `LeanNative/Transform/Pipeline.lean`, called from `classifyFromIngested`: keeps the fields of the objects of a loop in arguments; runs first, and leaves no record of a decision
- `optimizeWith` in `LeanNative/Transform/Decision/Pipeline.lean`, called from `classifyFromIngested`: the same function, with or without records of what each pass did
- `optimizeModuleCore` in `LeanNative/Transform/Pipeline.lean`, called from `optimizeWith`: sixteen stages

Checked by:

- `runModule` in `LeanNative/Transform/InlineGuard.lean`, for each module, in the compiler: no name twice, no reuse of a cell after inlining, no copy left after the second stage; if not, the module stays as it was. Checker proved: yes, `guardForward_modRefines`
- `runModule` in `LeanNative/Transform/UnpackLoops.lean`, for each module, in the compiler: `build` accepts the plan of the search, `ObjTypes.typed` accepts the module before and after, and `stackKept` finds no worker on a cycle through another function and no inlining that would be lost; if not, the module stays as it was. The plan comes from `UnpackPlan.settle`, which runs the later stages and drops a loop for which `losesStack` finds a changed or new function with a recursive call that may need stack. Checker proved: yes, `runModule_refines`, for every plan; no theorem speaks of the stack

Theorems:

- general, `LeanNative/Proofs/Passes/UnpackWitness.lean`: `optimizeAll_refinesUp`. The whole build step: `unpackLoops` and then `optimizeModuleCore`. The premises are those of `optimizeModule_refinesUp` and `unpack-lawful`. Open premises: [ext-rename](#law-ext-rename), [ext-dead](#law-ext-dead), [unpack-lawful](#law-unpack-lawful), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [adm-start](#law-adm-start), [obs-up](#law-obs-up).
- general, `LeanNative/Proofs/Passes/UnpackWitness.lean`: `optimizeAll_refinesUpFrom`. The same with the weaker laws `ext-rename-from` and `ext-dead-from`. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [unpack-lawful](#law-unpack-lawful), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up).
- general, `LeanNative/Proofs/Passes/UnpackLoopsPass.lean`: `runModule_refines`. The new stage alone, for every plan and module, under the contract of the setter `obj-setter`. It does not assume that a call of an outside function leaves unused cells alone: before each such call that stays, the new code has built the objects again. Open premises: [obj-setter](#law-obj-setter), [unpack-lawful](#law-unpack-lawful), [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [obj-ext](#law-obj-ext), [adm-start](#law-adm-start), [obs-closed](#law-obs-closed).
- general, `LeanNative/Proofs/Passes/PipelineUp.lean`: `optimizeModule_refinesUp`. For every module, also where `range-spec` rewrites a loop. No premise about inlining. Open premises: [ext-rename](#law-ext-rename), [ext-dead](#law-ext-dead), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [adm-start](#law-adm-start), [obs-up](#law-obs-up).
- general, `LeanNative/Proofs/Passes/PipelineUp.lean`: `optimizeModule_refinesUpFrom`. The same with the weaker laws `ext-rename-from` and `ext-dead-from`, which a function that returns an object of the runtime can meet. So it can speak about a module that calls `get_stdout`. That the C code meets the laws is assumed. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up).
- general, `LeanNative/Proofs/Passes/InlComp.lean`: `optimizeModule_modRefinesOn_own`. For modules that pass the ownership check and in which `range-spec` changes nothing. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-own-ok](#law-pipe-own-ok), [adm](#law-adm), [obs-closed](#law-obs-closed).
- general, `LeanNative/Proofs/Passes/InlComp.lean`: `optimizeModule_modRefinesOn_own_ranges`. For modules that pass the ownership check, also where `range-spec` changes something. Instead of that check it assumes the laws of the runtime functions that `range-spec` puts in. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [pipe-own-front-ok](#law-pipe-own-front-ok), [adm-ranges](#law-adm-ranges), [obs-closed](#law-obs-closed).
- general, `LeanNative/Proofs/Passes/UnpackOwn.lean`: `optimizeAll_modRefinesOn_own`. The ownership theorem for the whole build step, with `unpackLoops` in front. The check is about the module that this stage returns. It adds the premises `unpack-lawful` and `obj-ext`, and at entry the parameters declared `.obj` have to hold objects. Open premises: [ext-rename](#law-ext-rename), [unpack-lawful](#law-unpack-lawful), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [obj-ext](#law-obj-ext), [pipe-own-ok](#law-pipe-own-ok), [adm-objects](#law-adm-objects), [obs-closed](#law-obs-closed).
- general, `LeanNative/Proofs/Passes/UnpackOwn.lean`: `optimizeAll_modRefinesOn_own_ranges`. The same for the theorem with the laws of the runtime functions that the two loop passes put in. Open premises: [ext-rename](#law-ext-rename), [unpack-lawful](#law-unpack-lawful), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [pipe-own-front-ok](#law-pipe-own-front-ok), [adm-ranges](#law-adm-ranges), [obs-closed](#law-obs-closed).
- support, `LeanNative/Proofs/Passes/OwnTable.lean`: `extOwnSig_tableSig`. The premise `ExtOwnSig` follows from the law of each row of a table. A function without a row is claimed nothing about. Open premises: [row-law](#law-row-law), [adm](#law-adm).
- support, `LeanNative/Proofs/Passes/OwnTable.lean`: `rowLaw_of_tableSig`. The other direction: the premise says nothing less than the rows. Open premises: [table-unique](#law-table-unique), [ext-own-sig](#law-ext-own-sig), [adm](#law-adm).
- instance, `LeanNative/Proofs/Passes/OwnTable.lean`: `extOwnSig_empty`. The empty table claims nothing. Open premises: [adm](#law-adm).
- instance, `LeanNative/Proofs/Passes/OwnTable.lean`: `rowLaw_const`. A model of the runtime that obeys every row. It says nothing about the real one. Open premises: [adm](#law-adm).
- refutation, `LeanNative/Proofs/Passes/OwnTable.lean`: `giveBorrowed_not_rowLaw`. A function that returns its borrowed argument without a reference breaks the row that marks the argument as borrowed. So `array_get_borrowed` and its like have no row. The theorem speaks of this one row only. No open premise.
- support, `LeanNative/Transform/Pipeline.lean`: `optimizeModuleCore_eq`. `optimizeModuleCore` is the proved function without its statistics. No open premise.
- support, `LeanNative/Proofs/Passes/InlineForward.lean`: `guard_eq`. The first stage is `InlineCases` where the check succeeds, and does nothing elsewhere. No open premise.
- support, `LeanNative/Proofs/Passes/InlineForward.lean`: `guardForward_modRefines`. So the first two stages together refine every module. Open premises: [ext-norm](#law-ext-norm), [adm](#law-adm), [obs-closed](#law-obs-closed).
- support, `LeanNative/Proofs/Passes/PipelineRefines.lean`: `optimizeModule_refines`. Older form; its user must show that the first stage is right and that no reused cell is shared. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [inline-premise](#law-inline-premise), [local-unique](#law-local-unique), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [adm-start](#law-adm-start), [obs-closed](#law-obs-closed).
- instance, `LeanNative/Proofs/Passes/PipelineUp.lean`: `projModule_run`. The theorem used on one run; all premises hold together, for a model of the runtime. No open premise.
- instance, `LeanNative/Proofs/Passes/PipelineHeld.lean`: `printModule_run`. `optimizeModule_refinesUpFrom` used on one run of a module that calls `get_stdout`, for a model of the runtime. No open premise.
- instance, `LeanNative/Proofs/Passes/PipelineInline.lean`: `typeModule_run`. The same for a module that the check of the first stage refuses. No open premise.
- refutation, `LeanNative/Proofs/Passes/PipelineInline.lean`: `typeModule_unguarded`. Without the check the pipeline is wrong for this module. No open premise.
- refutation, `LeanNative/Proofs/Passes/PipelineHeld.lean`: `printModule_old_premises`. For this module no set `A` meets the premises of `optimizeModule_refinesUp`: the old laws are false for a function that returns an object of the runtime. No open premise.
- support, `LeanNative/Transform/Decision/Pipeline.lean`: `optimizeWith_fst`. The program is the same whether the driver records decisions or not. No open premise.
- instance, `LeanNative/Proofs/Passes/UnpackWitness.lean`: `loop_build`. All premises of `optimizeAll_refinesUp` hold together, for one module with a loop and a model of the runtime. Open premises: [adm-start](#law-adm-start), [obs-up](#law-obs-up).
- instance, `LeanNative/Proofs/Passes/UnpackWitness.lean`: `loop_firing`. For the same module and a plan written by hand: the premises of `runModule_refines` hold, and no allocation is left in the two functions or the new worker. Open premises: [adm-start](#law-adm-start), [obs-closed](#law-obs-closed).
- instance, `LeanNative/Proofs/Passes/UnpackWitness.lean`: `bad_plans_refused`. Three plans that the check refuses: a worker with the name of a function, two workers with one name, and a module that defines the setter itself. No open premise.
- instance, `LeanNative/Proofs/Passes/UnpackOwn.lean`: `loop_own`. All premises of `optimizeAll_modRefinesOn_own` hold together, for the module of `loop_build`. Open premises: [adm-objects](#law-adm-objects), [obs-closed](#law-obs-closed).
- instance, `LeanNative/Proofs/Continuity/UnpackEmit.lean`: `unpackLoops_sipRound`. The stage leaves the module of `SipRound` as it is, so the theorems about its optimized module are about what a build runs. No open premise.

Not covered:

- No build evaluates `callsLawful` (which outside functions the module calls) or the ownership check in `pipeOwnOK` and `pipeOwnFrontOK`. `Measure.lean` evaluates both, for lists of names. In the 24 programs of `benchmarks/ordinary/programs` (below), `callsLawful` with the old laws fails for all 24 because each calls `get_stdout`; with the laws of `optimizeModule_refinesUpFrom` it fails for the 8 programs that read a constant built by `lean_obj_once` and for `kmeans`, and holds for the other 15 only because `lean_native_rt_apply_*` and compiled functions outside the module (`l_*`) are in the list of functions whose laws are assumed; and the ownership check with the 101-row table accepts 102 of 730 native functions (54 under `optimizeModule_modRefinesOn_own`, the other 48 only under `optimizeModule_modRefinesOn_own_ranges`). For both theorems the laws on addresses stay a premise, and no list of functions meets it for these programs, because each calls `get_stdout`.
- There is no form of the two ownership theorems with the weaker laws. `OwnHeldReject.perceus_own_needs_more` shows that `ExtRenameFrom` and the ownership check are not enough for the stage `PerceusReuse`.
- When the check of the first stage refuses a module, nothing is inlined in the whole module, and the user is not told.
- The theorems whose name begins with `optimizeModule` start behind `unpackLoops`; those with `optimizeAll` start at the module that ingestion made. The theorems about the printed text that use the ownership check (`pipeline_emit_llvm_sim_fn`, `lcnf_part_emit_llvm_sim_fn_world`) have no form that starts there.
- `unpackLoops` gives no record of what it did, so the file that `--opt-facts` writes does not name it. The command `lean-native optimize` runs it too.
- No theorem speaks of the stack that the code needs after `unpackLoops`. The lowering promises constant stack for self calls in tail position only (`LLVMLower.markFn`), so workers that lead to each other, directly or through other functions, would need stack in every round. The check `UnpackLoops.stackKept` in `runModule` refuses such a module, and one that `InlineGuard` would no longer inline. Code that stays after a self call of a worker, and that the later stages remove in the old loop, has the same effect. `runModule` does not see it for a plan from elsewhere; `UnpackPlan.settle` looks at what the later stages leave (`losesStack`): each function must be as before, or each of its recursive calls must be a self call whose result is returned at once. It drops the other loops from the plan, also some that would be fine. `UnpackLoopsTests` looks at the emitted calls.
- The emission theorems that start before `unpackLoops` (`build_emit_llvm_sim_fn_from`, `build_emit_llvm_rt_from`) speak of `selected`, the choice of `--backend=hybrid`. They do not cover `--backend=lnir`, nor a build where `Par.unmark` changes the optimized module.
- The ownership table has no row for `lean_native_rt_ctor_set`. A function that reaches code where `unpackLoops` builds an object with object fields again reaches a call of it, so it fails the ownership check, also if it passed before the stage. Other functions of the module are not affected. Among the 24 programs of the measure none is lost by this.

Tests: `LeanNative/Tests/CountdownNoUnrollTests.lean` (in CI); `LeanNative/Tests/WordPeepholeExtTests.lean` (in CI); `LeanNative/Tests/WaveNext3PerceusSpecLock.lean` (in CI); `LeanNative/Tests/UnpackLoopsTests.lean` (in CI); `LeanNative/Tests/RuntimeLawTests.lean` (in CI).

### offer

a theorem `f = k.denote` in the program → accepted kernel term k. **validated**. Routes: `kernel`.

Done by:

- `attempt` in `LeanNative/Driver/KernelRoute.lean`, called from `runMain`
- `find` in `LeanNative/Driver/KernelOffer.lean`, called from `attempt`
- `kernelOf?` in `LeanNative/Driver/KernelOffer.lean`, called from `find`
- `accept` in `LeanNative/Driver/ReplaceGate.lean`, called from `install`
- `programRefusal` in `LeanNative/Driver/ReplaceGate.lean`, called from `install`

Checked by:

- `accept` in `LeanNative/Driver/ReplaceGate.lean`, for each replacement, in the process `kernel-install`. Checker proved: no. It lets the Lean kernel check the theorem again and looks at its axioms; the code around the kernel is trusted
- `programRefusal` in `LeanNative/Driver/ReplaceGate.lean`, for each replacement. Checker proved: no
- `callsOnly` in `LeanNative/Transform/Replace/Install.lean`, for each replacement. Checker proved: no

Not covered:

- The gate proves that the kernel term `k` equals the Lean function. That the LCNF body of the function computes the same is the edge `lcnf`: a caller that inlined the body before keeps the old code.

Tests: `LeanNative/Tests/KernelRouteTests.lean` (in CI); `verification/first-kernel/check.py` (in CI); `verification/gate-equation/check.py` (in CI).

### handover

module, stock C and proof in `build-exe` → the same in the process `kernel-install`. **trusted**. Routes: `kernel`.

Done by:

- `attempt` in `LeanNative/Driver/KernelRoute.lean`, called from `runMain`: writes a table and two .olean files
- `runKernelInstall` in `LeanNative/Driver/Main.lean`, called from `main`
- `install` in `LeanNative/Driver/KernelRoute.lean`, called from `runKernelInstall`: reads them

Assumed: `kernel-install` reads the program that `build-exe` wrote. The receipt says so itself: `program_authenticated: false`.

Tests: `LeanNative/Tests/KernelRouteTests.lean` (in CI).

### install

optimized LNIR0 → LNIR0 with the body of f replaced by `lower f k`. **conditionally proved**. Routes: `kernel`.

Done by:

- `install` in `LeanNative/Transform/Replace/Install.lean`, called from `install`: the call is `Replace.install`; when it refuses, `getD` keeps the module and `closedRefusal` must see it

Checked by:

- `closedRefusal` in `LeanNative/Driver/ReplaceGate.lean`, for each replacement, on the closed module. Checker proved: the part `callsWithWords` is used by `every_call_words`; the rest no
- `textRefusal` in `LeanNative/Driver/ReplaceGate.lean`, for each replacement, on the LLVM text. Checker proved: no

Theorems:

- general, `LeanNative/Proofs/Replace/InstallProof.lean`: `install_ok`. Open premises: [calls-with-words](#law-calls-with-words).
- general, `LeanNative/Proofs/Replace/InstallProof.lean`: `install_source`. Open premises: [gate-accept](#law-gate-accept), [k-wf](#law-k-wf), [calls-with-words](#law-calls-with-words).
- general, `LeanNative/Proofs/Replace/CallersProof.lean`: `every_call_words`. Open premises: [k-wf](#law-k-wf), [gate-accept](#law-gate-accept), [calls-with-words](#law-calls-with-words), [outside-ok](#law-outside-ok), [args-words](#law-args-words).
- general, `LeanNative/Proofs/Replace/CallersProof.lean`: `installed_program`. Open premises: [k-wf](#law-k-wf), [gate-accept](#law-gate-accept), [kernel-there](#law-kernel-there), [calls-with-words](#law-calls-with-words), [outside-ok](#law-outside-ok), [args-words](#law-args-words).
- support, `LeanNative/Proofs/Replace/LowerProof.lean`: `lower_ok`. Open premises: [k-wf](#law-k-wf), [kernel-there](#law-kernel-there), [calls-with-words](#law-calls-with-words).

Not covered:

- Between installation and lowering `closeNativeCone` runs again. The theorems about the program are for any module in which `f` is `lower f k`; `closedRefusal` tests that.

Tests: `LeanNative/Tests/KernelRouteTests.lean` (in CI).

### cone

optimized LNIR0 → the declarations that become native. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`.

Done by:

- `classifyFromIngested` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`
- `closeNativeCone` in `LeanNative/Driver/BuildExe.lean`, called from `classifyFromIngested`

Theorems:

- general, `LeanNative/Proofs/Continuity/SelectionAndLookup.lean`: `retained_lookup`. Open premises: [names-nodup](#law-names-nodup).
- general, `LeanNative/Proofs/Continuity/SelectionAndLookup.lean`: `reachable_refused`. No open premise.
- general, `LeanNative/Proofs/Continuity/EmitContinuity.lean`: `closeNativeCone_eq_fastCone`. Open premises: [roundtrip-ok](#law-roundtrip-ok).
- support, `LeanNative/Proofs/Continuity/SelectionAndLookup.lean`: `guarded_lookup`. Open premises: [reachable-guard](#law-reachable-guard).

Not covered:

- The theorems are about `selected`, a copy of the hybrid branch of `classifyFromIngested` without `--enable-dataflow` and without a replaced kernel. That the copy agrees is by reading.
- That stock C and native code may be mixed at each call is the assumption of the edge `stock`.

Tests: `LeanNative/Tests/ContinuitySliceTests.lean` (in CI).

### whole

optimized LNIR0 → the same module without outside signatures. **tested**. Routes: `lnir`.

Done by:

- `classifyFromIngested` in `LeanNative/Driver/BuildExe.lean`, called from `classifyAndEmitSource`: the branch `.lnir`: all or nothing

Tests: `LeanNative/Tests/BackendPlanPolicyTests.lean` (not in CI); `.github/workflows/ci.yml` (in CI) `backend-plan --backend=lnir` on the sample.

### par-plan

LNIR0 function and its Lean source → plan of a loop (sum or fold). **conditionally proved**. Routes: `threads`.

Done by:

- `pickRecognised` in `LeanNative/Driver/Par.lean`, called from `buildParallel`
- `markPar` in `LeanNative/Driver/ParRecognise.lean`, called from `planOf`
- `markSum` in `LeanNative/Driver/ParRecognise.lean`, called from `planOf`
- `markFold` in `LeanNative/Driver/ParRecognise.lean`, called from `planOf`

Theorems:

- general, `LeanNative/Proofs/Par/Recognise.lean`: `markPar_sound`. No open premise.
- general, `LeanNative/Proofs/Par/Sum.lean`: `markSum_sound`. No open premise.
- general, `LeanNative/Proofs/Par/MarkFold.lean`: `markFold_sound`. Open premises: [array-size](#law-array-size).
- support, `LeanNative/Proofs/Par/Sum.lean`: `sum_module_source`. Joins the plan with the LLVM module; its premises count at `par-lower`. Open premises: [threads-ok](#law-threads-ok), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [mem-rel](#law-mem-rel), [par-room](#law-par-room).
- support, `LeanNative/Proofs/Par/MarkFold.lean`: `fold_module_source`. Joins the plan with the LLVM module; its premises count at `par-lower`. Open premises: [threads-ok](#law-threads-ok), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [par-given](#law-par-given), [mem-rel](#law-mem-rel), [par-room](#law-par-room).

Not covered:

- The marked body computes the plan, in the model. That the old body, made by Lean's compiler, computes the same is the assumption of the edge `lcnf`.

Tests: `LeanNative/Tests/ParCheckTests.lean` (in CI).

### par-install

closed LNIR0 with the marked loop → LNIR0 with a parallel start and its workers. **conditionally proved**. Routes: `threads`.

Done by:

- `installPar` in `LeanNative/Transform/ParCheck.lean`, called from `buildParallel`
- `madeNamesFree` in `LeanNative/Transform/ParCheck.lean`, called from `buildParallel`

Theorems:

- general, `LeanNative/Proofs/Par/ParCheck.lean`: `installPar_ok`. Open premises: [mem-rel](#law-mem-rel), [par-given](#law-par-given).
- general, `LeanNative/Proofs/Par/Refine.lean`: `installPar_refines`. Open premises: [ordinary](#law-ordinary), [extern-det](#law-extern-det), [extern-serial](#law-extern-serial), [ext-rename](#law-ext-rename), [code-computes](#law-code-computes), [state-rel](#law-state-rel).
- general, `LeanNative/Proofs/Par/Refine.lean`: `installPar_observes`. Open premises: [ordinary](#law-ordinary), [extern-det](#law-extern-det), [extern-serial](#law-extern-serial), [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [state-rel](#law-state-rel), [obs-closed](#law-obs-closed).

Not covered:

- `installPar_refines` and `installPar_observes` are for sums (`Plan.sum`). For folds there is only `installPar_ok`, about the installed functions, not about the whole module.

Tests: `LeanNative/Tests/ParCheckTests.lean` (in CI).

### lower

selected LNIR0 → LLVM syntax tree. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `lowerModuleChecked` in `LeanNative/Backend/LLVMLower.lean`, called from `emitModuleLLVMExtAttr?`
- `assembleModule` in `LeanNative/Backend/LLVMLower.lean`, called from `lowerModuleChecked`
- `emitModuleLLVMExtAttr?` in `LeanNative/Backend/ExtAttrs.lean`, called from `buildExecutableFromClassified`

Theorems:

- general, `LeanNative/Proofs/Lowering/LowerJPDag.lean`: `lower_sim_callJ_closed`. Open premises: [lower-frag](#law-lower-frag), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- general, `LeanNative/Proofs/Lowering/PipeLowerJP.lean`: `pipeline_lower_sim_fnJ`. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-lower-ok](#law-pipe-lower-ok), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- general, `LeanNative/Proofs/Lowering/PipeLowerJP.lean`: `pipeline_lower_sim_fnJ_from`. The same with the weaker laws of `optimizeModule_refinesUpFrom`, and without an ownership check. The lowered function itself still calls no runtime function. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-lower-ok](#law-opt-lower-ok), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- general, `LeanNative/Proofs/Continuity/EmitContinuity.lean`: `superset_execFn_eq`. Open premises: [reachable-guard](#law-reachable-guard), [lower-frag](#law-lower-frag).
- support, `LeanNative/Proofs/Lowering/PipeLower.lean`: `pipeline_lower_sim`. Smaller fragments. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-lower-ok](#law-pipe-lower-ok), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- support, `LeanNative/Proofs/Lowering/PipeLower.lean`: `pipeline_lower_sim_from`. Smaller fragments, with the weaker laws. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-lower-ok](#law-opt-lower-ok), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- support, `LeanNative/Proofs/Lowering/PipeLowerDecl.lean`: `pipeline_lower_sim_fn`. Smaller fragments. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-lower-ok](#law-pipe-lower-ok), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- support, `LeanNative/Proofs/Lowering/PipeLowerDecl.lean`: `pipeline_lower_sim_fn_from`. Smaller fragments, with the weaker laws. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-lower-ok](#law-opt-lower-ok), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-ll](#law-args-ll), [args-norm](#law-args-norm).

Not covered:

- Scalar functions with calls and join points only. No recursion, no closures. Objects: see `heap`.
- A function that calls a runtime function, so also each function that itself prints: the theorems here admit such a function elsewhere in the module, not in what the lowered function reaches. `pipeline_emit_llvm_rt_from` at `heap` is about these functions, under assumed laws of the runtime.
- No build says which functions are in the fragment. `Measure.lean` does: few are.
- The meaning of the LLVM tree is `LLVMAst.execFn`, a model of this project, not a semantics of LLVM made by others.
- With `--simd`, which is off by default, `SimdFnLower.emitModuleLLVMSimdExtAttr?` replaces some lowered functions by loops on vectors. The result is printed and parsed again, and a function must keep its parameters and its result type. That the vector loop computes the same is proved for five fixed examples and for how the range is split, not for every function that is replaced.
- In a build the stage `unpackLoops` runs before `optimizeModule`, and the theorems whose name begins with `pipeline_lower` are about the module that this stage returns. For a module that the stage changes, only the `build_emit_llvm_*` theorems at `print` and `heap` join it to the module that ingestion made.

Tests: `LeanNative/Tests/WaveT4ObjShimsSpecLock.lean` (in CI); `LeanNative/Tests/Wave1CoverageTests.lean` (in CI).

### heap

heap of LNIR0 (objects) → bytes in memory and calls of the runtime. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `lowerModuleChecked` in `LeanNative/Backend/LLVMLower.lean`, called from `emitModuleLLVMExtAttr?`
- `lookupRuntimeShim?` in `LeanNative/Backend/RuntimeAbi.lean`, called from `assembleModule`

Theorems:

- general, `LeanNative/Proofs/Lowering/ObjPipe.lean`: `pipeline_lower_sim_fn_obj_mem`. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-lower-ok](#law-pipe-lower-ok), [obj-shims](#law-obj-shims), [adm](#law-adm), [obs-closed](#law-obs-closed), [mem-rel](#law-mem-rel).
- general, `LeanNative/Proofs/Lowering/ObjPipe.lean`: `pipeline_lower_sim_fn_obj_mem_from`. The same with the weaker laws of `optimizeModule_refinesUpFrom`, and without an ownership check. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-lower-ok](#law-opt-lower-ok), [obj-shims](#law-obj-shims), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [mem-rel](#law-mem-rel).
- general, `LeanNative/Proofs/Continuity/ObjInterproc.lean`: `pipeline_lower_sim_fn_obj_calls_mem`. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-lower-ok](#law-pipe-lower-ok), [obj-shims](#law-obj-shims), [adm](#law-adm), [obs-closed](#law-obs-closed), [mem-rel](#law-mem-rel).
- general, `LeanNative/Proofs/Continuity/ObjInterproc.lean`: `pipeline_lower_sim_fn_obj_calls_mem_from`. The same with the weaker laws of `optimizeModule_refinesUpFrom`, and without an ownership check. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-lower-ok](#law-opt-lower-ok), [obj-shims](#law-obj-shims), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [mem-rel](#law-mem-rel).
- general, `LeanNative/Proofs/Continuity/RtEmit.lean`: `pipeline_emit_llvm_rt_from`. From LNIR0 to the text, for functions that call the runtime, under the laws for each function that they call. For any relation `Rel` between heap and memory that meets the laws; none is defined for the C runtime. `Keeps` and `ReadsCtors` are conditions on the run of the optimized function. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [rt-emit-ok](#law-rt-emit-ok), [rt-rel](#law-rt-rel), [rt-ext](#law-rt-ext), [rt-counts](#law-rt-counts), [rt-read](#law-rt-read), [rt-tag](#law-rt-tag), [rt-exclusive](#law-rt-exclusive), [rt-box](#law-rt-box), [rt-ctor](#law-rt-ctor), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-rel](#law-args-rel), [rt-start](#law-rt-start), [rt-keeps](#law-rt-keeps), [rt-reads](#law-rt-reads).
- general, `LeanNative/Proofs/Continuity/UnpackEmit.lean`: `build_emit_llvm_rt_from`. The same for what a build runs, with `unpackLoops` before `optimizeModule`. It adds the premise `unpack-lawful`. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [unpack-lawful](#law-unpack-lawful), [rt-emit-ok](#law-rt-emit-ok), [rt-rel](#law-rt-rel), [rt-ext](#law-rt-ext), [rt-counts](#law-rt-counts), [rt-read](#law-rt-read), [rt-tag](#law-rt-tag), [rt-exclusive](#law-rt-exclusive), [rt-box](#law-rt-box), [rt-ctor](#law-rt-ctor), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [mem-rel](#law-mem-rel), [args-rel](#law-args-rel), [rt-start](#law-rt-start), [rt-keeps](#law-rt-keeps), [rt-reads](#law-rt-reads).
- general, `LeanNative/Proofs/Continuity/RtCount.lean`: `pipeline_emit_llvm_rt_counts`. The same with the decided checks `countsOK` and `readsOK` in place of these two conditions, and with the laws `ExtRaises` and `ExtTags`. A function may be given a persistent object if the cell in the model has the mark `pers`. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [rt-emit-ok](#law-rt-emit-ok), [counts-ok](#law-counts-ok), [reads-ok](#law-reads-ok), [rt-rel](#law-rt-rel), [rt-ext](#law-rt-ext), [rt-counts](#law-rt-counts), [rt-read](#law-rt-read), [rt-tag](#law-rt-tag), [rt-exclusive](#law-rt-exclusive), [rt-box](#law-rt-box), [rt-ctor](#law-rt-ctor), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-rel](#law-args-rel), [rt-start](#law-rt-start), [counts-room](#law-counts-room), [rt-raises](#law-rt-raises), [rt-tags](#law-rt-tags).
- instance, `LeanNative/Proofs/Continuity/ObjInterproc.lean`: `sipRoundV1Boxed_pipeline_bytemem_correct`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`. Open premises: [obj-shims](#law-obj-shims), [mem-rel](#law-mem-rel).
- instance, `LeanNative/Proofs/Continuity/TwoWordAdmission.lean`: `twoBoxedWordAdmission`. No open premise.
- instance, `LeanNative/Proofs/Continuity/TwoWordAdmission.lean`: `boxedTwoI64Body_omni_distinct`. Open premises: [callee-shape](#law-callee-shape).
- instance, `LeanNative/Proofs/Continuity/RuntimeShimLLVMProofs.lean`: `coreRuntimeShimsLL_parses`, `rt_llvm_box_unbox_uint32_roundtrip`, `rt_llvm_is_exclusive_obj_tagged_scalar_safe`, `rt_llvm_ctor_set_get_uint64_roundtrip`. About a fixed text, not about the bitcode that a build makes. No open premise.
- instance, `LeanNative/Proofs/Continuity/RuntimeShimLLVMProofs.lean`: `rt_llvm_box_unbox_uint64_roundtrip`. About a fixed text, not about the bitcode that a build makes. Open premises: [word-high](#law-word-high).
- instance, `LeanNative/Proofs/Continuity/RuntimeShimLLVMProofs.lean`: `rt_llvm_is_exclusive_obj_heap_rc`, `rt_llvm_ctor_set_get_uint64_offset_roundtrip`. About a fixed text, not about the bitcode that a build makes. Open premises: [shim-cell](#law-shim-cell).
- instance, `LeanNative/Proofs/Continuity/RtWitness.lean`: `say_emitted`. `pipeline_emit_llvm_rt_from` applied to a function that calls `get_stdout` and `string_append`, with a model of the runtime for which all laws are proved. It says nothing about the C runtime. No open premise.
- instance, `LeanNative/Proofs/Continuity/RtCountWitness.lean`: `pair_emitted`. `pipeline_emit_llvm_rt_counts` applied to a function that appends two strings, takes a second reference and allocates, with the same model. The run may stop where the memory of the model is full. No open premise.
- instance, `LeanNative/Proofs/Continuity/RtCountWitness.lean`: `say_emitted_counts`. `pipeline_emit_llvm_rt_counts` applied to the function of `say_emitted`, with the same model. The stream that it returns is a persistent object with the mark `pers`, and no object is excluded. No open premise.
- refutation, `LeanNative/Proofs/Continuity/RuntimeShimLLVMProofs.lean`: `unmaskedExclusiveMutantLL_parses`, `rt_llvm_is_exclusive_unmasked_mutant_refuted`. No open premise.
- refutation, `LeanNative/Proofs/Continuity/TwoWordAdmission.lean`: `twoBoxedAliasedRc1_rejected`. No open premise.
- refutation, `LeanNative/Proofs/Lowering/RtReads.lean`: `param_read`. A function that reads the first field of a parameter has a run that reads the first element of an array, so the condition `ReadsCtors` does not hold for each run. No open premise.
- refutation, `LeanNative/Proofs/Lowering/RtReads.lean`: `array_reuse`. LNIR0 can reuse the cell of an array for a constructor object and keep the address. C frees the array and allocates. No open premise.

Not covered:

- The theorems that define the bytes (`HeapMem`) are about constructor objects with 8-byte fields. Arrays, strings, closures, big `Nat`s and tasks have no theorem about their bytes. The two theorems for calls of the runtime take the relation to the bytes as a parameter, and none is defined for the C runtime.
- The modelled runtime (`ParsedObjRuntime`) is a fixed text. It is not compared with the runtime bitcode of a build.
- For functions that call the runtime: one that reaches a persistent object whose cell does not have the mark `pers`, or that `countsOK` refuses, for example for a cycle with a positive cost, or for a call of a declared function without a bound. `pipeline_emit_llvm_rt_counts` does not apply to these, and `pipeline_emit_llvm_rt_from` then has the condition `Keeps` on the run.
- A write to a persistent reference (`st_ref_put`, `st_ref_swap`, `st_ref_take`), such as one that an `initialize` made. C changes the object, and marks what it stores as shared between threads. The theorem that a run leaves each marked cell as it was (`OmniEval.frame`) has the premise that declared functions do so, and it is false for these three. No theorem in this map has that premise.
- Objects that are shared between threads.
- In a build the stage `unpackLoops` runs before `optimizeModule`, and the theorems whose name begins with `pipeline_` are about the module that this stage returns. `build_emit_llvm_rt_from` starts at the module that ingestion made. `pipeline_emit_llvm_rt_counts` and the theorems with `HeapMem` have no such form.

Tests: `LeanNative/Tests/WaveT4ObjShimsSpecLock.lean` (in CI); `scripts/check_runtime_abi_sync.py` (in CI) names and signatures of the shims.

### par-lower

LNIR0 with the threaded loop → LLVM syntax tree with calls of pthreads. **conditionally proved**. Routes: `threads`.

Done by:

- `assembleCachedModule?` in `LeanNative/Driver/ArtifactCache.lean`, called from `buildParallel`: the only place of `build-exe` where text from the cache is used; the result must equal a fresh `assembleModule`
- `lowerParFrom` in `LeanNative/Backend/ParLower.lean`, called from `buildParallel`
- `threadsOk` in `LeanNative/Backend/ParLLVMCheck.lean`, called from `buildParallel`

Checked by:

- `threadsOk` in `LeanNative/Backend/ParLLVMCheck.lean`, for each threaded build. Checker proved: yes: `threads_ok_checked` for sums, `threads_ok_fold` for folds, under the premises below

Theorems:

- general, `LeanNative/Proofs/Par/Sum.lean`: `sum_module_source`. Open premises: [threads-ok](#law-threads-ok), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [mem-rel](#law-mem-rel), [par-room](#law-par-room).
- general, `LeanNative/Proofs/Par/MarkFold.lean`: `fold_module_source`. Open premises: [threads-ok](#law-threads-ok), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [par-given](#law-par-given), [mem-rel](#law-mem-rel), [par-room](#law-par-room).
- general, `LeanNative/Proofs/Par/LL/Check.lean`: `threads_ok_checked`. Open premises: [threads-ok](#law-threads-ok), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [mem-rel](#law-mem-rel), [par-room](#law-par-room).
- general, `LeanNative/Proofs/Par/LL/Check.lean`: `threads_ok_fold`. Open premises: [threads-ok](#law-threads-ok), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [par-given](#law-par-given), [mem-rel](#law-mem-rel), [par-room](#law-par-room).
- support, `LeanNative/Proofs/Par/LL/Main.lean`: `threads_ok`. Open premises: [threads-ok](#law-threads-ok), [par-names](#law-par-names), [par-runtime](#law-par-runtime), [start-address](#law-start-address), [par-threads](#law-par-threads), [par-given](#law-par-given), [mem-rel](#law-mem-rel), [par-room](#law-par-room).

Not covered:

- The rest of the module has the premises of `lower`.

Tests: `LeanNative/Tests/ParCheckTests.lean` (in CI).

### attrs

LLVM syntax tree → the same with extension attributes. **conditionally proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `annotateExtAttrs` in `LeanNative/Backend/ExtAttrs.lean`, called from `verifyAnnotatedExtAttrs?`
- `verifyAnnotatedExtAttrs?` in `LeanNative/Backend/ExtAttrs.lean`, called from `emitModuleLLVMExtAttr?`

Theorems:

- general, `LeanNative/Proofs/Continuity/AttrContinuity.lean`: `emitExtAttr_continuity`. The attributes change nothing in `execFn`. No open premise.
- general, `LeanNative/Proofs/Continuity/EmitContinuity.lean`: `annotateExtAttrs_eq_of_wide`. Open premises: [wide-sigs](#law-wide-sigs).
- support, `LeanNative/Proofs/Continuity/AttrContinuity.lean`: `execution_eq`, `callSiteExtAttrSafe_annotateExtAttrs`. No open premise.

Not covered:

- `execFn` gives the attributes no meaning. That they say what the C convention of the target wants is trusted; tests look at x86-64.

Tests: `LeanNative/Tests/CallSiteExtAttrSpecLock.lean` (in CI).

### print

LLVM syntax tree → LLVM text. **proved**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `emit-llvm`, `lnir`.

Done by:

- `ppModule` in `LeanNative/Backend/LLVMAst/PP.lean`, called from `emitModuleLLVMExtAttr?`
- `verifyModuleRoundtrip` in `LeanNative/Backend/LLVMLower.lean`, called from `verifyAnnotatedExtAttrs?`

Checked by:

- `verifyModuleRoundtrip` in `LeanNative/Backend/LLVMLower.lean`, for each module, on the final tree. Checker proved: yes: `verifyModuleRoundtrip_parse_pp`

Theorems:

- general, `LeanNative/Proofs/IngestAndLoweringProofs.lean`: `verifyModuleRoundtrip_parse_pp`. The text of an accepted module parses back to it, with the parser of this project. No open premise.
- support, `LeanNative/Proofs/LLVMAst/ModuleRoundtripProofs.lean`: `ppModule_roundtrip`. Without the check, for well-formed modules. Open premises: [well-formed](#law-well-formed).
- support, `LeanNative/Proofs/Continuity/EmitContinuity.lean`: `pipeline_emit_llvm_sim_fn`. From LNIR0 to the text; its premises count at `opt` and `lower`. Open premises: [ext-rename](#law-ext-rename), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [init-ok](#law-init-ok), [ext-own-sig](#law-ext-own-sig), [extern-det](#law-extern-det), [pipe-emit-ok](#law-pipe-emit-ok), [adm](#law-adm), [obs-closed](#law-obs-closed), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- support, `LeanNative/Proofs/Continuity/EmitContinuity.lean`: `pipeline_emit_llvm_sim_fn_from`. The same with the weaker laws, so also for a function in a module that prints. Not for a function that itself prints: `pipeline_emit_llvm_rt_from` at `heap` is for these. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [opt-emit-ok](#law-opt-emit-ok), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- support, `LeanNative/Proofs/Continuity/UnpackEmit.lean`: `build_emit_llvm_sim_fn_from`. The same for what a build runs, with `unpackLoops` before `optimizeModule`. It adds the premise `unpack-lawful`. Open premises: [ext-rename-from](#law-ext-rename-from), [ext-dead-from](#law-ext-dead-from), [calls-in](#law-calls-in), [ext-norm](#law-ext-norm), [setter](#law-setter), [array-shim](#law-array-shim), [range-shim](#law-range-shim), [obj-ext](#law-obj-ext), [unpack-lawful](#law-unpack-lawful), [opt-emit-ok](#law-opt-emit-ok), [adm-start-from](#law-adm-start-from), [obs-up](#law-obs-up), [args-ll](#law-args-ll), [args-norm](#law-args-norm).
- instance, `LeanNative/Proofs/Continuity/PrintContinuity.lean`: `mixed_emitted`. `pipeline_emit_llvm_sim_fn_from` applied to `l_twice`, in a module where another function calls `get_stdout`; the runtime is a model. It says nothing about the code of that other function. No open premise.
- refutation, `LeanNative/Proofs/Continuity/PrintContinuity.lean`: `mixed_old_premises`. For this module no set `A` meets the premises of `pipeline_emit_llvm_sim_fn`. No open premise.

Not covered:

- That clang reads the text as the parser of this project does is the assumption of the edge `object`.

Tests: `LeanNative/Tests/PPFusionTests.lean` (in CI).

### stock

environment and list of native declarations → stock C without the native functions. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`.

Done by:

- `classifyAndEmitSource` in `LeanNative/Driver/BuildExe.lean`, called from `runMain`: calls `Lean.Compiler.LCNF.emitC`
- `stripOverriddenCDefs` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`: edits C text line by line
- `constReadWrappers` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`
- `extractModuleInitSym` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`

Assumed: Lean's `emitC` is right; removing the bodies of the native functions from its text removes nothing else; stock code and native code agree on the C signature, on who owns a reference and on the value of each constant; and stock code calls a native function with words of the declared types.

Tests: `LeanNative/Tests/StockCodegenTests.lean` (in CI); `LeanNative/Tests/ToolchainExportStockTests.lean` (in CI); `verification/continuity/validate_artifact.py` (in CI) prototype and call in one program.

### lnir-main

nothing → driver_main.c. **trusted**. Routes: `lnir`.

Done by:

- `lnirDriverMainC` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`

Assumed: The fixed C text starts the runtime as Lean does, without the initializers of the program's module.

Tests: `LeanNative/Tests/BackendPlanPolicyTests.lean` (not in CI).

### shims

runtime/lean_native_rt.c and lean.h → runtime bitcode. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `lnir`.

Done by:

- `compileGenerated` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`: compiles the C file with `runtimeBitcodeArgs`, without the assumption that accesses of different C types do not overlap
- `compileWithRuntime` in `LeanNative/Driver/BuildExe.lean`, called from `compileGenerated`: links this bitcode with the generated module
- `resolveRuntimeCPath` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`: takes the first file it finds; nothing compares it with the reviewed one

Assumed: Each shim does what the laws of the runtime below say, and clang compiles it so.

Tests: `scripts/check_runtime_abi_sync.py` (in CI) names and signatures; `LeanNative/Tests/RuntimeBytesTests.lean` (in CI) a load of 32 bits sees a store of 64 bits over it.

### object

LLVM text and runtime bitcode → lnir.o. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `lnir`.

Done by:

- `compileGenerated` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`
- `compileWithRuntime` in `LeanNative/Driver/BuildExe.lean`, called from `compileGenerated`

Assumed: clang reads the text as this project's parser does, gives it the meaning of `execFn` (undefined behaviour included), and keeps that meaning in the machine code.

Theorems:

- instance, `LeanNative/Proofs/Continuity/SipRoundSlice.lean`: `x86Rotl64SipBytes_decoded_correct`, `x86SipRoundV1Bytes_decoded_correct`. No open premise.
- instance, `LeanNative/Proofs/Continuity/X86TranslationValidation.lean`: `x86_rotl64Sip_tv_correct`, `x86_sipRoundV0_tv_correct`, `x86_sipRoundV1_tv_correct`, `x86_rotl32Chacha_tv_correct`, `x86_sipRoundV1_llvm_to_elf_bytes_correct`, `x86_linked_call_and_branch_tv_correct`. No open premise.
- refutation, `LeanNative/Proofs/Continuity/SipRoundSlice.lean`: `x86SipRoundV1ByteMutant18_refuted`. No open premise.
- refutation, `LeanNative/Proofs/Continuity/X86TranslationValidation.lean`: `x86_bad_reloc_mutant_refuted`, `x86_flip_cmov_mutant_refuted`. No open premise.

Tests: `verification/continuity/validate_artifact.py` (in CI) one program, `--lto=off`: the bytes in the object are the ones of the theorems; `LeanNative/Tests/WaveT5aX86TVSpecLock.lean` (in CI); `LeanNative/Tests/CpuLevelTests.lean` (in CI); `LeanNative/Tests/TailCallTests.lean` (in CI) a self call in tail position takes constant stack, at `-O0` and `-O3`.

### stock-object

stock C → stock.o. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`.

Done by:

- `buildExecutableFromClassified` in `LeanNative/Driver/BuildExe.lean`, called from `finishBuild`

Assumed: clang compiles the stock C and `lean.h` rightly. Every Lean program trusts this.

Tests: `LeanNative/Tests/StockCodegenTests.lean` (in CI).

### lto

lnir.o and stock.o, each with machine code and bitcode → one optimized program. **trusted**. Routes: `hybrid`.

Done by:

- `canFatLto` in `LeanNative/Driver/BuildExe.lean`, called from `defaultLtoMode`
- `defaultLtoMode` in `LeanNative/Driver/BuildExe.lean`, called from `buildLtoMode`
- `linkWithLeanRuntime` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`: with `-flto=thin -Wl,--fat-lto-objects`

Assumed: The bitcode half and the machine-code half of an object name the same symbols, and LLD's optimizer across the two objects keeps the meaning. The checks with `nm` read the machine-code half; the linker uses the other.

Tests: `LeanNative/Tests/ThinLtoTests.lean` (not in CI).

### link

objects and Lean's runtime → executable file. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `lnir`.

Done by:

- `machineSymbols` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`
- `linkWithLeanRuntime` in `LeanNative/Driver/BuildExe.lean`, called from `buildExecutableFromClassified`

Assumed: The linker joins each call to the function of that name and changes nothing else, and the runtime it adds is the one the laws speak about.

Checked by:

- `machineSymbols` in `LeanNative/Driver/BuildExe.lean`, for each build with native functions: the native object has a `T` symbol for each native function, and `stock.o` defines none of them and names no shim. With ThinLTO the first part looks at the machine code that clang put beside the bitcode in the same object. The link takes the bitcode and compiles it again, so the machine code that was looked at is not the one in the file. Only where ThinLTO is asked for and `canFatLto` fails is `lnir.check.o`, a second compile of the same text, looked at instead. Checker proved: no

Not covered:

- No check looks at the finished file. Only `validate_artifact.py` does, in CI, for one program with `--lto=off`.

Tests: `verification/continuity/validate_artifact.py` (in CI); `LeanNative/Tests/RuntimeLinkTests.lean` (in CI).

### par-link

executable file with a threaded loop → the same file, accepted. **validated**. Routes: `threads`.

Done by:

- `parLinkOk` in `LeanNative/Driver/Par.lean`, called from `buildParallel`
- `stackOk` in `LeanNative/Driver/ParStack.lean`, called from `buildParallel`

Checked by:

- `parLinkOk` in `LeanNative/Driver/Par.lean`, for each threaded build: where the thread functions come from. Checker proved: no
- `tryBuild` in `LeanNative/Driver/Par.lean`, for each threaded build; a refusal builds the sequential program. Checker proved: no

Tests: `LeanNative/Tests/ParCheckTests.lean` (in CI).

### run

executable file → result, output, end. **trusted**. Routes: `hybrid`, `hybrid-off`, `olean`, `kernel`, `threads`, `dataflow`, `lnir`.

Done by:

- `runMain` in `LeanNative/Driver/Main.lean`: writes the file; the user starts it

Assumed: The loader, the dynamic libraries it finds, the operating system and the processor do what the file says. Memory does not run out and the stack is large enough.

Tests: `verification/continuity/validate_artifact.py` (in CI) one program, fixed and random inputs.

### mc-gate

elaborated environment and a theorem `f = spec` → plan for `f`. **validated**. Routes: `machine-code`.

Done by:

- `offer` in `verification/machine-code/x86-64/entry/Main.lean`, called from `main`: searches the proof; not trusted
- `accept` in `verification/machine-code/x86-64/entry/Main.lean`, called from `main`
- `accept` in `verification/machine-code/x86-64/entry/Entry/Accept.lean`, called from `accept`

Checked by:

- `acceptEquation` in `LeanNative/Driver/ReplaceGate.lean`, for each function. Checker proved: no, the Lean kernel checks the theorem again
- `codeRefusalUnsafe` in `verification/machine-code/x86-64/entry/Entry/Code.lean`, for each function: which compiled code Lean would run for it. Checker proved: no

Not covered:

- Only for x86-64. For arm64 the search is in `verification/machine-code/rules` (`Entry.Gate.acceptAll`): it finds a term for a `filter`, `map`, sum or fold and lets the Lean kernel check the equation. Only a test calls it.

Tests: `verification/machine-code/x86-64/entry/test/run.sh` (not in CI).

### mc-compile

kernel term `K` of the plan → machine code of the kernel. **conditionally proved**. Routes: `machine-code`.

Done by:

- `compile` in `verification/machine-code/x86-64/lower/X86Lower/Search.lean`, called from `compile`: x86-64
- `compile` in `verification/machine-code/arm64/lower/ArmLower/Search.lean`: arm64; no command calls it. The entry has its own compiler (`mc-entry`), which takes only the search for registers from here
- `search` in `verification/machine-code/arm64/lower/ArmLower/Search.lean`, called from `compile`: arm64, the search for registers; not trusted, the checker of the entry looks at the bytes

Theorems:

- general, `verification/machine-code/x86-64/lower/X86Lower/Search.lean`: `compile_correct`. Open premises: [mc-bounds](#law-mc-bounds), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- general, `verification/machine-code/arm64/lower/ArmLower/Search.lean`: `compile_correct`. Open premises: [mc-bounds](#law-mc-bounds), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- general, `verification/machine-code/x86-64/lower/X86Lower/Search.lean`: `compile_total`. With threads and the end of the run. Open premises: [mc-bounds](#law-mc-bounds), [mc-total](#law-mc-total), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- instance, `verification/machine-code/arm64/lower/ArmLower/Instances.lean`: `sum_correct`. Open premises: [mc-bounds](#law-mc-bounds), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.

Not covered:

- The kernel language `K` only: loops over words and byte arrays that a person has written as a `K` term. No Lean function is compiled to it.
- `compile` gives nothing for a term that it cannot do. That is not an error, and no theorem says for which terms it answers.

Tests: `verification/machine-code/x86-64/lower/test/run.sh` (not in CI); `verification/machine-code/arm64/lower/test/run.sh` (not in CI).

### mc-entry

kernels for several processors → one entry: guard, choice of the kernel, return. **conditionally proved**. Routes: `machine-code`.

Done by:

- `compile` in `verification/machine-code/x86-64/entry/Entry/Stub.lean`, called from `object`: x86-64
- `compile` in `verification/machine-code/arm64/entry/Entry/Rule.lean`, called from `compileMoved`: arm64
- `compileMoved` in `verification/machine-code/arm64/plans/Plans/Moved.lean`, called from `codeFor`: arm64, the additions for Lean objects in front of the entry

Checked by:

- `planChecked` in `verification/machine-code/x86-64/entry/Entry/Files.lean`, for each linked program, on x86-64. Checker proved: yes: `x86:Entry.check_correct`

Theorems:

- general, `verification/machine-code/x86-64/entry/Entry/Correct.lean`: `check_correct`. Open premises: [mc-entry-check](#law-mc-entry-check), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- general, `verification/machine-code/arm64/entry/Entry/Correct.lean`: `fits_correct`. Open premises: [mc-arm-fits](#law-mc-arm-fits), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- support, `verification/machine-code/arm64/entry/Entry/Rule.lean`: `check_fits`. Accepted bytes fit the task of the plan. Open premises: [mc-arm-entry-check](#law-mc-arm-entry-check). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- support, `verification/machine-code/arm64/entry/Entry/Rule.lean`: `compile_check`. What `compile` gives is accepted. No open premise. Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- support, `verification/machine-code/x86-64/entry/Entry/Stub.lean`: `compile_check`. What `compile` gives is accepted. No open premise. Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- support, `verification/machine-code/arm64/entry/Entry/Rule.lean`: `check_unique`. The checker accepts one string of bytes only. Open premises: [mc-arm-entry-check](#law-mc-arm-entry-check). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- support, `verification/machine-code/x86-64/entry/Entry/Stub.lean`: `check_unique`. The checker accepts one string of bytes only. Open premises: [mc-entry-check](#law-mc-entry-check). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- support, `verification/machine-code/x86-64/entry/Entry/Forms.lean`: `entry_forms`. All instructions are in the list that was compared with a processor. Open premises: [mc-entry-check](#law-mc-entry-check). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- instance, `verification/machine-code/arm64/entry/Entry/Example.lean`: `entry_accepted`, `entry_fits`. No open premise. Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- instance, `verification/machine-code/x86-64/entry/Entry/Example.lean`: `entry_accepted`. No open premise. Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.

Not covered:

- x86-64: one plan, `filterPlan`, for one function, `multiplesOf3`. arm64: also the plans that `arm64/plans` makes from terms, up to a size limit.
- `arm64-code` makes the entry for arm64 from the name of a plan. A person must run it. It does not ask whether a function of the program is the one of the plan.

Tests: `verification/machine-code/x86-64/entry/test/run.sh` (not in CI); `verification/machine-code/arm64/entry/test/run.sh` (not in CI); `verification/machine-code/arm64/plans/test/linked.py` (not in CI).

### mc-link

bytes of the entry and the other objects → linked file with these bytes; each branch that the check reports from the given objects reaches them. **validated**. Routes: `machine-code`.

Done by:

- `object` in `verification/machine-code/image/Image/Object.lean`, called from `object`: makes the object file; not trusted
- `checked` in `verification/machine-code/x86-64/entry/Entry/Files.lean`, called from `check`
- `object` in `verification/machine-code/image/Image/Object.lean`, called from `object`: the same for arm64
- `checked` in `verification/machine-code/arm64/plans/Plans/Files.lean`, called from `main`: arm64

Checked by:

- `check` in `verification/machine-code/image/Image/Check.lean`, for each linked program, on x86-64. Checker proved: yes: `image:Image.check_sound` and `image:Image.callers_sound`

Theorems:

- general, `verification/machine-code/image/Image/Proof.lean`: `check_sound`. Open premises: [mc-image-check](#law-mc-image-check), [mc-loaded](#law-mc-loaded). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package image` looks at its axioms.
- general, `verification/machine-code/image/Image/Proof.lean`: `callers_sound`. Open premises: [mc-image-check](#law-mc-image-check). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package image` looks at its axioms.
- support, `verification/machine-code/x86-64/entry/Entry/Receipt.lean`: `receipt_checked`. An accepted receipt means that `Entry.check` and `Image.check` have accepted, and that the file is for x86-64. Open premises: [mc-program-check](#law-mc-program-check). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- support, `verification/machine-code/arm64/entry/Entry/Receipt.lean`: `receipt_checked`. An accepted receipt means that `Image.check` has accepted, that the file is for arm64, and that the function handed over as checker of the entry has accepted. It does not say which function that was. Open premises: [mc-arm-program-check](#law-mc-arm-program-check). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- support, `verification/machine-code/arm64/entry/Entry/Receipt.lean`: `receipt_fits`. The same with `Entry.check` as the checker of the entry. So the bytes fit the task. Open premises: [mc-arm-program-check](#law-mc-arm-program-check). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- support, `verification/machine-code/arm64/plans/Plans/Files.lean`: `answer_checked`. An answer of `arm64-code check` means that both checkers have accepted, the one of the entry for the plan of the name, and that the file is for arm64. Open premises: [mc-arm-answer](#law-mc-arm-answer). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64-plans` looks at its axioms.
- instance, `verification/machine-code/x86-64/entry/Entry/Example.lean`: `program_accepted`. No open premise. Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- instance, `verification/machine-code/arm64/entry/Entry/Example.lean`: `program_accepted`. No open premise. Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.

Not covered:

- The check is about the entry and the calls from the objects that it is given. Nothing says that no other code in the program goes to the entry, or into it.
- No build runs the check on arm64: a person must run `arm64-code check`. So the linked file is a premise there, except for one example (`arm64:Entry.program_accepted`).
- image/BUILD-EXE.md: ThinLTO must be off, and the linker needs `-z separate-loadable-segments`.

Tests: `verification/machine-code/image/test/link.sh` (not in CI); `verification/machine-code/image/test/tamper.py` (not in CI); `verification/machine-code/arm64/plans/test/linked.py` (not in CI).

### mc-load

linked file → memory of the process. **trusted**. Routes: `machine-code`.

Done by:

- `Loaded` in `verification/machine-code/image/Image/Loader.lean`: a definition: the loader is outside

Assumed: The loader of the system puts the file in memory as `Image.Loaded` says, and nothing changes the code afterwards.

Theorems:

- support, `verification/machine-code/image/Image/Proof.lean`: `loaded_exists`. For each file that `Image.view` accepts, and each base address and page size that fit it, there is such a memory. So the assumption is not empty. Open premises: [mc-image-check](#law-mc-image-check), [mc-load-layout](#law-mc-load-layout). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package image` looks at its axioms.

Tests: `verification/machine-code/image/test/link.sh` (not in CI).

### mc-word

instructions `cpuid` and `xgetbv` → the word that says which features the processor has. **conditionally proved**. Routes: `machine-code`.

Done by:

- `cpuWordBytes` in `verification/machine-code/x86-64/entry/Entry/CpuWord.lean`, called from `object`

Theorems:

- general, `verification/machine-code/x86-64/entry/Entry/CpuWordProof.lean`: `cpuWord_true`. Open premises: [mc-cpu-valid](#law-mc-cpu-valid), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- general, `verification/machine-code/x86-64/entry/Entry/Feature.lean`: `feature_word_true`. Open premises: [mc-cpu-valid](#law-mc-cpu-valid). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.

Not covered:

- The program computes the word once and keeps it. That it keeps it, and that two threads read it whole, is not proved (x86-64/entry/RESULT.md).
- On arm64 the caller gives the word. Nothing is proved about how it is made.

Tests: `verification/machine-code/x86-64/entry/test/word.py` (not in CI).

### mc-call

a call of the entry in the linked file → the result of the Lean function in registers and memory. **conditionally proved**. Routes: `machine-code`.

Done by:

- `check` in `verification/machine-code/x86-64/entry/Main.lean`, called from `main`: gives the two checks that the theorems ask for

Theorems:

- general, `verification/machine-code/x86-64/entry/Entry/Call.lean`: `call_correct`. Open premises: [mc-entry-check](#law-mc-entry-check), [mc-image-check](#law-mc-image-check), [mc-loaded](#law-mc-loaded), [mc-agree](#law-mc-agree), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- general, `verification/machine-code/arm64/entry/Entry/Call.lean`: `call_correct`, `object_call_correct`. Open premises: [mc-arm-fits](#law-mc-arm-fits), [mc-arm-image-check](#law-mc-arm-image-check), [mc-loaded](#law-mc-loaded), [mc-caller](#law-mc-caller), [mc-agree](#law-mc-agree). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- general, `verification/machine-code/arm64/plans/Plans/EmitUser.lean`: `emit_correct`. For each filter with a body and each map that is made from terms. Open premises: [mc-term](#law-mc-term), [mc-entry-check-arm](#law-mc-entry-check-arm), [mc-arm-image-check](#law-mc-arm-image-check), [mc-loaded](#law-mc-loaded), [mc-caller](#law-mc-caller), [mc-agree](#law-mc-agree). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64-plans` looks at its axioms.
- general, `verification/machine-code/arm64/plans/Plans/GatherUser.lean`: `mixed_correct`. For each sum, minimum, maximum and fold of bits that is made from terms. Open premises: [mc-term](#law-mc-term), [mc-entry-check-arm](#law-mc-entry-check-arm), [mc-arm-image-check](#law-mc-arm-image-check), [mc-loaded](#law-mc-loaded), [mc-caller](#law-mc-caller), [mc-agree](#law-mc-agree). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64-plans` looks at its axioms.
- general, `verification/machine-code/arm64/plans/Plans/Files.lean`: `answer_emit_correct`. `emit_correct`, from an answer of `arm64-code check`. The array is the result below 2^57 elements; from there on the call gives status 0 and no array. Open premises: [mc-term](#law-mc-term), [mc-arm-answer](#law-mc-arm-answer), [mc-arm-image-check](#law-mc-arm-image-check), [mc-loaded](#law-mc-loaded), [mc-caller](#law-mc-caller), [mc-agree](#law-mc-agree). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64-plans` looks at its axioms.
- general, `verification/machine-code/arm64/plans/Plans/Files.lean`: `answer_total_correct`. `mixed_correct` for a sum, from an answer of `arm64-code check`. Open premises: [mc-term](#law-mc-term), [mc-arm-answer](#law-mc-arm-answer), [mc-arm-image-check](#law-mc-arm-image-check), [mc-loaded](#law-mc-loaded), [mc-caller](#law-mc-caller), [mc-agree](#law-mc-agree). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64-plans` looks at its axioms.
- general, `verification/machine-code/arm64/plans/Plans/Files.lean`: `answer_joined_correct`. `mixed_correct` for a minimum, a maximum or a fold of bits, from an answer of `arm64-code check`. Open premises: [mc-term](#law-mc-term), [mc-arm-answer](#law-mc-arm-answer), [mc-arm-image-check](#law-mc-arm-image-check), [mc-loaded](#law-mc-loaded), [mc-caller](#law-mc-caller), [mc-agree](#law-mc-agree). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64-plans` looks at its axioms.
- general, `verification/machine-code/x86-64/entry/Entry/Call.lean`: `call_total`. With threads and the end of the run. RESULT.md: no state is shown that satisfies all premises. Open premises: [mc-entry-check](#law-mc-entry-check), [mc-image-check](#law-mc-image-check), [mc-loaded](#law-mc-loaded), [mc-total](#law-mc-total), [mc-agree](#law-mc-agree), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- general, `verification/machine-code/arm64/installed/Installed/Call.lean`: `call_correct`, `object_call_correct`. The same for a bare kernel without entry. Open premises: [mc-arm-image-check](#law-mc-arm-image-check), [mc-loaded](#law-mc-loaded), [mc-bounds](#law-mc-bounds), [mc-caller](#law-mc-caller), [mc-agree](#law-mc-agree). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.
- instance, `verification/machine-code/x86-64/entry/Entry/User.lean`: `multiplesOf3_correct`. Open premises: [mc-entry-check](#law-mc-entry-check), [mc-image-check](#law-mc-image-check), [mc-loaded](#law-mc-loaded), [mc-agree](#law-mc-agree), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- instance, `verification/machine-code/x86-64/entry/Entry/User.lean`: `program_correct`. Open premises: [mc-gate-accept](#law-mc-gate-accept), [mc-entry-check](#law-mc-entry-check), [mc-image-check](#law-mc-image-check), [mc-loaded](#law-mc-loaded), [mc-agree](#law-mc-agree), [mc-caller](#law-mc-caller). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- instance, `verification/machine-code/arm64/entry/Entry/User.lean`: `multiplesOf3_correct`. Open premises: [mc-arm-fits](#law-mc-arm-fits), [mc-arm-image-check](#law-mc-arm-image-check), [mc-loaded](#law-mc-loaded), [mc-caller](#law-mc-caller), [mc-agree](#law-mc-agree). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package arm64` looks at its axioms.

Not covered:

- The premise on the caller is about compiled code of this project or of clang. No theorem gives it.

Tests: `verification/machine-code/x86-64/entry/test/example.sh` (not in CI); `verification/machine-code/arm64/entry/test/example.sh` (not in CI); `verification/machine-code/arm64/plans/test/linked.py` (not in CI).

### mc-wrapper

LNIR0 wrapper around the entry → the array that the Lean function gives. **conditionally proved**. Routes: `machine-code`.

Done by:

- `arrayWrapper` in `LeanNative/Transform/Replace/ArrayWrapper.lean`: nothing in the driver or in `x86-entry` calls it

Theorems:

- general, `LeanNative/Proofs/Replace/ArrayWrapperProof.lean`: `arrayWrapper_ok`. For any function on arrays whose entry obeys `Contracts`. Open premises: [kernel-there](#law-kernel-there), [array-contracts](#law-array-contracts), [ordinary-code](#law-ordinary-code), [mc-heap](#law-mc-heap), [array-fits](#law-array-fits).
- instance, `verification/machine-code/x86-64/entry/Entry/Joined.lean`: `wrapper_on_machine`. Open premises: [mc-heap](#law-mc-heap), [mc-program-check](#law-mc-program-check), [kernel-there](#law-kernel-there), [array-contracts](#law-array-contracts), [mc-wrapper-call](#law-mc-wrapper-call), [ordinary-code](#law-ordinary-code), [array-fits](#law-array-fits). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- instance, `verification/machine-code/x86-64/entry/Entry/Joined.lean`: `machine_entry`. Open premises: [mc-heap](#law-mc-heap), [mc-program-check](#law-mc-program-check), [array-fits](#law-array-fits), [mc-word-true](#law-mc-word-true). Not in AxiomAudit: `AxiomAudit` covers the main package only; `--check-premises --package x86` looks at its axioms.
- support, `LeanNative/Proofs/Replace/ArrayWrapperProof.lean`: `contracts_met`. `Contracts` can be met. Open premises: [names-free](#law-names-free).

Not covered:

- `Entry` calls the entry in the CPU model, the wrapper is LNIR0. Between them stands clang; that is the premise `mc-wrapper-call`.

Tests: `verification/machine-code/x86-64/entry/test/example.sh` (not in CI).

### mc-cpu

step of the CPU model → step of the processor. **trusted**. Routes: `machine-code`.

Done by:

- `main` in `verification/machine-code/x86-64/entry/Main.lean`: the user starts the program

Assumed: The processor does for each instruction what the model says (for x86-64 a fetched model with own changes, `port.patch`; for arm64 the package `vendor`).

Tests: `verification/machine-code/x86-64/coverage/compare.py` (not in CI) each listed form against a processor; `verification/machine-code/arm64/difftest/compare.py` (not in CI) random cases against a processor.

## Premises

Every hypothesis of every theorem above belongs to one of these. The exact Lean text of each is in `map.json`; `--check-premises` compares it with the compiled theorem.

### Given by: runtime law

| Name | Statement | Edges |
|---|---|---|
| <a id="law-ext-rename"></a>ext-rename | [`ExtRename`](runtime-laws.md#ExtRename), [`ExtRenameOn`](runtime-laws.md#ExtRenameOn): an outside function does the same when the addresses of the heap from `n₀` on are renamed. The theorems about the pipeline take it for every `n₀`, those about threads (`installPar_refines`, `installPar_observes`) for one. Assumed for the functions of the set `A` in `calls-in`, or for all functions of the program. **False for `lean_native_rt_get_stdout` and `lean_native_rt_get_stderr`**, and for functions that look at addresses. | ingest, opt, par-install, lower, heap, print |
| <a id="law-ext-dead"></a>ext-dead | [`ExtDeadOn`](runtime-laws.md#ExtDeadOn): an outside function does not depend on cells that nobody can reach, under any renaming of the live ones. Assumed only for the functions of the set `A` in `calls-in`. **False for `lean_native_rt_get_stdout` and `lean_native_rt_get_stderr`**, and for functions that look at addresses. | opt |
| <a id="law-ext-rename-from"></a>ext-rename-from | [`ExtRenameFrom`](runtime-laws.md#ExtRenameFrom): the law `ext-rename`, but only for renamings that keep every address below `N`. `N` is above the address of each object that the runtime holds before the start. **For `lean_native_rt_apply_*` and for compiled functions outside the module it is only assumed**: they run other code, and nothing checks it. | ingest, opt, lower, heap, print |
| <a id="law-ext-dead-from"></a>ext-dead-from | [`ExtDeadOnFrom`](runtime-laws.md#ExtDeadOnFrom): the law `ext-dead`, but only for renamings that keep every address below `N`. False for functions that compare addresses, when one pointer dangles. **For `lean_native_rt_apply_*` and for compiled functions outside the module it is only assumed.** | ingest, opt, lower, heap, print |
| <a id="law-ext-norm"></a>ext-norm | [`ExtNorm`](runtime-laws.md#ExtNorm): if the words among the arguments and in the object fields of the heap are within the width of their types, so are the words that an outside function returns or leaves in an object field. | ingest, opt, lower, heap, print |
| <a id="law-setter"></a>setter | [`SetterSpec`](runtime-laws.md#SetterSpec): each setter of a scalar field changes that field of a fresh object and nothing else. The register of runtime laws, to which the link leads, has the exact domain, the cases outside it and the tests. | ingest, opt, lower, heap, print |
| <a id="law-array-shim"></a>array-shim | [`ArrayShimSpec`](runtime-laws.md#ArrayShimSpec): eleven laws for the runtime shims that allocate, read, write and measure arrays of immediate scalars. Each has a row in the register of runtime laws. | ingest, opt, lower, heap, print |
| <a id="law-obj-setter"></a>obj-setter | [`ObjSetterSpec`](runtime-laws.md#ObjSetterSpec): the contract of `lean_native_rt_ctor_set` on a live constructor object with one reference. For a stored pointer to a live object that is not the object itself, it follows from `shim-agree`, `extern-det` and `extern-serial` (`SetterContract.setter_of_oset`); for the other pointers it does not (`SetterContract.setter_adds`). | opt |
| <a id="law-init-ok"></a>init-ok | [`SetterSpec`](runtime-laws.md#SetterSpec) holds, or the two stages that move scalar initializers leave this module unchanged. Nobody evaluates the second half for a program. | ingest, opt, lower, print |
| <a id="law-range-shim"></a>range-shim | [`RangeShimSpec`](runtime-laws.md#RangeShimSpec): eight laws for the runtime shims for box, unbox, `Nat` arithmetic, comparison, conversion and size, on numbers below 2^63. Each has a row in the register of runtime laws. | ingest, opt, lower, heap, print |
| <a id="law-obj-ext"></a>obj-ext | [`ObjExt`](runtime-laws.md#ObjExt): an outside function returns an object where its signature says object, and leaves objects in the object fields of the heap. | ingest, opt, lower, heap, print |
| <a id="law-ext-own-sig"></a>ext-own-sig | [`ExtOwnSig`](runtime-laws.md#ExtOwnSig): an outside function takes and leaves references as a table `extSig` says. The theorem leaves the table open. `ownership.json` has 101 rows for it, each an assumption (`row-law`). | ingest, opt, lower, heap, print |
| <a id="law-row-law"></a>row-law | [`RowLaw`](runtime-laws.md#RowLaw): what one row of the table says about its function: it takes the owned arguments, leaves the borrowed ones, returns an owned object or no pointer, and changes no cell that the caller can still reach. | opt |
| <a id="law-extern-det"></a>extern-det | [`ExternDet`](runtime-laws.md#ExternDet): if the outside semantics admits each of two postconditions for a call, it admits both together. This does not say that the call has one result. | ingest, opt, par-install, lower, heap, print |
| <a id="law-extern-serial"></a>extern-serial | [`ExternSerial`](runtime-laws.md#ExternSerial): a call for which the outside semantics admits a postcondition has at least one outcome. | par-install |
| <a id="law-ordinary"></a>ordinary | [`Ordinary`](runtime-laws.md#Ordinary): no outside function has one of the names that the threaded loop reserves. | par-install |
| <a id="law-shim-agree"></a>shim-agree | [`ShimAgreeOn CtorObj`](runtime-laws.md#ShimAgreeOn): the runtime shims do what the LCNF semantics says for the primitive they stand for, and a store is asked of them for constructors only. Each law has a row in the register of runtime laws. | ingest |
| <a id="law-oracle-agree"></a>oracle-agree | [`OracleAgree`](runtime-laws.md#OracleAgree): outside functions behave the same in the LCNF semantics and in the LNIR0 semantics. | ingest |
| <a id="law-apply-agree"></a>apply-agree | [`ApplyAgree`](runtime-laws.md#ApplyAgree): what the source semantics says about the call of a closure with 1 to 16 arguments (`LProg.applyCall`), `lean_native_rt_apply_<n>` does in LNIR0. Assumed for every closure, also when its code is a function of the same program. With the default `LProg.applyCall`, which allows no call, the theorem says nothing about runs that call a closure. | ingest |
| <a id="law-constant-body"></a>constant-body | A constant that is replaced has, in the run of the source, the value of its LCNF body (`srcExt`). The program reads the value that stock C computes when the module starts; that both are equal is assumed. Where the run is `LCNFEvalOn CtorObj`, it stores into constructors only; `fold_sound` is for any such condition. | fold, ingest |
| <a id="law-ext-results"></a>ext-results | [`ExtResultsConform`](runtime-laws.md#ExtResultsConform): an outside function returns values, and leaves a heap, of the declared types. LCNFConform.lean says that this is not proved and not in TRUSTED.md. | ingest |
| <a id="law-apply-results"></a>apply-results | [`ApplyResultsConform`](runtime-laws.md#ApplyResultsConform): when the source semantics allows the call of a closure with 1 to 16 objects, the result is an object, and the object fields of the heap it leaves are objects. It does not say that the call returns. | ingest |
| <a id="law-obj-shims"></a>obj-shims | [`ShimOwn`](runtime-laws.md#ShimOwn), [`ShimBox64`](runtime-laws.md#ShimBox64), [`ShimProj`](runtime-laws.md#ShimProj), [`ShimSGet`](runtime-laws.md#ShimSGet), [`ShimBox32`](runtime-laws.md#ShimBox32), [`ShimAllocS`](runtime-laws.md#ShimAllocS), [`ShimCSet`](runtime-laws.md#ShimCSet), [`ShimSSet`](runtime-laws.md#ShimSSet): the runtime shims, as calls on bytes, do to memory what the heap model does to objects; the memory has room for the allocations. | heap |
| <a id="law-outside-ok"></a>outside-ok | [`OutsideOK`](runtime-laws.md#OutsideOK): a function outside the module, called with words of the types of its signature, returns a word of the type there. CallersProof.lean says: not checked. | install |
| <a id="law-par-runtime"></a>par-runtime | [`Runtime`](runtime-laws.md#Runtime): the runtime functions that the threaded loop calls (allocate an object without pointer fields, write and read a word in it, free it) act on memory as the model says. | par-plan, par-lower |
| <a id="law-par-threads"></a>par-threads | [`Threads`](runtime-laws.md#Threads): `pthread_create` starts the worker or refuses, and `pthread_join` gives what the worker returned, in the model where each worker is evaluated on its own. | par-plan, par-lower |
| <a id="law-par-room"></a>par-room | The allocator has room for the cells of all workers. | par-plan, par-lower |
| <a id="law-unpack-lawful"></a>unpack-lawful | [`UnpackLawful`](runtime-laws.md#UnpackLawful): the stage `unpackLoops` leaves the module as it is, or else `obj-setter` holds, `lean_native_rt_ctor_set` is in `A`, and the module calls outside only functions of `A` at entry. So where the stage changes a module, the laws on addresses are assumed for the setter too. | ingest, opt, heap, print |
| <a id="law-array-size"></a>array-size | The byte array is smaller than 2^64 bytes. True for every array that fits in memory. | par-plan |
| <a id="law-array-contracts"></a>array-contracts | [`Contracts`](runtime-laws.md#Contracts): the runtime functions that a wrapper on arrays calls (size, conversion, empty array), the function for the feature word and the entry act as the model says, and the module itself defines none of these names. | mc-wrapper |
| <a id="law-mc-loaded"></a>mc-loaded | The memory is what a loader makes from the file, as `Image.Loaded` says. Page size and base address fit the file as in `mc-load-layout`. Bytes and rights are those of the file for each byte that the file has for a read-only segment, if its page holds no part of another segment and nothing that the dynamic linker protects later (RELRO), and if no relocation writes the byte. Nothing is said of other bytes. If a second address shows the same physical byte as one of these, a segment maps that byte of the file there. | mc-link, mc-call |
| <a id="law-mc-agree"></a>mc-agree | The memory of the CPU model agrees with the memory that the loader made. arm64: every byte, and the right to read and to run it. x86-64: the bytes of the code and of the branch are there, can be run, and lie below 2^47 - 4096; nobody writes or remaps them during the call; what the CPU model can write is writable in the loaded memory too, and shows a byte of code only where the loaded memory does. | mc-call |
| <a id="law-mc-load-layout"></a>mc-load-layout | The page size is a power of two and at least 4096, and divides the alignment of each segment and the base address. The base address is 0 for a file with fixed addresses. No segment reaches beyond 2^64. | mc-load |
| <a id="law-mc-cpu-valid"></a>mc-cpu-valid | The machine is one that Linux has set up, as the CPU model describes it: `cpuid` and `xgetbv` answer rightly, on each core. | mc-word |
| <a id="law-rt-ext"></a>rt-ext | [`RtLawsOn.ext`](runtime-laws.md#RtLawsOn.ext): each declared function in the table `sig` does to the bytes what its LNIR0 meaning `ext` does to the heap, or it does not return and `Stops` says so. Assumed for each such function. The register names the functions for which it is false. | heap |
| <a id="law-rt-counts"></a>rt-counts | [`inc`](runtime-laws.md#RtLawsOn.inc), [`dec`](runtime-laws.md#RtLawsOn.dec): the two functions change the count, and free cells, as LNIR0 does, if the heap after is in `Safe`. That `Rel` admits no heap in which the last release runs code that the heap does not describe is a part of the assumption, and nothing here proves it. | heap |
| <a id="law-rt-read"></a>rt-read | [`get`](runtime-laws.md#RtLawsOn.get), [`getScalar`](runtime-laws.md#RtLawsOn.getScalar): the getters return the field that LNIR0 reads, if the argument is a live **constructor object** (tag below 244) that has this field. | heap |
| <a id="law-rt-tag"></a>rt-tag | [`RtLawsOn.tag`](runtime-laws.md#RtLawsOn.tag): `lean_native_rt_obj_tag` returns the tag that LNIR0 reads. | heap |
| <a id="law-rt-exclusive"></a>rt-exclusive | [`RtLawsOn.exclusive`](runtime-laws.md#RtLawsOn.exclusive): `lean_native_rt_is_exclusive_obj` returns 1 exactly for a live object with count 1 in the heap, and 0 for an immediate. The register names two kinds of objects that `Rel` must not admit. | heap |
| <a id="law-rt-box"></a>rt-box | [`isScalar`](runtime-laws.md#RtLawsOn.isScalar), [`box`](runtime-laws.md#RtLawsOn.box), [`unbox`](runtime-laws.md#RtLawsOn.unbox), [`box32`](runtime-laws.md#RtLawsOn.box32), [`unbox32`](runtime-laws.md#RtLawsOn.unbox32): the test for a scalar, and boxing and unboxing, do what LNIR0 does. | heap |
| <a id="law-rt-ctor"></a>rt-ctor | [`RtLawsOn.ctor`](runtime-laws.md#RtLawsOn.ctor): the calls that make one constructor object, taken together, do what the LNIR0 allocation does, or one of them does not return. An array as the slot to reuse is outside the law (`array_reuse`). | heap |
| <a id="law-rt-raises"></a>rt-raises | [`ExtRaises`](runtime-laws.md#ExtRaises): a declared function with the bound `w` in `grow` raises the count of no cell without the mark `pers` by more than `w`, and leaves alone the cells in `P`, to which no argument and no cell outside `P` points. Assumed. False for each `w` for a function that can return an object in `P`. | heap |
| <a id="law-rt-tags"></a>rt-tags | [`ExtTags`](runtime-laws.md#ExtTags): a declared function makes no constructor object into something else, and gives new objects new addresses. Assumed. | heap |

### Given by: checked at run time

| Name | Statement | Edges |
|---|---|---|

### Given by: checked per program

| Name | Statement | Edges |
|---|---|---|
| <a id="law-validated"></a>validated | The production validator accepts the declaration that ingestion made from this LCNF body. Checker: `validatedByAny` in `LeanNative/IR/IngestValidate.lean`; proved: for uniqueness | ingest |
| <a id="law-roundtrip-ok"></a>roundtrip-ok | `lowerModuleChecked` accepts the module: it lowers, and its text parses back to it. Checker: `lowerModuleChecked` in `LeanNative/Backend/LLVMLower.lean`; proved: yes, for the round trip | cone |
| <a id="law-gate-accept"></a>gate-accept | The function equals the kernel term `k`. The gate lets the Lean kernel check a proof of `f = K.denote k` again. `kernel-install` runs it. Checker: `accept` in `LeanNative/Driver/ReplaceGate.lean`; proved: no, the Lean kernel checks the theorem again | install |
| <a id="law-k-wf"></a>k-wf | The kernel term is well formed and all its parameters are 64-bit words. Checker: `install` in `LeanNative/Transform/Replace/Install.lean`; proved: yes, `install_ok` | install |
| <a id="law-calls-with-words"></a>calls-with-words | Each call of the replaced function passes one 64-bit word for each parameter. Checker: `closedRefusal` in `LeanNative/Driver/ReplaceGate.lean`; proved: yes, `every_call_words` | install |
| <a id="law-threads-ok"></a>threads-ok | The checker accepts the LLVM module with the threaded loop. Checker: `threadsOk` in `LeanNative/Backend/ParLLVMCheck.lean`; proved: yes, `threads_ok_checked` and `threads_ok_fold` | par-plan, par-lower |
| <a id="law-mc-entry-check"></a>mc-entry-check | The checker accepts the bytes of the entry for the plan. `x86-entry check` runs it for the plans of its list; that is `filterPlan` alone. Checker: `planChecked` in `verification/machine-code/x86-64/entry/Entry/Files.lean`; proved: yes, `x86:Entry.check_correct` | mc-entry, mc-call |
| <a id="law-mc-image-check"></a>mc-image-check | The checker accepts the linked file: it holds the bytes at the symbol, and each branch that it reports from the given objects goes there. It does not look for branches from other code. Its first step, `Image.view`, reads the file and refuses one that is no program of the known form; `image:Image.loaded_exists` asks this step only. `x86-entry check` runs it for `filterPlan` and for the code that makes the feature word. In the theorems for x86-64 also that the file is for x86-64; the command asks this too. Checker: `check` in `verification/machine-code/image/Image/Check.lean`; proved: yes, `image:Image.check_sound` and `image:Image.callers_sound` | mc-link, mc-load, mc-call |
| <a id="law-mc-gate-accept"></a>mc-gate-accept | The function equals the specification of the plan, here `multiplesOf3`. The gate lets the Lean kernel check a proof of `f = s` again, and `accept` asks that `s` is the specification of the plan. `x86-entry accept` runs it. Checker: `accept` in `verification/machine-code/x86-64/entry/Entry/Accept.lean`; proved: no, the Lean kernel checks the theorem again | mc-call |
| <a id="law-mc-program-check"></a>mc-program-check | Both checkers accept, the one of the entry (`mc-entry-check`) and the one of the linked file (`mc-image-check`), and the file is for x86-64. `x86-entry check` runs them for `filterPlan`. Checker: `planChecked` in `verification/machine-code/x86-64/entry/Entry/Files.lean`; proved: yes, `x86:Entry.receipt_checked` | mc-link, mc-wrapper |

### Given by: nobody

| Name | Statement | Edges |
|---|---|---|
| <a id="law-table-unique"></a>table-unique | The table has no two rows for one name and number of arguments. `ownership.py --check` tests it for `ownership.json`; no build does. | opt |
| <a id="law-prog-in-fragment"></a>prog-in-fragment | All declarations use only the LCNF forms that the ingestion theorem covers, and none is code that ingestion refuses because of `unsafe`. | ingest |
| <a id="law-prog-sim-frag"></a>prog-sim-frag | All declarations are in the part of LCNF for which the simulation is proved. | ingest |
| <a id="law-part-closed"></a>part-closed | The function and all functions of the program that it reaches are in the fragment of the ingestion theorem, each is in the module as ingestion makes it, their C names differ, and the module declares no function named like the runtime's `lean_native_rt_apply_<n>` (`noApplyDecl`). `Measure.lean` evaluates this on request; no build does. | ingest |
| <a id="law-part-checked"></a>part-checked | The chosen functions are in the fragment of the ingestion theorem, each is in the module as ingestion makes it, their C names differ, and they call only each other and what `out` allows. No tool evaluates it for a program. | ingest |
| <a id="law-part-outside"></a>part-outside | [`OracleAgree`](runtime-laws.md#OracleAgree), [`ExtResultsConform`](runtime-laws.md#ExtResultsConform): what the chosen functions call outside themselves behaves the same in the source and in the module, and as its type says. This can be the runtime, or another function of the program. | ingest |
| <a id="law-kernel-there"></a>kernel-there | The module has the lowered kernel, or the wrapper, under the name of the function. `install_ok` gives this for the module that `install` returns. For a kernel, `closedRefusal` compares it once more in the closed module; `Decl.exactEq_sound` says that the comparison is exact, but no theorem joins it with this premise. For a wrapper nothing compares it. | install, mc-wrapper |
| <a id="law-names-free"></a>names-free | No declaration of the program has the name of a runtime function that the wrapper calls, of the processor test or of the entry. | mc-wrapper |
| <a id="law-driver-list"></a>driver-list | Names the list of declarations or the lowered module that the statement is about. That it is the list the driver keeps is by reading the code. | ingest |
| <a id="law-callee-shape"></a>callee-shape | The callee takes exactly two 64-bit words, numbered 0 and 1. The theorem is about this one shape. | heap |
| <a id="law-mangle-inj"></a>mangle-inj | No two names of the program or of what it calls have the same C name. The collision checks of the driver look at some of these pairs, not at this statement. | ingest |
| <a id="law-inputs-conform"></a>inputs-conform | The function is entered with values and a heap of the declared types. | ingest |
| <a id="law-names-nodup"></a>names-nodup | No two declarations of the module have the same name. | cone |
| <a id="law-calls-in"></a>calls-in | [`callsLawful`](runtime-laws.md#callsLawful): the program calls outside only functions of a set `A`, for which the laws on addresses are assumed. `optimizeModule_refinesUp` and the theorems with `_from` accept this for the module at entry or after the first two stages, the other theorems at entry only. This is a real condition: with all functions in `A` the laws are false. | ingest, opt, par-install, lower, heap, print |
| <a id="law-pipe-own-ok"></a>pipe-own-ok | The ownership check accepts the module before and in the middle of the pipeline, and `range-spec` changes nothing. | opt |
| <a id="law-pipe-own-front-ok"></a>pipe-own-front-ok | The ownership check accepts the module before and in the middle of the pipeline. `range-spec` may change it. | opt |
| <a id="law-pipe-lower-ok"></a>pipe-lower-ok | The module passes the ownership check, and the part that the function reaches is in the fragment of the lowering theorem. | lower, heap |
| <a id="law-pipe-emit-ok"></a>pipe-emit-ok | All conditions of the emission theorem at once: ownership check, closed part, lowering fragment, wide signatures. | ingest, print |
| <a id="law-opt-lower-ok"></a>opt-lower-ok | The part of `pipe-lower-ok` that is about lowering: the part of the optimized module that the function reaches is in the fragment of the lowering theorem. No ownership check. | lower, heap |
| <a id="law-opt-emit-ok"></a>opt-emit-ok | `optEmitFnOK`: all decided conditions of `pipeline_emit_llvm_sim_fn_from` about the function. The optimized functions that it reaches are closed under calls, are all in the selected module under distinct names, and are in the lowering fragment (words only); and the module is emitted. No ownership check. `Measure.lean` evaluates it on request; no build does. | ingest, print |
| <a id="law-lower-frag"></a>lower-frag | The module is in the fragment of the lowering theorem. | lower |
| <a id="law-reachable-guard"></a>reachable-guard | The functions that the root reaches are all in the selected module, under distinct names. | cone, lower |
| <a id="law-wide-sigs"></a>wide-sigs | No signature or call has an integer narrower than 32 bits. | attrs |
| <a id="law-inline-premise"></a>inline-premise | The first stage (`InlineGuard.runModule`) refines the module. Only the older `optimizeModule_refines` asks for it; `optimizeModule_refinesUp` does not, because the stage checks its own result. | opt |
| <a id="law-local-unique"></a>local-unique | After the unbox stages every reused cell has one owner. | opt |
| <a id="law-adm"></a>adm | The function is entered with a state that the ownership rules allow: owned cells are live with a positive count, borrowed ones have an owner. | ingest, opt, lower, heap, print |
| <a id="law-adm-objects"></a>adm-objects | The entry state of `adm`, and in addition the parameters declared `.obj` and the object fields of the heap hold objects. | opt |
| <a id="law-adm-ranges"></a>adm-ranges | The entry state of `adm`, and in addition each parameter has a value, and the parameters declared `.obj` and the object fields of the heap hold objects. | opt |
| <a id="law-adm-start"></a>adm-start | The function is entered with its parameters bound and nothing else. Those declared `.obj`, and the object fields of the heap, hold objects; words are normalized; the heap has no pointer to an address that was never allocated. | opt |
| <a id="law-adm-start-from"></a>adm-start-from | The entry state of `adm-start`, and in addition the entry allocation frontier is at least `N` (`N ≤ h.nextAddr`). So the objects that the runtime holds are older than the run. | ingest, opt, lower, heap, print |
| <a id="law-obs-closed"></a>obs-closed | What the caller observes does not depend on addresses or on garbage. | ingest, opt, par-install, lower, heap, print |
| <a id="law-obs-up"></a>obs-up | `ObsUp roots Q`: what the caller looks at in the result is kept when more becomes defined. If it accepts one result, it accepts each other one that shows at least the same values for the result and for the objects in `roots`. So it cannot ask for an address, for a cell that is not reachable, or that something is undefined. | ingest, opt, lower, heap, print |
| <a id="law-args-ll"></a>args-ll | The caller passes each scalar argument as the LLVM value of that word. | ingest, lower, print |
| <a id="law-args-norm"></a>args-norm | The caller passes words whose unused high bits are zero. | ingest, lower, print |
| <a id="law-mem-rel"></a>mem-rel | The bytes of memory at entry represent the heap of the model. | par-plan, par-install, heap, par-lower |
| <a id="law-shim-cell"></a>shim-cell | The pointer given to the runtime function is not null, and it is the aligned address of memory that is allocated and that the access stays inside. | heap |
| <a id="law-args-words"></a>args-words | Code outside the module that enters a function passes words of the types of its parameters. TRUSTED.md, "The entry into the module": no check compares it. | install |
| <a id="law-state-rel"></a>state-rel | The two runs start in heaps and environments that agree up to renaming, below the next free address. | par-install |
| <a id="law-code-computes"></a>code-computes | The marked declaration computes the plan. `markSum_sound` gives it for the declaration that `markSum` returns; no theorem joins the two for the module after the optimizer. | par-install |
| <a id="law-par-names"></a>par-names | The LLVM module has the made functions under their names. `threads_ok_checked` and `threads_ok_fold` get this from the check. | par-lower |
| <a id="law-par-given"></a>par-given | The threaded function is entered with its arguments and memory as the plan needs them. | par-plan, par-install, par-lower |
| <a id="law-start-address"></a>start-address | The table of addresses has the address at which the worker function starts. | par-plan, par-lower |
| <a id="law-word-high"></a>word-high | The word is below 2^63. | heap |
| <a id="law-array-fits"></a>array-fits | The array fits in memory. | mc-wrapper |
| <a id="law-well-formed"></a>well-formed | The LLVM module has only names and constants that the printer can write. Production does not test this. It tests that the text parses back, which is what is needed. | print |
| <a id="law-mc-bounds"></a>mc-bounds | The kernel is in bounds for these arguments. The entry around the kernel has a guard that gives this; a call of the bare kernel has none. | mc-compile, mc-call |
| <a id="law-mc-arm-fits"></a>mc-arm-fits | The bytes are an entry for the task. `check_fits` gives this from the checker, but no build runs the checker on arm64, only `arm64-code object` and `arm64-code check`, by hand. For one example the Lean kernel has run it (`entry_accepted`). | mc-entry, mc-call |
| <a id="law-mc-term"></a>mc-term | The function of the program equals the filter, map, sum or fold that the terms say. `Entry.Gate.acceptAll` lets the Lean kernel check this; no command calls it. | mc-call |
| <a id="law-mc-arm-entry-check"></a>mc-arm-entry-check | The checker accepts the bytes of the arm64 entry for the plan. No build runs it on arm64; `arm64-code object` and `arm64-code check` do, by hand. | mc-entry |
| <a id="law-mc-arm-image-check"></a>mc-arm-image-check | The checker accepts the linked file, as in `mc-image-check`, and the file is for arm64. No build runs it on arm64; `arm64-code check` does, by hand. | mc-call |
| <a id="law-mc-entry-check-arm"></a>mc-entry-check-arm | The checker accepts the bytes: first one addition for each move of the plan, then the entry. A plan that writes an array (`objectMoves`) has two: to the elements of the first array object and to the size field of the second. A plan that gives a word (`wordMoves`) has one. No build runs it on arm64; `arm64-code object` and `arm64-code check` do, by hand. | mc-call |
| <a id="law-mc-caller"></a>mc-caller | The caller does what the C convention asks, and what the entry asks beyond it. Both processors: the program counter is at the code or at the branch; arguments and return address are in their places. The inputs are readable and hold their bytes; the buffer, if there is one, is readable and writable and apart from the inputs, and on arm64 it holds no code. These conditions on inputs and buffer are always required where the premise states them unconditionally (including bare kernels and `WordCall`); otherwise at an arm64 entry when the guard holds for the arguments, independently of the feature word, and at an x86-64 entry when the guard holds and the feature word allows the kernel to run. At an entry: the feature word that the caller passes is true of the processor. arm64 also: the machine is running. x86-64 also: code and return address lie below 2^47; the stack pointer at the entry is below 2^47 and a multiple of 8; a `call` can write the return address. Whenever the conditions on inputs and buffer are required on x86-64: both lie below 2^47, and no other writer changes them during the call; the buffer has no byte twice and reaches neither the code nor the return address; the push of a `call` changes no input. The code that computes the feature word (`cpuWord_true`) has no guard, feature word, input or buffer; what is said above about addresses and stack is required for it too. For a bare kernel on x86-64 also: each core has the features that the code needs, and for code with vectors the operating system has switched on the AVX-512 state. In a theorem without a linked file also: the bytes of the code are in memory and can be run, on arm64 at a multiple of 4. | mc-compile, mc-entry, mc-word, mc-call |
| <a id="law-mc-heap"></a>mc-heap | The array and the empty array are in the heap of the model, and the second has room. What stands for an object in memory depends on the bytes of that object only (`Entry.World`). | mc-wrapper |
| <a id="law-mc-wrapper-call"></a>mc-wrapper-call | A call of the entry in LNIR0 is the call in the CPU model (`machineCall`): the compiled wrapper puts the arguments in the registers, and memory holds the heap of the model. | mc-wrapper |
| <a id="law-ordinary-code"></a>ordinary-code | The ordinary compiled code of the function computes the function. The wrapper calls it when the machine code does not run. | mc-wrapper |
| <a id="law-mc-total"></a>mc-total | Only one thread runs, no signal comes, and the code after the return ends. The start state is one of the model for ordinary user code (`Valid`, `Plain`). The numbers in the logic of the CPU model fit: the text that it speaks of is short (`X86.Demo.Setting.small`). | mc-compile, mc-call |
| <a id="law-mc-arm-program-check"></a>mc-arm-program-check | The checker of the linked file accepts, the file is for arm64, and a checker of the entry accepts. In `arm64:Entry.receipt_checked` the second one is any function that is handed over, and may accept everything; only `arm64:Entry.receipt_fits` takes `Entry.check` for it. No build runs them on arm64; `arm64-code check` does, by hand. | mc-link |
| <a id="law-mc-arm-answer"></a>mc-arm-answer | `arm64-code check` has an answer for this name, this linked file and these objects: the checkers of `mc-entry-check-arm` and `mc-arm-image-check` have accepted the bytes made for the plan of the name. No build runs the command. | mc-link, mc-call |
| <a id="law-mc-word-true"></a>mc-word-true | The feature word that the caller passes is true of the processor. For the word that the bytes of `cpu_feature_word` return, `x86:Entry.cpuWord_true` gives this; it needs `mc-cpu-valid` and `mc-caller` itself. `x86:Entry.feature_word_true` is only about the rule `wordOf` that makes the word. That the caller passes the word that was returned is not proved. | mc-wrapper |
| <a id="law-rt-emit-ok"></a>rt-emit-ok | `rtEmitOK`: selection keeps each function of the set `T`; the optimized body of each is in the fragment `rtCode` (words, objects, reference counts, allocation, join points, `cases`, calls of functions in `T` and of declared functions with exactly the types in the table `sig`); no function of the optimized module has a name of the table or one that begins with `lean_native_rt_`, and no two have the same name; and the module is emitted. `MeasureRuntimeCalls.lean` evaluates it on request; no build does. | heap |
| <a id="law-counts-ok"></a>counts-ok | `countsOK`: for each function in the table `W`, the amounts of its `rcInc` and the bounds of the functions that it calls add up to at most its number in `W`, on every path and for all objects together. The check conservatively rejects positive-cost cycles, and it refuses a call of a declared function without a bound in `grow`. `MeasureRuntimeCalls.lean` evaluates it on request; no build does. | heap |
| <a id="law-reads-ok"></a>reads-ok | `readsOK`: the functions in `W` read fields only of a variable that a `cases` or an allocation before shows to be a constructor object, and reuse no other. A function that reads a field of a parameter without a `cases` is refused. `MeasureRuntimeCalls.lean` evaluates it on request; no build does. | heap |
| <a id="law-rt-rel"></a>rt-rel | What the relation `Rel` between heap and memory must give: [`wf`](runtime-laws.md#RtLawsOn.wf), [`inj`](runtime-laws.md#RtLawsOn.inj) in the register of runtime laws. `Rel` is a parameter of the theorem, and it is not defined for the objects of the C runtime. | heap |
| <a id="law-rt-start"></a>rt-start | The memory at entry represents the heap at entry, in the sense of `Rel`. | heap |
| <a id="law-args-rel"></a>args-rel | The caller passes each argument as the LLVM value of its type: a normalized word, or the pointer that the address map gives to the object. Each address among the arguments is below the next free one. | heap |
| <a id="law-rt-keeps"></a>rt-keeps | `Keeps`: the run of the **optimized** function has an invariant whose heaps are all in `Safe`, the set where the counts of LNIR0 and of C should say the same. Where a declared function has several results, the invariant may choose among them. `keeps_of_countsOK` proves it for `CountsAgree` from the premises of `pipeline_emit_llvm_rt_counts`; in `pipeline_emit_llvm_rt_from` it is a premise. | heap |
| <a id="law-rt-reads"></a>rt-reads | `ReadsCtors`: the run of the **optimized** function has an invariant under which it reads fields of constructor objects only, and reuses no other object. `reads_of_readsOK` proves it from the check `readsOK` and the law `rt-tags`; in `pipeline_emit_llvm_rt_from` it is a premise. | heap |
| <a id="law-counts-room"></a>counts-room | The heap at entry has room for the counts. `P` is a set of addresses below the next free one that contains `Pers`, the persistent objects whose cells do not have the mark `pers`. No argument and no object outside `P` points into `P`. `w + 1` is below 2^31. For the cells without the mark: each count is below 2^31, also with the bound `w` added if the cell is outside `P`, and it is at least 2 in `Pers`. The count of a marked cell is not limited. So with `Pers` and `P` empty a function may be given persistent objects, if their cells have the mark (`RtWitness.say_emitted_counts`). | heap |

### Given by: step

| Name | Statement | Edges |
|---|---|---|
| <a id="law-step"></a>step | The step itself gave this result. If it gives another, there is nothing to prove. For `arm64` and `arm64-plans` no build runs these steps: there the premise only says what a run has to give. | ingest, dataflow, install, par-plan, par-install, lower, heap, par-lower, attrs, print, mc-compile, mc-entry, mc-word, mc-call |
| <a id="law-mc-rule"></a>mc-rule | The plan comes as a `Rule`: together with a proof that its guard is enough and what its result is. Lean makes no rule without these proofs. `filterPlan` is the one for both processors; the package `arm64/plans` makes plans from terms and proves the same for them. | mc-entry, mc-link, mc-call |

### Given by: run

| Name | Statement | Edges |
|---|---|---|
| <a id="law-run"></a>run | Says which function, arguments and evaluation the statement is about. The evaluation ends: nothing is said about a run that does not. A run of LCNF that stores into an object that is not a constructor is no `LCNFEvalOn CtorObj`: nothing is said about it either. | ingest, dataflow, opt, install, cone, par-install, lower, heap, print, mc-entry, mc-link, mc-call, mc-wrapper |
| <a id="law-fuel"></a>fuel | The evaluator gets enough steps. A fixed bound; it says nothing about the machine. | front, ingest, lower, heap, print, object |
| <a id="law-concrete"></a>concrete | Says which of the two cases the statement is about: a tagged word or a pointer. | heap |
| <a id="law-arrays-mem"></a>arrays-mem | Fixes where the bytes of each array lie in memory. The theorem holds for every such choice. | par-install |
| <a id="law-gives"></a>gives | Bound inside what the theorem gives: for all of these the result holds. | par-plan, par-lower, mc-call |

## Definitions that describe a result

The premise check does not count what stands inside these definitions as an assumption, because they say what a theorem gives. The text of each definition is in `map.json` and is compared. A definition that this text uses is not followed.

- `LeanNative.Proofs.Lowering.ObjRel.HeapMem`: The bytes in memory represent the cells of the heap.
- `LeanNative.Proofs.Lowering.ObjRel.HeapMemS`: The same, with room around each cell and the 8-byte header.
- `LeanNative.Proofs.Passes.HeapRename.HeapWF`: Every cell lies below the next free address.
- `LeanNative.Proofs.Passes.HeapRename.CellsPos`: Every cell has a reference count of at least 1, and of at least 2 if it has the mark `pers`.
- `LeanNative.Proofs.Passes.Own.HeapShaped`: Every cell has the shape of its constructor.
- `LeanNative.Proofs.Passes.Own.ownAdm`: The state is one that the ownership rules allow.
- `LeanNative.Proofs.Passes.Own.callAdm`: A call state is one that the ownership rules allow.
- `LeanNative.Proofs.Passes.UnboxSim.unboxAdm`: The state is one that the unboxing stages allow.
- `LeanNative.Proofs.Passes.ValNorm.HeapNorm`: All words in the heap have zero high bits.
- `LeanNative.Proofs.Passes.ValNorm.EnvNorm`: All words in the environment have zero high bits.
- `LeanNative.Replace.Contracts`: The laws of the array functions; conclusion of `contracts_met`, which shows that they can be met.
- `LeanNative.Replace.Installed`: The function is the installed kernel.
- `ThreadRules.LL.Keeps`: What a run leaves unchanged in memory.
- `ThreadRules.Fold.Ok`: The plan of a fold is well formed.
- `image:Image.Loaded`: The memory is what the loader makes from the file.
- `image:Image.Installed`: The bytes of the code are in memory, nobody can write them, and each listed branch goes to them.
- `image:Image.Reaches`: The branch at this address goes to the code.
- `image:Image.Copied`: The function of the object file stands in memory, but for the places that the linker fills.
- `image:Image.From`: The branch comes from this function of this object file.
- `arm64:ArmLower.After`: State after the kernel: result, unchanged memory, saved registers.
- `arm64:Entry.Fits`: The bytes are an entry whose guard and kernels do the task.
- `arm64:Entry.Kernel`: The instructions do the task when the guard holds.
- `arm64:Entry.Ends`: The instructions end behind their last one, in a state with the result.
- `arm64:Entry.Returned`: State after the return to the caller.
- `arm64:Entry.Answer`: State after the call for `multiplesOf3`.
- `x86:X86Lower.After`: State after the kernel: result, unchanged memory, saved registers.
- `x86:Entry.Returned`: State after the return to the caller.
- `x86:Entry.Done`: State after the call at the branch.
- `x86:Entry.Answer`: State after the call for `multiplesOf3`.
- `x86:Entry.WordBack`: State after the feature word is made.
- `x86:Entry.FeatureWordTrue`: A set bit of the word means that the processor has the feature.
- `x86:Entry.machineCall`: The call of the entry in the CPU model, for a heap of LNIR0.
- `arm64-plans:Entry.ObjectAnswer`: State after the call on array objects: the second object is the result, or status 0 for 2^57 elements or more.
- `arm64-plans:Entry.WordAnswer`: State after the call: the result in the low bits of a register, memory unchanged.
- `LeanNative.Proofs.Continuity.RunsTo`: The emitted function runs from the given memory. For all large fuels it ends with a result that the last argument accepts, or it stops at a call from which the C function does not return. The calls for which it asks the oracle are recorded in order (`Makes`).
- `LeanNative.Proofs.Lowering.RtSim.Ends`: A block of the function runs to a result that is accepted, or stops as above. `runBlock` pairs the result of the evaluator with the calls for which it asks the oracle (`blockTrace`).
- `LeanNative.Proofs.Lowering.RtSim.Runs`: All calls have an answer and the result is accepted, or the run stops at its first call without an answer, and `Stops` holds of that call.
- `LeanNative.Proofs.Lowering.RtSim.Makes`: For all large fuels the run has this result and asks the oracle for exactly these calls, in this order, for every oracle that answers them in the same way. At the first of them without an answer it stops.
- `LeanNative.Proofs.Lowering.RtSim.Answered`: The oracle has an answer to each of the calls.
- `LeanNative.Proofs.Lowering.RtSim.StopsIn`: The last call is the first one without an answer, and `Stops` holds of it.
- `LeanNative.Proofs.Lowering.RtSim.Good`: The function returns a value that the LNIR0 result allows, and the memory after it represents the heap of that result.
- `LeanNative.Proofs.Lowering.RtSim.After`: The memory after represents the heap after, and each address that was given out before keeps its pointer.

## Assumptions, and what would remove them

If false: what can go wrong for a user. Effort: S is a change in one place with the theorem at hand, M needs a new theorem or checker over existing definitions, L needs a new semantics or a new proof of outside code. These are sizes, not times.

| Assumption | Where used | If false | Support today | Cheapest next step | Effort |
|---|---|---|---|---|---|
| <a id="trust-frontend"></a>**frontend**: The elaborator, with all macros and imported extensions, gives the declarations that the reader means. | Every route from a `.lean` file. | Wrong result, without a message. The kernel still checks the types, so a theorem about the declaration stays true of what was elaborated. | Lean itself. One program is compared with its kernel terms. | None that is cheap. State the property as a theorem about the declaration in the same file: then only the statement must be read. | L |
| <a id="trust-lcnf-means-source"></a>**lcnf-means-source**: The impure LCNF of a declaration computes what its kernel term says. | Every native function on every route. The replacement gate and the dataflow rewriting go around it for the body that they replace. | Wrong result, without a message. | Trust in Lean's compiler, as in every Lean program. One program has its LCNF fixed in a test. | For functions on machine words: decode the LCNF body to a kernel term, as `ParRecognise` and `KernelOffer` do for theirs, and let the kernel compare it with the source by `rfl`. Per program, no theorem about the LCNF compiler is needed. | M for straight-line words, L in general |
| <a id="trust-persistent-flag"></a>**persistent-flag**: Where Lean's compiler sets the flag `persistent` on an `inc` or `dec`, the value is a persistent object or a boxed scalar, and the heap of the model has the mark `pers` on that object. | `ingest` and `fold`: each function that has or reaches a flagged `inc` or `dec`. The assumption has no premise of its own. It is inside the premise that the source has a run, because the rules for flagged operations ask for a persistent value. | The source has no run, so the theorem says nothing about the call. The C of `EmitC` leaves the operation out, which leaks the object or frees it too early. Our code counts as if the flag were not there; that is read in the code, not proved. | Read in the toolchain, not proved and not tested: `ExplicitRC.withLetDecl` sets the flag for a variable that is bound to a constant, and `EmitC.emitMarkPersistent` marks the value of a constant when its module is initialized. | Let `ingest` check that each flagged variable is bound to a constant, and state as a law that the read of a constant returns a marked value. | S for the check, M for the law |
| <a id="trust-code-attributes"></a>**code-attributes**: `csimp` lemmas are used as they are stated (they are proved). An `implemented_by`, `extern` or `export` function equals the definition whose place it takes: no proof exists. | Inside `lcnf`. Most functions of `Nat`, `Array`, `String`, `ByteArray` in the core library. | Wrong result, without a message or crash: `implemented_by` can point to `unsafe` code. | No check compares the two functions. A definition from which an `unsafe` definition of the program or of a library can be reached, also through `implemented_by`, stays on stock C (`LCNFIngest.policyDecls`); that Lean's compiler brings in code only along the steps that this check follows is trusted. Beyond that, the replacement gate refuses such attributes in the function that it replaces, and in what this one reaches, and `BuildExe.whileCopies` refuses a copy of the `while` loop that such an attribute of the file changes. | Let `build-exe` list in the receipt the `implemented_by` and `extern` names that the program reaches. This proves nothing, but makes the assumption finite and visible for each program. | S |
| <a id="trust-olean-source"></a>**olean-source**: The `.olean` file belongs to the source, and running the last LCNF passes again gives the compiler's result. | Route `olean`. | Wrong result, without a message, for an old or foreign file. | Time and header of the file. | Compare the LCNF from the `.olean` with the LCNF from the source in CI for the sample programs. | S |
| <a id="trust-program-conditions"></a>**program-conditions**: The program is in the part of the language for which the theorems hold. All these conditions are computable (`Bool`). `Measure.lean` computes most of them; `build-exe` does not. | `ingest`, `opt`, `cone`, `lower`, `heap`, `attrs`. | Nothing goes wrong by itself. The theorem does not apply, and the user is not told. | Evaluated in the kernel for `SipRound` and `inc64`. For other programs `Measure.lean` evaluates them, by compiled code and on request. `MeasureRuntimeCalls.lean` does it for `rtEmitOK`, `countsOK` and `readsOK`. Result for 24 programs: see the measure below. | Two steps. Widen the fragment of `ingest`: what blocks the most now are functions left to stock C that native ones reach, because ingestion refuses them as `unsafe`. Report the measure in `build-exe`; for this the definitions must move out of `Proofs/`. | M for the theorem, M for `build-exe` |
| <a id="trust-skipped-declarations"></a>**skipped-declarations**: A theorem about the list of all declarations also holds when the driver drops some of them and gives them to stock C. | `ingest`, `cone`. | Wrong result, without a message is possible only if a dropped function is treated as something else than an outside call. | `ingest`: proved for a function that reaches no dropped one (`ingest_sound_closed_world`). For one that does, `ingest_sound_part_world` has the statement as a premise. For the cone: `retained_lookup`, `reachable_refused`. | For the premise: nothing cheap. It says that stock C keeps the meaning of the dropped function, which is the edge `stock`. | L |
| <a id="trust-ingest-tables"></a>**ingest-tables**: The rows of the shared tables are right: type to machine type, primitive to operation, padding, names, signatures of callees and shims. | `ingest`. The validator reads the same tables, so it cannot find an error there. | Wrong result, without a message or crash (wrong layout). | `ingest_sound_closed_world` covers the rows that its fragment reaches, against `LCNFEvalOn CtorObj` and `ShimAgreeOn CtorObj`. The others: tests. | Derive the signature rows from the `@[extern]` declarations of the toolchain in a test, as `check_runtime_abi_sync.py` does for the C side. | S |
| <a id="trust-stage-one"></a>**stage-one**: The first optimizer stage keeps the meaning, and no reused cell is shared after the unbox stages. | One older theorem, `optimizeModule_refines`. | Nothing: `optimizeModule_refinesUp` needs neither, for any module. | The first stage checks its own result in each build and keeps the module when the check fails. This is proved to be enough. | Nothing to do; use `optimizeModule_refinesUp`. | S |
| <a id="trust-entry-values"></a>**entry-values**: Who calls a native function from outside gives values of the declared types, normalized words, live objects with positive counts, and memory that represents them. | The entry of every native function: from stock C, from a closure (`_boxed`), from the runtime. | Wrong result, without a message or crash. | C prototypes and the same calling convention on both sides. TRUSTED.md, "The entry into the module". | Compare for each function the C prototype in the stock text with the LLVM signature (word sizes) in `build-exe`; `validate_artifact.py` does it for one program. Ownership stays. | S for the types, L for ownership |
| <a id="trust-observation"></a>**observation**: What the caller looks at depends neither on addresses nor on dead cells. For `ObsUp` also: it does not ask that something is undefined. | `opt`, `lower`, `heap`, `print`, `ingest`, `par-install`. | A program that prints or compares addresses (`ptrAddrUnsafe`, `ptrEq`) can give another result. | Nothing for each program. | The lists of the rows `runtime-heap-blind` and `runtime-keeps-held`. | S |
| <a id="trust-runtime-heap-blind"></a>**runtime-heap-blind**: Outside functions that the program calls do not depend on addresses (`ExtRenameOn`) or on unreachable cells (`ExtDeadOn`), under every renaming. In other theorems: two postconditions of one call can be joined (`ExternDet`), and a call that is admitted has an outcome (`ExternSerial`). | `opt`, `par-install`. | For `get_stdout` and `get_stderr` the two laws are false, and for functions that look at addresses. Then the older theorems (`optimizeModule_refinesUp`, `optimizeModule_modRefinesOn_own` and those built on them) say nothing about a program that calls one, so nothing about any program that prints with `IO.println` and keeps that call. A wrong result needs code that uses the address; none is known. | TRUSTED.md names the laws and says that they are false for some functions, among them `get_stdout` and `get_stderr`. The names (also `unbox` and `unbox_uint32` of a pointer, `ptr_eq`, `st_ref_ptr_eq`; `apply_*` for some closures) are in the spec card. `Measure.lean` has the first six as lists, also excludes `string_dec_eq` and `sarray_dec_eq` as a precaution, and admits otherwise only functions of the table `RuntimeAbi`. The compiler has no such list. `RuntimeLawTests.lean` tests the laws on 493 compiled functions; it does not compare the results of the two stream functions. The model never uses an address twice; C does. | Use the theorems with `_from` (row `runtime-keeps-held`); the ownership theorem has no such form. Put the list in the compiler and write in the receipt whether the module calls one of the functions. | S for the list, L for a proof |
| <a id="trust-runtime-keeps-held"></a>**runtime-keeps-held**: The same two laws, only for renamings that keep all addresses below a number `N` (`ExtRenameFrom`, `ExtDeadOnFrom`). `N` is above each object that the runtime holds before the start. The module calls only functions of a set `A` for which this is assumed. | `opt`, `lower`, `heap`, `print`, `ingest`: the theorems with `_from` (`optimizeModule_refinesUpFrom` in `opt`). | These theorems say nothing about the module. No wrong output from this is known. | **Assumed for the C code of every function in `A`.** Proved only for models: `withHeld_laws` for functions that return an object of the runtime. For `get_stdout` and `get_stderr` the laws can hold; that their C code meets them is assumed. For `lean_native_rt_apply_*` they are only assumed: the closure can run any function, and each of the 24 programs of the measure calls `apply_*`. For `unbox` and `unbox_uint32` on a pointer, and for `ptr_eq` and `st_ref_ptr_eq` with a dangling pointer, one of the two is false for every `N`. So it is for `lean_native_rt_ptr_addr`, for `lean_native_rt_get_set_stdout`, `_get_set_stderr` and `_get_set_stdin`, which keep an object in the runtime, and for a constant that `lean_obj_once` builds after the start. `Measure.lean` admits only functions of the table `RuntimeAbi` without these four and without `string_dec_eq` and `sarray_dec_eq` (excluded as a precaution, see the law `ext-dead-from`), constants that exist before the start, and compiled functions. In hybrid mode `allowedFrom` also admits calls to linked Lean library and stock-C fallback functions (`l_*`), whose C code is likewise assumed rather than checked to satisfy the laws. The compiler has no such list, and that the table holds no further counterexample is not proved. | For `apply_*`, establish that every reachable closure satisfies the required address laws, including its transitive callees and captured state. Checking the names of direct calls or membership of closure targets in the module is insufficient: a closure of `ptrAddrUnsafe` returns an address. The same for the compiled functions `l_*`. Build constants of `lean_obj_once` before the start, or give the laws a state. Then report `callsLawful` in `build-exe`. | L |
| <a id="trust-runtime-types"></a>**runtime-types**: An outside function returns, and stores, values of the types in its signature, with the unused high bits zero. | `ingest`, `opt`, `install`. | Wrong result, without a message or crash. | The signatures come from the `@[extern]` declarations. LCNFConform.lean and CallersProof.lean say that this is not proved. `RuntimeLawTests.lean` tests `ObjExt` on the compiled functions, and that the C type of each result has the width in the table. | For the shims of integers and booleans: read the range from the parsed bitcode, as `RuntimeShimLLVMProofs` does for some of them. | M |
| <a id="trust-runtime-ownership"></a>**runtime-ownership**: An outside function takes and leaves references as a table says, which gives for each argument: borrowed or owned. | `opt` (reuse of cells), `lower`, `heap`. | Crash, use after free, or a leak. | `ownership.json` has a table with 101 rows; the page is [runtime-ownership.md](runtime-ownership.md). **Each row is an assumption.** `ownership.py --check-source` makes it again from the `@&` marks of the toolchain, the C text of the shims and `lean.h`. `--test` looks at reference counts in runs, for 124 of 143 object arguments. 67 functions have no row, among them `ctor_set`, `apply_*`, `IO` and `ST`, and the `_borrowed` functions. `TRUSTED.md` does not name the table. | Prove rows, from the parsed bitcode of a shim, as for `box` and `unbox`. For functions with a borrowed result the law needs another form. | L for the C code |
| <a id="trust-runtime-setters"></a>**runtime-setters**: The setters of scalar fields write exactly the field, and return unit ([`SetterSpec`](runtime-laws.md#SetterSpec)). | `opt`: two stages move initializers. | Wrong result, without a message. | The 64-bit setter is proved over a fixed LLVM text (`rt_llvm_ctor_set_get_uint64_roundtrip`). `RuntimeLawTests.lean` tests all four on the compiled functions. | Do the same for 8, 16 and 32 bits. | S |
| <a id="trust-runtime-arrays"></a>**runtime-arrays**: The runtime shims on arrays of immediate scalars allocate, read, write and report sizes as [`ArrayShimSpec`](runtime-laws.md#ArrayShimSpec) states. | `opt`: `unbox-scalar-array` and `bitpack-array`. | Wrong result, without a message, where a local array of immediate scalars is forwarded, coalesced or packed into a 64-bit word. | The shims in `lean.h` and `lean_native_rt.c` are short wrappers over `lean_array_*`. `ArrayShim.arrayModel_spec` and `UnboxScalarArrayProofs.cFsetMixedExt_spec` prove consistency of the eleven clauses across relocated `array_push` and mixed-array `array_fset`, `RuntimeLawTests.lean` tests the `ArrayShim` column (with planted fault `bad_array_uset`) on the compiled C functions, and `Wave10RepIsoTests` tests compiled executables. | Parse the bitcode of these shims and prove `ArrayShimSpec` in `execFn`, as for `box` and `unbox`. | M |
| <a id="trust-runtime-object-setter"></a>**runtime-object-setter**: The setter of object fields `lean_native_rt_ctor_set` stores exactly the one field, changes no count and returns unit, also when the stored pointer is no longer live ([`ObjSetterSpec`](runtime-laws.md#ObjSetterSpec)). For a module that the stage changes, the two laws on addresses are assumed for it as well. | `opt`: `unpackLoops` fills with it the objects that it builds again. The theorems of `ingest`, `heap` and `print` that start before this stage (`lcnf_build_emit_llvm_sim_fn_from`, `build_emit_llvm_rt_from`, `build_emit_llvm_sim_fn_from`) assume it too, inside `unpack-lawful`. | Wrong result, without a message, in a module that the stage changes. No other module needs it. | `RuntimeLawTests.lean` tests it on the compiled function, with the limits of index, tag and number of fields, and finds planted faults. | Prove it over the LLVM text of the function, as `rt_llvm_ctor_set_get_uint64_roundtrip` does for the 64-bit scalar setter. | S |
| <a id="trust-runtime-nat"></a>**runtime-nat**: The shims on small `Nat`s and on sizes compute the numbers, below 2^63 ([`RangeShimSpec`](runtime-laws.md#RangeShimSpec), [`ShimAgreeOn`](runtime-laws.md#ShimAgreeOn)). | `opt`: `range-spec`. | Wrong result, without a message in counted loops. | The code in `lean.h` is short. `RuntimeLawTests.lean` tests the law on the compiled functions. | Parse the bitcode of these shims and prove the statement in `execFn`, as for `box` and `unbox`. | M |
| <a id="trust-constant-value"></a>**constant-value**: Outside code means the same in the two semantics; in particular the constant that stock C computes at the start is the value of its LCNF body. | `fold`, `ingest`. | Wrong result, without a message. | TRUSTED.md, "Constant reads". | Evaluate nothing new: list in the receipt the constants that were folded, and compare them once with a program that prints them (a test). | S |
| <a id="trust-closure-calls"></a>**closure-calls**: The call of a closure does in LNIR0 what the source semantics says, and when it returns, the result is an object and the heap has the declared types. | `ingest`. | Wrong result, without a message. | Both semantics take the meaning of the call as a parameter. The theorem only checks that ingestion passes the closure and the arguments, in order, to `lean_native_rt_apply_<n>`. Nothing connects the parameter to the code of the closure, not even when that is a function of the same program, and nothing makes it reject a call that does not return. | Give closures a meaning in both semantics: the call runs the function when the last argument arrives. For functions of the same program the two laws then become theorems. | L |
| <a id="trust-runtime-bytes"></a>**runtime-bytes**: The runtime functions do to the bytes what the heap model does to the cells, and the allocator has room. | `heap`: the theorems with `HeapMem`. For the two theorems about calls of the runtime see `runtime-calls`. | Crash, or a wrong result. | `parsed_obj_shims`: proved for a fixed LLVM text with a simple allocator, 8-byte fields, one thread. | Compare the fixed text with the bitcode that the build makes, function by function, for the seven shims in its list. | S for the comparison, L for the allocator |
| <a id="trust-reference-counts-threads"></a>**reference-counts-threads**: No object that native code counts is shared between threads in a way that the model does not have (`m_rc < 0`). | `heap`: programs with tasks. | Crash or wrong result. | TRUSTED.md says: not tested. | A test that sends an object through `Task` and native code that reuses cells. | S for the test, L for the model |
| <a id="trust-threads"></a>**threads**: `pthread_create` and `pthread_join` run each worker once; workers that overlap in time act as if they ran alone; there is memory for their cells. | Route `threads`. | Wrong result, without a message, or the end of the process. | TRUSTED.md lists six conditions. `threadsOk` tests what the generated code must do. | No cheap step. A model with interleaving, and a proof that workers without shared writes commute. | L |
| <a id="trust-threads-same-function"></a>**threads-same-function**: The marked function that the threaded module holds is still the function that computes the plan, after the optimizer. | `par-install`. | Wrong result, without a message. | `markSum_sound` before the optimizer, `threadsOk` after it. No theorem joins them for the whole module. | Join `markSum_sound` with `optimizeModule_refinesUp`. That theorem has no premise about inlining now, so what is left is that the marked function calls nothing outside, and the premises about the runtime. | M |
| <a id="trust-small-sizes"></a>**small-sizes**: Arrays are smaller than 2^64 bytes, and the words in the proof about boxing are below 2^63. | `par-plan`, `heap`. | Nothing on 64-bit machines: no such array exists. Larger words take the path that allocates, which is not in this theorem. | The address space. | A theorem for the path that allocates. | M |
| <a id="trust-replacement-handover"></a>**replacement-handover**: `kernel-install` gets the module of the same program whose theorem it checks. | Route `kernel`. | Wrong result, without a message: a proof about one program allows a change in another. | The receipt says `program_authenticated: false`. TRUSTED.md describes it under "Outside this file". The files `Driver/KernelRoute.lean` and `Driver/KernelOffer.lean` have no entry of their own there: the rule asks for an entry only when a file has certain words, such as `unsafe`. TRUSTED_SIZE.md counts their lines, and `report.py` pins the whole tree, so a change of them is seen; no gate asks for a review of it. | In `kernel-install`, make the LNIR0 of the replaced function again from the hashed `.olean` and compare it with the one handed over. For the entry in TRUSTED.md: the owner must decide, it is text for reviewers. | M |
| <a id="trust-replacement-gate"></a>**replacement-gate**: The checks around the Lean kernel in `ReplaceGate.accept` are right: which constants are read, which axioms are allowed, which attributes are looked at. | Route `kernel`. | Wrong result, without a message. | The Lean kernel checks the proof again. Tests; the suite of attacks is not in CI. | Put the suite of attacks in CI; the owner must do it, since it changes `.github`. A second kernel for the constants that `accept` rebuilds would be a larger step. | M |
| <a id="trust-stock-c"></a>**stock-c**: `emitC` is right, the bodies of native functions are cut out of its text exactly, and both sides agree on signature, ownership and constants. | All routes but `lnir`. | Wrong result, without a message, crash, or an error of clang. | `nm`: `stock.o` defines no native symbol, and the native object has each one (with ThinLTO that is seen in the machine code beside the bitcode, not in the code that the link makes from the bitcode). One program has more checks in CI. | Compare prototypes, see `entry-values`. | S |
| <a id="trust-lnir-start"></a>**lnir-start**: A program that lowers whole needs no initializer of its module. | Route `lnir`. | Constant not set: crash or wrong result. | The route refuses programs with outside signatures or constants that it must read. | A theorem that a module accepted by the branch `.lnir` reads no `__lnir_const_` symbol. | S |
| <a id="trust-clang"></a>**clang**: clang gives the LLVM text the meaning of `execFn`, and keeps it in machine code. | All routes that make a file. | Wrong result, without a message. | clang is used by many. Two functions of one program: the bytes are decoded and proved, with `--lto=off`. | For functions of one block on machine words: decode the bytes of `lnir.o` and compare, per build. `X86TranslationValidation` has a decoder for a few instructions. | L |
| <a id="trust-tail-stack"></a>**tail-stack**: A recursive cycle of calls marked `musttail` does not cause unbounded stack growth. | Every native function that calls itself in tail position. | A deep recursion overflows the stack where stock Lean runs in constant stack. The result is not wrong; the program ends. | LLVM guarantees it. Which calls carry the word is proved (`lowerDeclToFn_musttail`): self calls with the prototype of the function. That call and function also have the same ABI attributes is proved (`selfTail_attrs`) for a function whose name does not start with `llvm.`; LLVM need not report a mismatch. Our semantics (`LLVMAst.Eval`) has no stack and treats the mark as computationally inert, so no theorem speaks about stack use. LLVM also requires that the callee uses no stack slot of its caller; the code of the lowering has no `alloca` (`lowerDeclToFn_no_alloca`), and a slot of an inlined runtime C function is dead when that function returns (C semantics, not proved). `TailCallTests.lean` runs recursions of ten million steps on x86-64 with an 8 MB stack, four that carry the word and one over `Nat` that is a loop before lowering, and checks for x86-64 and ARM64 that no call is left at `-O0` when the result is narrow. LLVM 18's RISC-V backend can reject a surviving `musttail` call when arguments are passed on the stack, as observed at `-O0` with nine `i64` arguments on `riscv64` and five on `riscv32`; optimization may eliminate the call before instruction selection. | Lower such a call to a jump to the entry block. This changes the number of steps in the theorems about emitted code. | M |
| <a id="trust-lto"></a>**lto**: The bitcode half that LLD links is the same program as the machine-code half that the checks read. | Route `hybrid` where ThinLTO is on. | Wrong result, without a message, and the checks with `nm` would not see it. | Both halves come from one run of clang. A test looks at sizes and symbols of the result. | Read the bitcode symbols with `llvm-nm` too, and look for the native functions in the finished file. | S |
| <a id="trust-linker"></a>**linker**: In the finished file each call reaches the function of the emitted object. | All routes that make a file. | Wrong result, without a message. | No build looks at the finished file. In CI, `validate_artifact.py` does it for one program with `--lto=off`, and `first-kernel/check.py` for some replaced loops. | After the link, compare the bytes of each native function in the file with those in `lnir.o`, relocations masked. Possible without ThinLTO. | M |
| <a id="trust-machine"></a>**machine**: The loader, the dynamic libraries, the system and the processor work; memory and stack are enough. | Every run. | Any. | As for every program. `--cpu` makes some files that need a newer processor. | None. | L |
| <a id="trust-models"></a>**models**: The models themselves mean what they are read as: `LCNFEval` is how LCNF runs, `execFn` is how LLVM runs. | All theorems. | The theorems are true and say nothing about the program. | `execFn`: a bridge to a second LLVM semantics (`verification/lean-mlir-bridge`) for a part. `LCNFEval`: nothing outside this project. | Run `LCNFEval` and the compiled program on the same inputs, for generated programs. | M |
| <a id="trust-mc-unused"></a>**mc-unused**: The machine-code route is part of a program that `lean-native` builds. | Route `machine-code`. | Nothing goes wrong. The theorems are true and are about no program that `build-exe` makes. | False today: no command of `lean-native` calls `x86-entry`, `arm64-code` or `image`, and CI does not build the packages. | image/BUILD-EXE.md lists what is missing. The first step is a CI job that builds the packages and runs `--check-premises` on them; the owner must add it. | S for the job, L for the route |
| <a id="trust-mc-loader"></a>**mc-loader**: The loader makes the memory that `Image.Loaded` describes, and the CPU model sees these bytes. | `mc-load`, `mc-call`. | Wrong result, without a message or crash. | `image/test/link.sh` compares a few running programs with their file. | No cheap step: the loader is outside. A check at the start of the program could compare the bytes in memory with a digest. | M |
| <a id="trust-mc-callers"></a>**mc-callers**: Who calls the entry keeps the C convention and passes a feature word that is true of the processor, and the compiled wrapper makes the call that the CPU model describes. The runtime functions that the wrapper calls do what the model says. | `mc-call`, `mc-wrapper`. | Wrong result, without a message or crash. | The wrapper is LNIR0, so clang and the edges `lower` to `object` stand between. Tests with C callers. | Decode the bytes of the wrapper in the linked file and check them, as is done for the entry. | L |
| <a id="trust-mc-arm-check"></a>**mc-arm-check**: The entry for arm64 has passed its checker in the program at hand, and the function there is the one of the plan. | `mc-entry`, `mc-link`, `mc-call` on arm64. | Wrong result, without a message or crash, if other bytes were linked. | For the example, a theorem. For another program, `arm64-code check` runs both checkers if a person calls it; no build does. That the function is the one of the plan is a premise. | Let the build call `arm64-code check` after the link and refuse the program without an answer, and let the Lean kernel check the equation for the function (`Entry.Gate.acceptAll`). | M |
| <a id="trust-mc-processor"></a>**mc-processor**: The processor does what the CPU models say, and tells the truth about its features. | `mc-cpu`, `mc-word`. | Wrong result, without a message or crash. | Each form of instruction was compared with a processor (`coverage/`, `difftest/`), by hand. For x86-64: 276 forms, on processors of one maker and one generation (Zen 5), all with AVX-512, all under a hypervisor. For arm64: 188 forms on two cores of one machine. CI checks that the logs fit the present files, not that they are honest. | Run the same comparison on an Intel processor and on an older AMD one. | M |
| <a id="trust-runtime-calls"></a>**runtime-calls**: The functions of the runtime that emitted code calls do to the bytes what LNIR0 does to the heap ([`RtLaws`](runtime-laws.md#RtLawsOn)), for one relation `Rel` between heap and memory that also holds at entry. | `heap`: `pipeline_emit_llvm_rt_from` and `pipeline_emit_llvm_rt_counts`. | Crash, or a wrong result. | **Assumed.** The laws were compared with `lean.h` and `lean_native_rt.c` by reading. This found three that were false for some argument, and they now ask for more (see the laws `rt-read` and `rt-ctor`). All laws are proved only for the model of the witnesses. No relation `Rel` is defined for the objects of the C runtime, so nobody has shown that one exists. The register names the cases that `Rel` or a check has to exclude. | Define `Rel` for the objects of `lean.h`, and prove the laws of the small functions from the parsed bitcode, as `parsed_obj_shims` does for a fixed text. The law of the other declared functions (`rt-ext`) stays. | L |
| <a id="trust-counts-agree"></a>**counts-agree**: In the run of the optimized function no count of a cell without the mark `pers` reaches 2^31, and no persistent object without the mark loses its second reference in the model (`CountsAgree`). That LNIR0 and C count alike in such heaps is a part of `runtime-calls`. | `heap`: functions that call the runtime. | The theorems say nothing about the run. C never frees a persistent object, and it keeps an object whose count has passed the limit. No wrong output from this is known. | `countsOK` decides a bound, and `keeps_of_countsOK` proves the condition from it, if the heap at entry has room, each persistent object that is reached has the mark, and the declared functions respect their bounds (`rt-raises`). Of the 113 functions reached from `main` in the optimized modules that pass `rtEmitOK`, 0 pass `countsOK` if no declared function has a bound, and 18 with bounds for 37 declared functions. **These bounds are read in the C code, not proved.** 79 of the 113 functions fail the bound search even when declared calls cost zero. The check conservatively rejects positive-cost cycles. `loop_leaves` exhibits a loop for which no initial headroom suffices. | For loops that give back what they take: a check that also counts `rcDec`. For other loops: a semantics of LNIR0 in which a count can stop at a limit, or a bound from the size of the data. | L |
| <a id="trust-object-kinds"></a>**object-kinds**: Compiled code reads fields of constructor objects only, and reuses no other object. LNIR0 has one type for all objects, so its code does not say this. | `heap`: functions that call the runtime. | Wrong result or crash: the first word of an array would be read as an object. | `readsOK` decides it where a `cases` or an allocation comes before the read. 27 of the 113 functions pass. For the others we expect it from the types of the Lean source, but no theorem shows it. | Carry the types of the source, or the kind of each parameter, into LNIR0, or into a certificate that a checker reads. | M |

## A measure per program

For one program: how many functions, and how much code, pass over proved or conditionally proved edges only, between LCNF
and LLVM text. The trusted edges before and after are the same for every program and are not counted.

```sh
lake build LeanNativeProofs && lake env lean --run verification/continuity/Measure.lean FILE.lean
```

The command makes the module as `build-exe --backend=hybrid` does, and evaluates the conditions of the theorems on it. It prints
JSON. Code is counted in LCNF steps (`Code.size` of the source body), so that a function keeps its weight through all edges.
It covers the conditions on the program. Laws of the runtime and conditions at entry stay open for every function.

Sum over the 24 programs in `benchmarks/ordinary/programs`, measured on 2026-12-30 with `del`, the array loops and `unpackLoops`:

| | functions | size |
|---|---|---|
| in the program | 801 | 9930 |
| native | 730 | 8183 |
| native, and `ingest` applies | 680 | 7950 |
| native, and `lower` applies (words only) | 12 | 51 |
| native, and the condition of `opt` on the module (`callsLawful`) holds, with the old laws | 0 | 0 |
| the same, with the laws of `optimizeModule_refinesUpFrom`, assumed also for `apply_*` and for compiled functions outside the module | 427 | 4984 |
| the same, if `apply_*` and those compiled functions are left out | 0 | 0 |
| native, and the ownership check of `opt` accepts it, with an empty table | 26 | 114 |
| the same, with the table in `ownership.json` (101 assumed rows) | 102 | 599 |
| of these, in modules in which the loop passes change nothing | 54 | 330 |
| native, and `heap` applies, with the same table | 0 | 0 |
| the conditions of `ingest` and `lower` hold, that of `opt` left out | 12 | 51 |
| **all of `ingest`, `opt`, `lower` apply, with the old laws** | **0** | **0** |
| **the program meets the conditions of `pipeline_emit_llvm_sim_fn_from`, from LNIR0 to the text, with the new laws** | **7** | **31** |
| of these, the conditions of `ingest_sound_closed_world` hold too | 7 | 31 |
| **of these, in the syntactic direct-call closure of `main` in the optimized module** | **0** | **0** |

`ingest` stands for the theorem `ingest_sound_closed_world`. With the older `ingest_sound_final` alone, each line that needs `ingest` would be 0: that theorem
asks its conditions of all functions of a file at once, and in all 24 programs some function has a world parameter (`main`,
`IO`), which is outside its fragment. The condition of `opt` is that the module calls, at entry or after the first two stages, only functions whose laws on addresses are assumed (`callsLawful`). **With the old laws it fails for all 24:** each prints, and so calls `get_stdout`, which returns the address of an object that the Lean runtime holds. The theorem speaks of a whole module, so one such call takes away every function. No wrong output from this is known.

With the laws of `optimizeModule_refinesUpFrom`, `Measure.lean` rejects the 8 programs whose `__lnir_const_*` wrappers call `lean_obj_once`: an object allocated after entry and kept in a C global breaks the laws for every `N`. It also rejects `kmeans`, because two functions on arrays of `Float` are not in the table `RuntimeAbi`; no counterexample is known for them. For the other 15 programs `callsLawful` holds only because `lean_native_rt_apply_*` and the linked Lean library and fallback functions `l_*` are in the list of functions whose laws are assumed. Their C code is not looked at; one that itself returns an object built by `lean_obj_once` breaks the laws too.

**The new emission theorem** is `pipeline_emit_llvm_sim_fn_from`. 7 functions, one in each of 7 programs, meet the conditions that a program decides. `Measure.lean` evaluates exactly these (it proves in an `example` that they are the premises):

- `callsLawful`: at entry or after the first two stages the module calls outside only functions of a fixed set. In it are: the functions of the table `RuntimeAbi` except `unbox`, `unbox_uint32`, `ptr_eq`, `st_ref_ptr_eq`, `string_dec_eq` and `sarray_dec_eq`; the constants whose object exists before the start; and compiled Lean functions outside the module, by their names `l_*`. Every other name is refused.
- `optEmitFnOK`: the module is emitted; the optimized functions that the function reaches are closed under calls, native, with distinct names, and in the fragment of words (`callModJOK`, `lowerModuleFrag`).

For these 7 functions `optEmitFnOK` and `callsLawful` hold, while the runtime laws and the entry conditions remain open assumptions. That a program passes these checks of names does not show that the theorem applies to the real runtime. No theorem of its own joins the 7 to their LCNF source; only the conditions on both sides hold (see `ingest`, not covered).
None of the 7 occurs in the syntactic direct-call closure of `main` in the optimized module. This measurement does not determine reachability through closures, external calls or stock-C code.

The check `inlineForwardOK` holds for all 24 programs (field `inlines`), so the first stage does inline there. The 12 functions of the line for `lower` are
only two different ones: `isDigit`, and the helper `next` that 11 programs repeat. `lower` is now the narrow place: its theorem without objects
covers no function with an array or a string.
All 730 native functions (size 8183) have a body that is in the fragment of `ingest`: none fails `declInFragB`, and
none fails `simFragW`. The theorem also needs all that a function reaches, and 50 of the 730 reach code that does not pass the checks, for example a function that `ingest` refuses because of `unsafe`.
The two pairs of numbers, own body and all that is reached, were 697 (7215) and 518 (5751) before both semantics had persistent objects, 657 (5358) and 400 (3421) before `del`, the array loops and `unpackLoops`, 649 (5037) and 340 (2881) before both semantics had the scalar fields of a cell as bytes, 623 (4893) and 220 (2593) before the source semantics had a rule for the call of a closure, 606 (4085) and 182 (1710) before the theorem admitted the accepted copies of the `while` loop, 579 (3309) and 148 (1294) before the source semantics had a rule for `dec` with known fields, and 370 (2431) and 144 (1269) before the theorem admitted world parameters.
The 120 functions that the rule for the call of a closure added all reach the call of a closure. For them the theorem rests on the laws `apply-results` and `apply-agree`, which are assumed for every closure.

What keeps the other 50 out of `ingest`, by construct. `MeasureIngestBlockers.lean` takes constructs out of the bodies and runs the checks of the fragment on the rest:

```sh
lake env lean --run verification/continuity/MeasureIngestBlockers.lean benchmarks/ordinary/programs/*.lean
```

| construct | own body needs a rule for it | size | the function or one that it reaches needs it | size | covered with a rule for it alone | size |
|---|---|---|---|---|---|---|
| code that ingest refuses because of `unsafe` | 0 | 0 | 26 | 145 | 706 | 8095 |
| another reason (all in `kmeans`, which has loops with a `let` of type `Float`) | | | 24 | 88 | | |

A function can need several constructs, so the columns overlap. The last two columns are optimistic upper bounds, obtained by removing the listed restrictions of the fragment. They assume that lowering and validation also succeed for the newly admitted code, that all other conditions of the theorem hold for it, and that the extended theorem can be proved. The script does not check these assumptions.
The refused `unsafe` code is in no native body, because `ingest` refuses it: here it is in functions left to stock C that native ones reach. The script loads one program after the other and keeps them all: with 24 programs it needs over 16 GB. These numbers are sums over runs with one program each. The best choice of rules, by number of functions:

| new rules | covered | size |
|---|---|---|
| none | 680 | 7950 |
| refused `unsafe` code | 706 | 8095 |

What blocks the 24 programs, counted over the functions in the direct-call closure of `main`: 473 in the source, 98 in the optimized modules. The conditions overlap, and no single repair frees a program.

| programs | what blocks | functions |
|---|---|---|
| 24 | `main` is not native in `hybrid`: `closeNativeCone` leaves it to stock C | |
| 24 | `lower`: a call of a runtime function (with `apply_*`: 24 functions; with `get_stdout` or `get_stderr`: 24) | 98 of 98 |
| 24 | `lower`: object literal / `rcInc` / branch in a function that uses the heap | 94 / 80 / 80 |
| 24 | `lower`: call of a function of Lean's library or one that is not native / constant of the module | 57 / 47 |
| 24 | `opt`: the laws for `apply_*` are only assumed; without them `callsLawful` holds for no program | |
| 7 | `opt`: a constant that `lean_obj_once` builds after the start | |
| 3 | `opt`: a runtime function that is not in the table `RuntimeAbi` | |
| 24 | `ingest`: outside the fragment (string literal 111, world parameter 106, `inc` of a persistent object 80, `dec` with known fields 79, closure call 24) | 327 of 473 |
| 23 | `lower`: call of a function of the module that uses the heap / join point in a function that uses the heap | 96 / 52 |
| 21 | `lower`: another operation outside the fragment | 44 |
| 11 | `ingest`: `del` | 18 |
| 4 | `reuse` / constructor with more than one scalar byte / read of a wider scalar field | 4 / 10 / 9 |
| 1 | `ingest`: callee without an entry / box / unbox of a Float | 11 / 5 / 4 |

This table comes from a script that is not in this directory, and no check compares it. It splits the conditions of the theorems by reading: for example, that a function uses the heap is judged by its syntax. It was made on 2026-12-27, before copies of the `while` loop became native and before the theorem of `ingest` admitted world parameters, closure calls and persistent objects, and was not made again. A world parameter, a constructor with more than one scalar byte and a read of a wider scalar field no longer block `ingest`, nor does `del`, nor a closure call with 1 to 16 objects that returns an object, nor does `inc` of a persistent object, and neither does a `dec` with known fields if it releases once, without the check for a tagged value, an object that is not a reset token. The numbers of functions in the optimized modules are therefore too low. `Measure.lean` shows one change in the first column: with `graph_bfs`, 8 programs now read a constant that `lean_obj_once` builds after the start.

What is still missing:

- The count of instructions in LNIR0 or in the LLVM tree. The command counts LCNF steps.
- Rows of the ownership table. On 2026-12-27, before copies of the `while` loop became native, of the 713 functions in the modules the check accepts 478 bodies one by one, and 233 call a function without a row.
  The most frequent: functions of Lean's library that stay in stock C, constants of `main`, `ctor_set`, `apply_2`, and the `_borrowed` array functions.
  The other 2 bodies are refused although each call has a row. A function counts as accepted only with all functions that it calls.
- `build-exe` does not report the measure: the conditions are defined in `Proofs/`, which the compiler may not import.
- The validated edges are not in the measure. The validator of `ingest` accepts every native function, which says that the
  module is the one that the rules give, not that the rules keep the meaning.

The field `proved_decls` of the receipt is not this measure: in `hybrid` it lists every native function.
Functions that call the runtime have two theorems at `heap`: `pipeline_emit_llvm_rt_from` and `pipeline_emit_llvm_rt_counts`. Another command evaluates their conditions,
in the same 24 programs:
lake env lean --run verification/continuity/MeasureRuntimeCalls.lean benchmarks/ordinary/programs/*.lean
| functions | number | `rtEmitOK` | and `countsOK`, no declared function has a bound | and `countsOK`, with bounds read in C | and `readsOK` | all three, with these bounds |
|---|---|---|---|---|---|---|
| native | 730 | 661 | 26 | 96 | 139 | 50 |
| reached from `main` in the source | 253 | 243 | 13 | 39 | 51 | 28 |
| reached from `main` in the module that `unpackLoops` returns | 242 | 232 | 12 | 35 | 48 | 25 |
| **reached from `main` in the optimized module** | **120** | **113** | **0** | **18** | **27** | **12** |
The stage `unpackLoops` changes 4 of the 24 programs: `bit_count`, `knapsack`, `priority_queue` and `utf8_decode`. In each of them loops became new functions; no function lost its native code.
Each function that passes `rtEmitOK` is in a module that passes `callsLawful` with the names that `MeasureRuntimeCalls.lean` admits. This list is longer than that of `Measure.lean`: only `unbox`, `unbox_uint32`, `ptr_eq` and `st_ref_ptr_eq` are refused, so the constants of `lean_obj_once`, for which the laws are false, are not found here. These are the conditions that a program decides. The laws of the runtime (`runtime-calls`), the bounds, and the
conditions at entry are assumed for each function. No relation between heap and memory is defined for the C runtime, so these numbers do not say that a theorem applies to a linked program.
- Calls of the runtime in the theorems of `heap` with `HeapMem`. They admit a call only to a native function that uses words alone. So the table
  of ownership does not help there: a function that calls the runtime is refused whatever the table says. The two theorems for such calls do not use the table.

## Where a document says something else than the code

| Document | It says | The code or theorem gives |
|---|---|---|
| `docs/ARCHITECTURE.md, section 2.1` | The hybrid backend delegates "via `objcopy --weaken-symbols`". | No `objcopy` is called. `stripOverriddenCDefs` cuts the C text, and `machineSymbols` looks at the result with `nm`. |
| `docs/ARCHITECTURE.md, section 2.1` | "Verified `LCNF → LNIR0 → LLVMAst` native pipeline". | Conditional theorems. No build tests their conditions. |
| `LeanNative/Driver/Main.lean, usage text` | "Formally Verified Lean 4 Compiler". | See the classes above. |
| `receipt of `build-exe`, `proved_decls` and `fully_proved_closure`` | Functions are "proved". | In `hybrid`, each native function gets `proved := true`. It means that the module lowered and its text parses back. The README of this directory says so too. |
| `README.md, "What is proven"` | The ingestion and the default passes preserve "evaluation outputs on terminating runs". | `ingest_sound_closed_world` and the `optimizeModule` theorems have premises: laws of the runtime, conditions on the program, conditions at entry. The sentence names none, except "supported". |
| `README.md, "What is proven"` | "Splitting a recognized `UInt64` sum-of-squares loop" returns the sequential sum. | Older than the code, which also accepts other sums and folds. The theorems have the premises of `par-install` and `par-lower`. |
| `docs/rv32-refinement-graph.md, "Source to LLVM"` | "The semantic ingest theorem is on a separate PR"; PR 228 is "open, draft, unmerged". | `ingest_sound_final` is in the tree, in `Proofs/Ingest/IngestSoundFinal.lean`. |
| `verification/continuity/README.md, "Remaining discontinuities"` | "`ingest` is `L1` syntactic uniqueness only". | `report.py` cites the semantic theorems for it. For the program `SipRound` the statement is right. |
| `verification/continuity/README.md, L3` | "Compositionally verified production path with discharged preconditions". | True for `SipRound`. Of the theorems that `opt` cites, `optimizeModule_modRefinesOn_own` leaves out every module in which a loop pass changes something, and `optimizeModule_modRefinesOn_own_ranges` assumes the laws of the runtime functions that these passes put in. |
| `verification/continuity/README.md, L4` | "Validated final executable artifact". | For one program with `--lto=off`. Where ThinLTO is on, which is the default for `hybrid`, no such check exists. |
| `TRUSTED.md, "Replacement gate"` | "One assumption: the replacement is right." | The same entry then lists more: the handover, the entry into the module, `find`, outside functions, the list `quiet`. |
| `LeanNative/Driver/ArtifactCache.lean, comments` | "Zero-TCB" cache. | The threaded route compares cached text with a fresh result, which needs no trust in the cache; but it trusts the comparison and the file system in between. No theorem is about it. |
| ``emit-llvm --arch=<name>`` | Emits for the named processor. | An unknown name is taken as the processor of this machine, without a message. |
| `verification/machine-code/x86-64/entry/lakefile.toml` | "The program that `lean-native build-exe` calls: `offer` before the link, `check` after it". | No command of `lean-native` calls it. |
| `verification/machine-code/x86-64/entry/Main.lean` | "the part of `lean-native build-exe` that needs the CPU model". | The same. |
