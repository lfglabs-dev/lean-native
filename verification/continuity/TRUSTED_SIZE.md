# Size of the trusted code

Written by `trusted_size.py --write`; CI compares it with the files. The number of entries has its own limit
(6, in `report.py`); this page has the size behind them, so an entry cannot hide what it holds.

**The product trusts 46 files with 22,977 lines of this repository:** its entries and the files that `TRUSTED.md` names
without an entry. What is outside this repository comes on top; see the end.

**Without any option 39 files with 19,874 lines of these matter.** The others act only with an option, which stands beside them
in the table below. `--backend`, which chooses the route, does not count as an option here.

## In use by the product
The entries of `TRUSTED.md`.

| Entry | Files | Lines |
|---|---:|---:|
| `runtime/lean_native_rt.c` | 1 | 577 |
| `LeanNative/IR/LCNFIngest.lean` | 1 | 1,425 |
| `LeanNative/Driver/BuildExe.lean` | 1 | 1,556 |
| `LeanNative/Driver/Silent.lean` | 1 | 673 |
| `LeanNative/Driver/ReplaceGate.lean` | 1 | 1,020 |
| **Total** | **5** | **5,251** |

## Experimental, not relied on yet
Models of processors for the machine code backend. No claim about the product uses them, and `TRUSTED.md` does not
list them. When it does, they move to the table above.

| Entry | Files | Lines |
|---|---:|---:|
| `verification/machine-code/arm64/manifest.json` | 21 | 13,462 |
| `verification/machine-code/x86-64/manifest.json` | 535 | 80,677 |
| **Total** | **556** | **94,139** |

A manifest counts all files of the model, with our patch, that our theorems import, directly or not. Many of these lines are
proofs that the kernel checks, so the number is an upper bound for what a reader has to trust. It leaves out our own
definitions in the statements of the theorems, such as the meaning of the loop language: read those with the theorem.

## Named in `TRUSTED.md` without an entry
Its text relies on these files, but they do not count for the limit of entries. They count for the size of the product.

| File | Files | Lines | Only with |
|---|---:|---:|---|
| `LeanNative/Backend/ExtAttrs.lean` | 1 | 120 |  |
| `LeanNative/Backend/LLVMAst/Eval.lean` | 1 | 1,472 |  |
| `LeanNative/Backend/LLVMAst/PP.lean` | 1 | 571 |  |
| `LeanNative/Backend/LLVMAst/Syntax.lean` | 1 | 360 |  |
| `LeanNative/Backend/LLVMLower.lean` | 1 | 1,240 |  |
| `LeanNative/Backend/ParLower.lean` | 1 | 126 | `--dataflow-workers` |
| `LeanNative/Backend/RuntimeAbi.lean` | 1 | 207 |  |
| `LeanNative/Backend/SimdFnLower.lean` | 1 | 683 | `--simd` |
| `LeanNative/Backend/SimdLower.lean` | 1 | 448 | `--simd` |
| `LeanNative/Backend/TargetIR.lean` | 1 | 912 |  |
| `LeanNative/Driver/BackendMode.lean` | 1 | 230 |  |
| `LeanNative/Driver/BucketLaws.lean` | 1 | 84 |  |
| `LeanNative/Driver/BucketTable.lean` | 1 | 216 |  |
| `LeanNative/Driver/Carried.lean` | 1 | 149 |  |
| `LeanNative/Driver/CpuLevel.lean` | 1 | 117 | `--cpu` |
| `LeanNative/Driver/DivisorFold.lean` | 1 | 683 |  |
| `LeanNative/Driver/FoldFusion.lean` | 1 | 371 |  |
| `LeanNative/Driver/KernelBase.lean` | 1 | 35 |  |
| `LeanNative/Driver/KernelOffer.lean` | 1 | 263 |  |
| `LeanNative/Driver/KernelRoute.lean` | 1 | 517 |  |
| `LeanNative/Driver/LinearBitFold.lean` | 1 | 375 |  |
| `LeanNative/Driver/Main.lean` | 1 | 737 |  |
| `LeanNative/Driver/MatrixTranspose.lean` | 1 | 457 |  |
| `LeanNative/Driver/Par.lean` | 1 | 333 |  |
| `LeanNative/Driver/ParHeads.lean` | 1 | 81 | `--dataflow-workers` |
| `LeanNative/Driver/ParRecognise.lean` | 1 | 472 |  |
| `LeanNative/Driver/ParStack.lean` | 1 | 154 | `--dataflow-workers` |
| `LeanNative/Driver/ParityButterfly.lean` | 1 | 400 |  |
| `LeanNative/Driver/SegmentScan.lean` | 1 | 717 |  |
| `LeanNative/Driver/SortedSearch.lean` | 1 | 355 |  |
| `LeanNative/Driver/SourceRewrite.lean` | 1 | 408 |  |
| `LeanNative/Driver/TreeWalk.lean` | 1 | 388 |  |
| `LeanNative/Driver/VectorScalarize.lean` | 1 | 754 |  |
| `LeanNative/IR/ConstFold.lean` | 1 | 230 |  |
| `LeanNative/IR/IngestValidate.lean` | 1 | 594 |  |
| `LeanNative/IR/ToolchainOrigin.lean` | 1 | 158 |  |
| `LeanNative/IR/Types.lean` | 1 | 167 |  |
| `LeanNative/Transform/ParCheck.lean` | 1 | 323 |  |
| `LeanNative/Transform/Replace/Decode.lean` | 1 | 285 |  |
| `LeanNative/Transform/Replace/Install.lean` | 1 | 40 |  |
| `LeanNative/Transform/SimdLoopSpecialize.lean` | 1 | 1,494 | `--simd` |
| **Total** | **41** | **17,726** | |
| **Entries and named files** | **46** | **22,977** | |
| **The same without any option** | **39** | **19,874** | |

Not counted, although `TRUSTED.md` names them:

- `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`: text: names the functions for which two laws are false.
- `scripts/check_runtime_abi_sync.py`: a check in CI: if it is wrong, an error stays unseen, but it makes none.

## Trusted without a size here
These are not in this repository. They are far larger than everything above.

| What | Version | |
|---|---|---|
| Lean kernel, elaborator, compiler frontend, runtime and standard library | v4.37.1 | fixed by `lean-toolchain` |
| clang and LLVM: optimizer, code generator, assembler, `objcopy`, `nm` | not fixed | the clang of the Lean toolchain (23.1.3 in Lean 4.37.1) if it is there, else `clang`, `clang-18` or `clang-19` of the host |
| Linker: lld or the linker that clang calls | not fixed | LLD 23.1.3 in the toolchain of Lean 4.37.1, else that of the host |
| C library with its loader and threads | not fixed | that of the host; glibc on Linux |
| `/usr/bin/sha256sum`, called by the replacement gate | not fixed | that of the host |
| Operating system | not fixed | that of the host; CI uses the image `ubuntu-24.04` |
| CPU and memory | not fixed | that of the host; the manifests of the CPU models name the processors that were tested |
