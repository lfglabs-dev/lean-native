# Size of the trusted code

Written by `trusted_size.py --write`; CI compares it with the files. The number of entries has its own limit
(6, in `report.py`); this page has the size behind them, so an entry cannot hide what it holds.

**The product trusts 559 files with 87,780 lines of this repository:** its entries and the files that `TRUSTED.md` names
without an entry. What is outside this repository comes on top; see the end.

## In use by the product
The entries of `TRUSTED.md`.

| Entry | Files | Lines |
|---|---:|---:|
| `runtime/lean_native_rt.c` | 1 | 570 |
| `LeanNative/IR/LCNFIngest.lean` | 1 | 880 |
| `LeanNative/Driver/BuildExe.lean` | 1 | 1,289 |
| `LeanNative/Driver/ReplaceGate.lean` | 1 | 1,023 |
| `LeanNative/Driver/KernelOffer.lean` | 1 | 263 |
| `LeanNative/Driver/KernelRoute.lean` | 1 | 217 |
| `LeanNative/Driver/ImageRoute.lean` | 1 | 273 |
| `verification/machine-code/x86-64/entry/Main.lean` | 1 | 99 |
| `verification/machine-code/x86-64/entry/Entry/Gate.lean` | 1 | 149 |
| `verification/machine-code/x86-64/entry/Entry/Accept.lean` | 1 | 71 |
| `verification/machine-code/x86-64/entry/Entry/Code.lean` | 1 | 124 |
| `verification/machine-code/x86-64/entry/Entry/Files.lean` | 1 | 62 |
| `verification/machine-code/x86-64/manifest.json` | 535 | 80,677 |
| `verification/machine-code/x86-64/entry/Entry/Feature.lean` | 1 | 84 |
| **Total** | **548** | **85,781** |

## Experimental, not relied on yet
Models of processors for the machine code backend. No claim about the product uses them, and `TRUSTED.md` does not
list them. When it does, they move to the table above.

| Entry | Files | Lines |
|---|---:|---:|
| `verification/machine-code/arm64/manifest.json` | 21 | 13,462 |
| **Total** | **21** | **13,462** |

A manifest counts all files of the model, with our patch, that our theorems import, directly or not. Many of these lines are
proofs that the kernel checks, so the number is an upper bound for what a reader has to trust. It leaves out our own
definitions in the statements of the theorems, such as the meaning of the loop language: read those with the theorem.

## Named in `TRUSTED.md` without an entry
Its text relies on these files, but they do not count for the limit of entries. They count for the size of the product.

| File | Files | Lines |
|---|---:|---:|
| `LeanNative/Backend/RuntimeAbi.lean` | 1 | 204 |
| `LeanNative/Driver/KernelBase.lean` | 1 | 35 |
| `LeanNative/Driver/ParRecognise.lean` | 1 | 472 |
| `LeanNative/IR/LNIR0.lean` | 1 | 407 |
| `LeanNative/IR/ToolchainOrigin.lean` | 1 | 158 |
| `LeanNative/Transform/Replace/ArrayWrapper.lean` | 1 | 68 |
| `LeanNative/Transform/Replace/Decode.lean` | 1 | 285 |
| `LeanNative/Transform/Replace/Install.lean` | 1 | 40 |
| `scripts/check_runtime_abi_sync.py` | 1 | 180 |
| `verification/machine-code/MANIFEST.md` | 1 | 74 |
| `verification/machine-code/image/Image/Loader.lean` | 1 | 76 |
| **Total** | **11** | **1,999** |
| **Entries and named files** | **559** | **87,780** |

## Trusted without a size here
These are not in this repository. They are far larger than everything above.

| What | Version | |
|---|---|---|
| Lean kernel, elaborator, compiler frontend, runtime and standard library | v4.37.1 | fixed by `lean-toolchain` |
| clang and LLVM: optimizer, code generator, assembler, `objcopy`, `nm` | not fixed | the clang of the Lean toolchain (23.1.3 in Lean 4.37.1) if it is there, else `clang`, `clang-18` or `clang-19` of the host |
| Linker: lld or the linker that clang calls | not fixed | LLD 23.1.3 in the toolchain of Lean 4.37.1, else that of the host |
| C library with its loader and threads | not fixed | that of the host; glibc on Linux |
| Operating system | not fixed | that of the host; CI uses the image `ubuntu-24.04` |
| CPU and memory | not fixed | that of the host; the manifests of the CPU models name the processors that were tested |
