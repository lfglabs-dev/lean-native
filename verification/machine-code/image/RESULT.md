# PART 2: from proved bytes to a checked executable

On the ARM64 lowering of #378. New files only: package `verification/machine-code/image` (core Lean, no
CPU model) and `../arm64/installed` (joins it with `compile_correct`). `vendor/` unchanged, no sorry, no native_decide, no new axioms.

## What exists
- **Writer** `Image/Object.lean`, untrusted: ELF64 object for AArch64 and x86-64, one hidden function symbol per kernel, 16-byte
  alignment, no relocations, non-executable stack note. No assembly text, C or LLVM for these bytes.
- **Checker** `Image/Check.lean`, pure and total, on the bytes of the final file. `check` accepts only if the symbol is there
  exactly once, not weak, not IFUNC, not exported; the proved bytes lie at its address, aligned 16, in a segment that is
  readable, executable and not writable; no other segment, RELRO or relocation touches these pages or bytes; no other
  segment maps the same page of the file; and every relocation
  against the symbol that it finds in the allocated sections of the caller objects belongs to a direct branch that reaches this
  address in the final file. Unknown things are refused.
- **`check_sound`** `Image/Proof.lean`: if `check` accepts, then for every page size 2^k ≥ 4096 that divides the segment alignments,
  every load base allowed by it (0 for non-PIE) and every memory `m` with `Loaded`: the bytes at base + address are the
  proved bytes, readable, executable, not writable, no other address shows the same physical bytes, and each reported branch
  (`sites`) goes there. That the search finds every use of the symbol is code of the checker, not part of the theorem.
- **`loaded_exists`**: `Loaded` can be met for every file whose view is accepted, so `check_sound` is not empty for lack of a memory.
- **`call_correct`** `../arm64/installed`: `compile k = some bytes`, accepted file, loaded memory, `inBounds`, and pc at a reported
  branch: the model goes to the kernel and, if arguments and buffer are in place, the kernel returns with `K.denote k xs` (`After`)
  to the link register it was entered with. The theorem allows `bl` and `b`: it does not say that the final file has the same one
  as the caller object, and after a `b` the return is not to the next instruction.
- **`BUILD-EXE.md`**: what is missing until build-exe can choose this path, with the CPU check and who proves `inBounds`.

## Tests
From a fresh clone of the bundle (clang and lld 18.1.3, GNU ld, qemu 10.0.13; 16 cores):

| Check | Result |
|---|---|
| build `image` / `arm64/lower` / `installed` | 7 s, 0.5 GB / 1 min 51 s, 2.8 GB / 6 s, 0.8 GB |
| axioms of `check_sound`, `loaded_exists`, `call_correct` | propext, Classical.choice, Quot.sound |
| leanchecker, 6 modules `Image.*` and `Installed.Call` | exit 0, exit 0 |
| `test/link.sh`: AArch64 non-PIE and static PIE under qemu; x86-64 the same, and with libc by lld and GNU ld, native | 8 programs, u64 sum and u32 compaction (x86-64: the proved step in a C loop), 23 cases each, 0 failures |
| `image check` on both kernels of these programs | 16 of 16 accepted |
| `test/lean.sh`: a Lean program linked by `leanc`, PIE and non-PIE, with the proved x86-64 sum | right result, accepted |
| `test/tamper.py` | 29332 checks, 0 wrong answers |

The checks are mostly changed programs; some are unchanged ones and valid links that must be accepted. The tamper test changes every kernel byte (25878 programs), permissions, symbol, relocations (also RELR), RELRO, segments, a second mapping of
the kernel's file page (208 programs), calls and headers, cuts files, and links with an exported, weak, duplicate or stripped symbol, `--wrap`, a shared library and `-N`.
A few changes are harmless and must stay accepted; the test checks this too.
Tried by hand before the rule on file pages: zig 0.14.1 programs for AArch64 with musl (run under qemu) and glibc (accepted, not run).

## One physical byte at two addresses
Segments that are neighbours in the file often share a page of it; then this page is mapped twice, privately. The first store
gives the writer its own copy, so the kernel's bytes never change, but before it both addresses show one physical page. The
assumption `Apart` of the x86-64 proofs (no physical byte at two addresses) is therefore false for such files, although
harmless. Decision: `check` **refuses** them, and `check_sound` proves the part of `Apart` that concerns the code (`Installed.alone`), from
`Loaded.shared`. Programs must be linked with `-z separate-loadable-segments` (lld) or `-z separate-code` (GNU ld); lld's default layout
is refused if the kernel's page is shared. Still to be assumed by the x86-64 lowering: buffers and stack have physical pages of
their own (true once they are writable in the page table), and nobody maps the program file again (`mmap` of `/proc/self/exe`).
Two read-only pages can still show one physical byte, so full `Apart` over all addresses is not true of Linux; it should be
asked only of the bytes that are written and those that must not change.

## Files that the loader reads in another way than the checker
Refused by `view` (checked by the program; the theorems take `Loaded` as given). Each has cases in `test/tamper.py` that the
checker before accepted:
- an interpreter that is not a usual one of glibc or musl (such as the program itself, which is then mapped twice), two interpreters, or a name that is not
  where it is loaded; a needed library with a path or without `.so` in its name (it could be the program itself);
- a segment that is executable and not readable; on AArch64 an alignment below 65536;
- `.dynsym` and `.dynstr` that are not what `DT_SYMTAB`, `DT_STRTAB` and `DT_STRSZ` name, or more than one `SHT_DYNSYM`; symbols that the hash tables reach behind the end of `.dynsym`;
- program headers outside the first segment, or `PT_PHDR` with another place (glibc and musl compute the load address from it);
- two segments on one page of memory; tables of the dynamic linker in a writable segment; relocations of the dynamic section
  or beyond 2^63; in a static program, relocations between `__rela_iplt_start` and `__rela_iplt_end` that hit the kernel, whatever the type of their section.

`DT_RELA`, `DT_JMPREL`, `DT_RELR` and their sizes are read as the dynamic linker reads them, not through section headers;
relocation sections are read in addition. A tag that occurs twice is refused, except `DT_NEEDED`.

## Trusted
- `Image/Loader.lean` as a description of the Linux loader, dynamic linker and OS: what PT_LOAD puts where, with which permissions;
  and the list of places that relocations write (`writes`, computed in `View.lean`). It is a definition, not a theorem about Linux.
- Nothing calls `mprotect` or remaps these pages later. The file that runs is the file that was checked, and it does not have the name of a library that it or `LD_PRELOAD` loads.
- The start code of a static program applies the tables that `PT_DYNAMIC` or the two `__rela_iplt` symbols name, and no others.
- The CPU model, and `Agree`: its memory holds what `Loaded` describes.
- The compiler of the caller, up to its object file: that the source call became this call instruction, with arguments as `Before` wants.
- Lean's compiler for running `check`: acceptance is seen by running it, no kernel-evaluated proof for a concrete file.
- **Not trusted: the linker**, for the kernel bytes and the checked calls; nor the object writer.

## Caller binding
Every relocation against the kernel's name in an allocated section of the caller objects must be a direct call (AArch64 `CALL26`/`JUMP26`, x86-64 `PC32`/`PLT32` on
`call`/`jmp`). The calling function is found by name in the final file and the branch at that offset must hit the kernel. This
excludes PLT, GOT, interposition, `--wrap`, taken addresses. This rule is carried out by the
checker's code; `check_sound` covers the branches it reports. **Not** checked: objects that are not given to `check`, computed
calls that do not name the symbol, sections that are not loaded (debug information), and LTO callers (refused).

## Limits
- x86-64: the theorem ends at `Installed`; there is no join with a processor model. The proved x86-64 bytes are those of the sum (`origin/main`)
  and of one compaction step of 16 words (`Kernels.Compact.code`, `origin/main`). The loop around the step is C test code; **a whole proved
  x86-64 compaction does not exist**. These tests need AVX-512 to run.
- Refused although harmless: stripped files, `--emit-relocs`, two calling functions with one name. LTO callers cannot be checked.
- A hidden weak kernel symbol becomes local when linked and is then accepted; the final file shows no difference.
- Unknown segment, section or relocation types of other toolchains are refused until someone adds them. Only ELF, only 64-bit little-endian.
- `inBounds` is a hypothesis of `call_correct`. No speed was measured. AArch64 programs ran under qemu, not on hardware.
