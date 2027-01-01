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
  against the symbol in the caller objects belongs to a direct branch that reaches this address in the final file, inside a function
  that is the one of the object and whose name is in the list `allowed` (see "Caller binding"). Unknown things are refused.
  The report has the address of the kernel and the `calls`: for each the address of the branch and the name of the function around it.
- **`check_sound`** `Image/Proof.lean`: if `check` accepts, then for every page size 2^k ≥ 4096 that divides the segment alignments,
  every load base allowed by it (0 for non-PIE) and every memory `m` with `Loaded`: the bytes at base + address are the
  proved bytes, readable, executable, not writable, no other address shows the same physical bytes, and each reported branch
  (`sites`, the addresses of the `calls`) goes there.
- **`check_complete`** `Image/Complete.lean`: every relocation of a caller object whose symbol can stand for the kernel is one of the `calls`.
  It rests on **`uses_complete`**, the same for one object and `uses`. What a section, a symbol and a relocation are, is said in
  `Image/Spec.lean`: relations on the bytes, written from the System V ABI, without an import and without the reader of the checker. See
  "Which uses, of which objects".
- **`uses_apart`** `Image/Complete.lean`: two of these relocations in the same section of the same object have branches as far from each other in the final file as in
  the object, and the calling functions of any other two do not overlap there. So two calling functions of the objects are not taken for one, and two of these relocations at
  different places have two different branches.
- **`caller_defined_once`** `Image/Complete.lean`: the given objects define each calling function once. A second definition is found also if it has no use of the kernel, and if its name has a version (`total@@V1`).
- **`calls_allowed`** `Image/Complete.lean`: every one of the `calls` lies in the range of a function of the final file that has the reported
  name, and this name is `allowed`. `kernel_undefined`: no caller object defines the kernel. `kernel_named_once`: no symbol of another name
  in the final file has an address in the kernel, except undefined ones, those of sections, files and thread-local variables, and on AArch64 local marks
  without a size whose name starts with `$`.
- **`callers_sound`** `Image/Proof.lean`, same assumptions: each use of the kernel that `uses` finds in a caller object is one of the
  `calls`, each of the `calls` comes from such a use, and in memory the whole calling function is readable, executable, not writable, and
  equal to the object byte by byte, except for the instructions with a relocation, which have one of the forms in `rewrites` (`Copied`).
  The branch is a call if it is one in the object, and a jump if it is one there; on x86-64 no prefix `66` shortens it.
- **`Image/Bytes.lean`**, not trusted and not used by the checker: two lemmas and the tactic `shift_bytes`, for proofs that compute `check` on a concrete
  file in the kernel of Lean. In the definitions that the tactic opens, they replace each read of a byte by a shift of one number, so that the kernel does not walk over the list of
  bytes for it. Reads in other definitions, such as `cstring`, stay as they are.
- **`loaded_exists`**: `Loaded` can be met for every file whose view is accepted, so `check_sound` is not empty for lack of a memory.
- **`call_correct`** `../arm64/installed`: `compile k = some bytes`, accepted file, loaded memory, `inBounds`, and pc at a reported
  branch: the model goes to the kernel and, if arguments and buffer are in place, the kernel returns with `K.denote k xs` (`After`)
  to the link register it was entered with. **`object_call_correct`** adds that the branch is the `bl` or `b` of the caller object. After
  a `b` the return is not to the next instruction. `call_correct` follows from it; its statement is the old one with the argument `allowed`.
- **`BUILD-EXE.md`**: what is missing until build-exe can choose this path, with the CPU check and who proves `inBounds`.

## Tests
From a fresh clone of the bundle (clang and lld 18.1.3, gcc 13.3, GNU ld 2.42, qemu 8.2.2; 8 cores):

| Check | Result |
|---|---|
| build `image` / `arm64/lower` / `installed` | 4 s, 0.6 GB / 74 s, 2.8 GB / 5 s, 0.8 GB |
| `test/Axioms.lean`, and those of the two theorems of `installed`: axioms of `check_sound`, `callers_sound`, `uses_complete`, `check_complete`, `calls_allowed`, `kernel_undefined`, `kernel_named_once`, `loaded_exists`, `call_correct`, `object_call_correct` | propext, Classical.choice, Quot.sound |
| leanchecker, 7 modules `Image.*` and `Installed.Call` | exit 0, exit 0 |
| `test/link.sh`: AArch64 non-PIE and static PIE under qemu; x86-64 the same, and with libc by lld and GNU ld, native | 8 programs, u64 sum and u32 compaction (x86-64: the proved step in a C loop), 23 cases each, 0 failures |
| `test/accept.sh`: clang, gcc and musl-gcc, -O0 to -O3, -Os and more flags, lld and GNU ld, static, non-PIE, PIE, static PIE | 534 programs accepted; 334 of them run with the right result |
| `test/lean.sh`: a Lean program linked by `leanc`, -O0, -O2, -O3, PIE and non-PIE, with the proved x86-64 sum | 6 of 6: right result, accepted |
| `test/tamper.py`, with `OLD` | 75848 checks, 0 wrong answers |

With the complete uses and the allowed callers (this version, 16 cores, AVX-512): `tamper.py` with `OLD` 79009 checks, 0 wrong answers; `accept.sh` 390 programs
accepted, 202 of them run with the right result (some pairs of compiler and linker do not link on that machine; the script names them); `lean.sh` 6 of 6.

The three counts of programs and checks above are from before the last rules (first segment, sizes, `DT_RELACOUNT`, `_DYNAMIC`, names). With these rules, on a machine
without AVX-512, GNU ld for AArch64 and musl: 220 programs of `accept.sh` accepted, none of them run; 67362 checks of `tamper.py`, 0 wrong answers. The AArch64 programs of
`link.sh` ran under qemu, 23 cases each, 0 failures.

With the rules on calling functions that are there twice, on distances and on names with `$` (this version, clang and lld 18.1.3, GNU ld for x86-64 only): `tamper.py` with `OLD` 67614 checks, 0 wrong answers. The checker
before these rules accepts a calling function that is there twice with its calls in the other order, and one whose second copy has no use, on both machines. The version 3437188c accepts the case with exchanged names, the second copy with a version, and on AArch64 the weak function with `$`.

`accept.sh` does not run the musl programs and those of `test/rewrite.c`, which only make the linkers rewrite instructions.
The checks of `tamper.py` are mostly changed programs; some are unchanged ones and valid links that must be accepted. It changes every kernel byte, every bit of
some calling functions, permissions, symbol, relocations (also RELR and their types in the object), RELRO, segments, a second mapping of the kernel's file page, calls and headers, cuts files,
and links with an exported, weak, duplicate or stripped symbol, `--wrap`, a shared library and `-N`. With `OLD`, a checker built from `22a67ea0`, each
case of a gap closed since then must be accepted by that one; these checks are counted too.
The script fails if a line with a case is never reached. The only exceptions: the cases for static glibc programs if no linker of the machine can make them, and
the cases about `__ehdr_start` and a hidden `.dynsym` if none of these programs has them. It says so then.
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
  a dynamic section with any tag but without these tables; `DT_NEEDED`, `DT_SONAME`, `DT_RPATH` or `DT_RUNPATH` with a name outside `.dynstr`;
- program headers outside the first segment, or `PT_PHDR` with another place (glibc and musl compute the load address from it);
- a position-independent program whose first segment is not at address 0 (the load address that Linux chooses can then be negative);
- a program header with a larger size in the file than in memory, or beyond 2^63 (not `PT_NULL`, which nobody reads, nor `PT_GNU_STACK`, which has no place);
  a dynamic section with two different sizes; an alignment of `PT_TLS` that is no power of two or above 65536;
- a relocation table that is not empty and has no `DT_RELAENT`, `DT_PLTREL` or `DT_RELRENT`: without `DT_PLTREL` musl takes 16 bytes for an entry, not 24;
- `DT_RELACOUNT` that counts more relocations than the table has (glibc applies them all);
- a `PT_DYNAMIC` in a static program at a fixed address: the start code of a static PIE of glibc would take `__ehdr_start` for its load address and apply the relocations
  and `mprotect` at other places; a note, `PT_TLS`, `PT_GNU_EH_FRAME` or `PT_GNU_PROPERTY` with one place in the file and another in memory;
- `_DYNAMIC` in `.symtab` that is not the address in `PT_DYNAMIC`, or is absent without an interpreter although there is a `PT_DYNAMIC`; no `PT_DYNAMIC` in a position-independent program
  (a static program at a fixed address may have neither);
  `__ehdr_start` that is not the start of the file in memory;
- two segments on one page of memory; tables of the dynamic linker in a writable segment; relocations of the dynamic section
  or beyond 2^63; in a static program, relocations between `__rela_iplt_start` and `__rela_iplt_end` that hit the kernel, whatever the type of their section.

`DT_RELA`, `DT_JMPREL`, `DT_RELR` and their sizes are read as the dynamic linker reads them, not through section headers;
relocation sections are read in addition. A tag that occurs twice is refused, except `DT_NEEDED`.

Who reads what, and the rule that makes the readers agree. "Start code" is that of a static program of glibc or musl. Fields whose
value is not checked are in the second table.

| Field | Read by | Rule |
|---|---|---|
| `e_ident`, `e_machine`, `e_version`, `e_flags`, `e_phentsize` | Linux, dynamic linker, start code | the one usual value for each machine |
| `e_type`, `e_phoff`, `e_phnum` | Linux; through it the dynamic linker and the start code | table in the first segment, in no other |
| `PT_LOAD` | Linux; the dynamic linker for its limits | `goodLoad`, `ordered`; first address 0 if position-independent |
| `PT_INTERP` | Linux by offset, dynamic linker by address | known name, both places the same |
| `PT_PHDR` | dynamic linker, musl start code: load address | the place of the table |
| `PT_DYNAMIC` | dynamic linker by address up to `DT_NULL`; musl start code: load address | same place in file and memory, equal sizes, ends inside, no relocation there; not in a static program at a fixed address |
| `PT_GNU_RELRO` | dynamic linker, start code of glibc: `mprotect` | sizes; no page of the kernel or of a compared function |
| `PT_TLS` | dynamic linker, start code: copies the file size into a new block, made from memory size and alignment | sizes; one place in file and memory; alignment a power of two up to 65536 |
| `PT_NOTE`, `PT_GNU_PROPERTY`, `PT_GNU_EH_FRAME` | Linux, dynamic linker, unwinder: only read | sizes; one place in file and memory; not on the kernel |
| `PT_GNU_STACK`, flags | Linux, dynamic linker | exactly one, not executable |
| `DT_RELA`, `DT_JMPREL`, `DT_RELR`, sizes, `DT_RELAENT`, `DT_PLTREL`, `DT_RELRENT`, `DT_RELACOUNT`, `DT_PLTGOT` | dynamic linker, start code: places that are written | all places computed; tables cannot be written; the tag for the entry size present and usual; count inside the table |
| `DT_SYMTAB`, `DT_STRTAB`, `DT_STRSZ`, hash tables, `DT_NEEDED` | dynamic linker; start code of a static PIE of glibc | the one `SHT_DYNSYM` section and its names |
| other tags | dynamic linker | in `knownTags`, once each; every other tag is refused |
| `_DYNAMIC`, `__ehdr_start`, `__rela_iplt_start`, `__rela_iplt_end` | start code, as symbols that the linker resolved | the addresses in `.symtab`, compared with the headers; the table between the last two is read |

Read, but the value is **not** checked:

| Field | Read by | Why it is left open |
|---|---|---|
| `e_entry` | Linux, dynamic linker: where the program starts | the theorems speak of a run that is at a reported branch; they do not say that the program gets there |
| `PT_GNU_STACK`, size in memory | musl: size of the stacks of new threads | a stack that is too small is a fault of the program, not of the kernel's bytes; the CPU theorems ask for a mapped stack |
| contents of `PT_NOTE`, `PT_GNU_PROPERTY`, `PT_GNU_EH_FRAME` | Linux and dynamic linker (BTI, shadow stack), unwinder | they can forbid indirect branches; the checked calls are direct. The return is covered by the CPU theorem only without a shadow stack |
| `PT_DYNAMIC`, flags | glibc: whether it writes addresses into the dynamic section | the section counts as written in any case |
| `DT_INIT`, `DT_FINI`, their arrays and the symbols `__preinit_array_start`, `__init_array_start` and their ends; which file a `DT_NEEDED` name, a run path or a version leads to; `DT_FLAGS` other than `DF_TEXTREL` | dynamic linker, start code: which code runs before `main` | that code is outside the claim, see "Trusted" |

The tables were made from knowledge of Linux, glibc and musl, not by a tool; they are no proof that no other field matters.

## Trusted
- `Image/Loader.lean` as a description of the Linux loader, dynamic linker and OS: what PT_LOAD puts where, with which permissions;
  and the list of places that relocations write (`writes`, computed in `View.lean`). It is a definition, not a theorem about Linux.
- Nothing, no code that runs before `main` either, calls `mprotect` or remaps these pages later. The file that runs is the file that was checked, and it does not have the name of a library that it or `LD_PRELOAD` loads.
- If the start code of a static program uses `_DYNAMIC`, `__ehdr_start` or one of the two `__rela_iplt` symbols, it uses the address that `.symtab` gives, and it applies no
  other tables. If `.symtab` lacks one of them, the start code does not use it (in a static program `_DYNAMIC` can be absent only at a fixed address
  and without `PT_DYNAMIC`; in a program with an interpreter it can always be absent, because the dynamic linker does not use the symbol).
  The instructions of the start code are not compared, and glibc before 2.35, which
  computes its load address from the first word of the global offset table, is not covered for static PIE.
- The CPU model, and `Agree`: its memory holds what `Loaded` describes.
- The compiler of the caller, up to its object file: that the source call became this call instruction, with arguments as `Before` wants.
- Lean's compiler for running `check`: acceptance is seen by running it, no kernel-evaluated proof for a concrete file.
- `Image/Spec.lean` as a description of ELF: sections, symbols, relocations, and the names above. It says what the theorems about uses mean, and is read by people, not proved.
- **Not trusted: the linker**, for the kernel bytes and the checked calls; nor the object writer.

## Which uses, of which objects
The statement is about the objects that are given to `check`, and about no other file.

- **The kernel** in an object is every symbol, of any table, binding and type, with one of three names (`Spec.Names`): the name itself, the name with a
  version (`name@V`, `name@@V`), and `__real_name`, which `--wrap` turns into the name. This is a rule about spelling, not a theorem about what a linker resolves: options
  such as `--defsym` can send any other name there, and `--wrap=K` sends `K` to a kernel with the name `__wrap_K`. The last two are refused. The first must be global, without a type and
  undefined.
- **A use** is an entry of any section of type `SHT_RELA` or `SHT_REL` (`Spec.IsReloc`) with such a symbol, whatever section it changes. So the
  theorem has no condition "allocated": a use in a section that is not loaded is refused.
- **Refused, because the statement could not cover it**: `sh_link` that does not name the one table of symbols (the relocation numbers would count in another table),
  a second relocation table for a section, `SHT_REL`, a table with other entry sizes, a relocation with a symbol number outside the table, a section of an unknown type.
- **The object that defines the kernel** is written by `image object` and has no relocations. It must not be in the list: `check` refuses an object that defines
  the kernel, and `kernel_undefined` says so. A second object that defines it does not link, unless
  the linker is told to allow it; then `.symtab` names one of the two, and the bytes at that one are compared.
- **The caller** of a use is the function symbol of the object whose range holds the branch. If more than one symbol has a range with the branch in it, all their names must be allowed.
  The name is the one of the machine code: a compiler may inline a function into another one, and then the other one holds the call and has to be allowed.

The gaps that this closes, each with a test in `test/tamper.py` that the checker before accepts:
- **A use in a section that is not loaded** was left out without a word.
- **A calling function that is in the file twice.** Two objects define `total`, and the linker may keep both (`--allow-multiple-definition`): the symbol is the first one, but
  the code of the second one stays and has its own call. The checker before reported the first call two times and said nothing of the second. It is not enough that the calls
  differ: if the two functions call the kernel and a helper in the opposite order, and in the first copy both calls reach the kernel, then each object has a call at the place where it wants
  one, and the second copy is still not seen. So now calls from one section of one object must keep their distances, all other calling functions may not overlap in the final file, and no two symbols of the objects may define the name of one, with or without a version: the linker can leave the version out in the final file.
- **Exchanged names.** `total`, `decoy` and `anchor` are in one section, and in the final file `total` and `decoy` have each other's name. If the jump of `decoy` is made to reach the kernel, the
  checker before finds the call of `total` there and does not see the real one. Now the distance to the call in `anchor` is wrong. Without a second call in the section nothing shows the exchange: see the next paragraph.
- **`sh_link` was not read.** The checker took all symbols from the one `.symtab`. In the test the relocations name a section that is a copy of it with another symbol
  for one number, but has the type `SHT_PROGBITS`. That is no table of symbols, so it is a malformed object and not a use by `Spec`; no compiler makes it, and lld reads the `.symtab`
  whatever `sh_link` says.

Not covered by the theorem: objects that nobody gave to `check`, so also a second copy of a calling function that comes from such an object; an address of the kernel that is computed without its symbol; a second name for the *calling* function
in the final file; symbols that the command line of the linker makes (`--defsym`), as far as `.symtab` does not show them (those that it shows are refused, `kernel_named_once`; the marks
of AArch64 that it leaves out start with `$`, and an AArch64 object with a symbol of such a name that is not local is refused, also if the symbol has nothing to do with the kernel). **A use is found by its name.** An object that is written for it can reach the kernel
without the name: it holds an empty section `.text.sum_u64`, which the linkers join with the one of the kernel, and calls the start of this section. Both linkers link that, and `check` accepts it without
a word. The same holds for each address outside its own section. No compiler writes such a call, but `check` does not protect against an object that was made to deceive it.
`SHT_LLVM_ADDRSIG` lists symbol numbers; it is no relocation and nothing loads it.

## Caller binding
Every relocation against the kernel's name in the caller objects must be a direct call (AArch64 `CALL26`/`JUMP26`, x86-64 `PC32`/`PLT32` on
`call`/`jmp`). The calling function is found by name in the final file, must have the size of the one in the object, and the branch at that offset must hit the kernel. This
excludes PLT, GOT, interposition, `--wrap`, taken addresses. `check_complete` says that no
such relocation is left out, `check_sound` where the branches go. **Not** checked: objects that are not given to `check` and computed
calls that do not name the symbol. LTO callers are refused.

The whole calling function is compared with the object. Fixed: every byte without a relocation, and at a relocation every bit
outside the address. The linker may leave the instruction as it is or, by `rewrites` in `Image/Caller.lean`, change it so:
- x86-64, address of 4 bytes (`64`: 8 bytes in `movabs`): `PC32`, `PLT32`, `32`, `32S`, `DTPOFF32`, `TPOFF32` no change; `GOTPCREL`, `REX_GOTPCRELX`: `mov` to `lea`
  or to `mov $`; the latter also `test`, `cmp`, `add` and the like to their form with a constant; `GOTPCRELX`: `call *` to `addr32 call`, `jmp *` to
  `jmp` and `nop`; `GOTTPOFF`: `mov`, `add` to the form with a constant, or `lea`; `TLSGD`, `TLSLD` with the call after them to initial or local exec.
- AArch64, the immediate field: `ADR_PREL_LO21`, `ADR_PREL_PG_HI21(_NC)`, `ADD_ABS_LO12_NC`, `LDST8` to `LDST128`, `ADR_GOT_PAGE`, `LD64_GOT_LO12_NC`, `LD64_GOTPAGE_LO15`,
  `TLSLE_ADD_TPREL_HI12`, `LO12(_NC)`, `CALL26`, `JUMP26` (`nop` if the object calls the function weak and undefined); neighbours `adrp`, `add` to `nop`, `adr`, and `adrp`, `ldr` to `adrp`, `add` or
  `nop`, `adr`; `TLSIE` to `movz`, `movk`; `TLSDESC` to `movz`, `movk`, `nop`, `nop` or `adrp`, `ldr`, `nop`, `nop`, the same way for all uses of a variable.

Every other type is refused. **Not compared: the addresses themselves**, except for the branches to the kernel. A linker that sends another call or a variable of the
calling function to a wrong place is accepted; it is also not checked that a function replaced by `nop` is absent. Other functions of the callers are not looked at.
**The function is found by its name in `.symtab` of the final file.** What is there must have the permitted form of the function in the object. That is no proof that the linker took it from this object: a file
that leaves a correct copy under the name, or gives the name to another function of the same form, and runs other code is not noticed.
A prefix `66` before the branch is refused, also when it is in the object and when other prefixes stand between. (That can hit a harmless constant that ends in `66`.)

## Limits
- x86-64: the theorem of this package ends at `Installed`. `../x86-64/installed` joins it with the processor model and the proved lowering
  (`../x86-64/lower`). The x86-64 bytes tested here are those of the sum and of one proved compaction step of 16 words
  (`Kernels.Compact.code`); the loop around the step is C test code. These tests need AVX-512 to run.
- Refused although harmless: stripped files, `--emit-relocs`, a calling function that the objects define twice, also if the linker keeps only one of them (COMDAT groups, `--gc-sections`), if the second
  symbol is a variable or `static`, or if the two are versions of one name, two entries of a relocation table for one place, on AArch64 a symbol that is not local and whose name starts with `$`, two
  calling functions that the linker made one (`--icf`), an object with a use that is given twice, a kernel called through a table (`gcc -fno-plt`), other code models
  than small (x86-64), calling functions with a branch to a linker's veneer in place of an instruction (errata of Cortex-A53). LTO callers cannot be checked.
- A hidden weak kernel symbol becomes local when linked and is then accepted; the final file shows no difference.
- Unknown segment, section or relocation types of other toolchains are refused until someone adds them. Only ELF, only 64-bit little-endian.
- `inBounds` is a hypothesis of `call_correct`. No speed was measured. AArch64 programs ran under qemu, not on hardware.
