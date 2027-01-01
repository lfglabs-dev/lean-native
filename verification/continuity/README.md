# Proof continuity: Linux x86-64 hybrid vertical slice (`continuity.v3`)

## Commands

Offline inventory + `AxiomAudit` check (Python 3 + Git only; no compiler or network):

```sh
python3 -B verification/continuity/report.py --require-l3
python3 -B verification/continuity/test_report.py
python3 -B verification/continuity/slice.py > /tmp/SipMain.lean
```

Size of the trusted code in files and lines ([TRUSTED_SIZE.md](TRUSTED_SIZE.md)), with the change against another commit:

```sh
python3 -B verification/continuity/trusted_size.py --base origin/main
```

How many native functions meet the decided premise of `pipeline_emit_llvm_rt_from`, the theorem about emitted code that calls
the runtime, how many of them pass the two checks of `pipeline_emit_llvm_rt_counts`, `countsOK` (a bound on the references that a function takes) and
`readsOK` (a `cases` or an allocation comes before each field read and each reuse), and what blocks the others (requires a build of `LeanNativeProofs`). `readBounds` in the script has the bounds for declared functions;
they were read in the C code and are not proved. The set is the one that `Measure.lean` calls
native; the counts of functions that `main` reaches are parts of it:

```sh
lake env lean --run verification/continuity/MeasureRuntimeCalls.lean benchmarks/ordinary/programs/*.lean
```

What keeps native functions out of the ingestion theorem `ingest_sound_closed_world`: the constructs without a rule, ranked, and an
optimistic upper bound for the functions that a rule for them would add (requires a build of `LeanNativeProofs`). The bound assumes that
lowering and validation also succeed for the newly admitted code, that all other conditions of the theorem hold for it, and that the
extended theorem can be proved; the script does not check this. One run over all 24 programs can use 16 GB of memory. Runs over single
programs need less; their rows can be added up, except that the best choice of rules must be computed again from all rows:

```sh
lake env lean --run verification/continuity/MeasureIngestBlockers.lean benchmarks/ordinary/programs/*.lean
```

Live mechanical ELF cross-boundary validation + authenticated `L4` report (requires built
`.lake/build/bin/lean-native` on Linux x86-64):

```sh
python3 -B verification/continuity/validate_artifact.py --self-test
python3 -B verification/continuity/validate_artifact.py --require-l4 --out /tmp/sip_l4_receipt.json
python3 -B verification/continuity/report.py --artifact-receipt /tmp/sip_l4_receipt.json --require-certified
```

## The map of all routes

[`map.json`](map.json) is the source of [`docs/proof-continuity-map.md`](../../docs/proof-continuity-map.md): each step of
`build-exe`, its class (proved, conditionally proved, validated, tested, trusted), the theorems with every premise and who
gives it, and one row for each assumption. `report.py` takes `CONTRACTS` from it
and refuses a map whose list is not the one in `REQUIRED`.

```sh
python3 -I verification/continuity/proof_map.py --check            # no compiler; also in test_report.py
python3 -I verification/continuity/proof_map.py --check-premises   # the main package; needs `lake build LeanNativeProofs`; also reads the axioms
python3 -I verification/continuity/proof_map.py --check-premises --package x86   # also `arm64`, `arm64-plans`, `image`: build that package first
python3 -I verification/continuity/proof_map.py --write            # after a change of map.json or levels.json
```

### What the checks of the map say

- `--check` (Python only): each function of the call path exists and its caller names it; each theorem exists once, and is in
  `AxiomAudit` or has a written reason why not (the packages outside the main one, and single steps); the class of an edge
  agrees with the premises of its theorems; the page is what the data gives.
- `--check-premises` (needs Lean and a build): Lean reads the hypotheses of each compiled theorem, also those inside the
  definitions of its conclusion, and compares name, place and text with the data, in both directions. It also reads the axioms of each theorem.
  Where a theorem asks for a structure of `BUNDLES` (`RuntimeLawsFrom`, `RtLawsOn`), each field of it is read as a premise of its own.
- The table of transformations has no premises of its own. Each theorem that it names must be registered in `theorems` and stand at the edge of
  the row, so the two checks above and the check of `AxiomAudit` apply to it; the page shows its open premises from there. For the passes of the edge `opt`,
  `--check` also asks that what the theorem gives names the function that the pipeline runs. A pass may be called proved only if the theorem gives
  `PassSound ext Adm (fun _ => True)` of that function, with no premise besides those of the definition (`SOUND` and `ONLY` in `levels.py`).
- A premise that is called closed (given by `step` or `run`) must have, letter by letter, one of the texts in `CLOSED_FORMS` in `proof_map.py`.
  So a law of the runtime or a condition on the program cannot be called closed by a change of this data alone.
- Tables in `proof_map.py` fix what the premise check looks into: `RESULT_SHAPES`, the definitions that describe a
  result and are not entered; `PACKAGES`, where Lean runs, what it imports, where the sources stand and which modules count as ours;
  `DATA_TYPES`, the types that an argument may have without being listed as a premise; `CARRIERS`, the types of data that hold a
  condition, so that an argument of such a type is a premise; `OUTSIDE`, the names in what a theorem gives that are not looked into. The name of a
  theorem gives its package, and its file must be a source of that package. So a condition cannot be hidden in one of these ways by a
  change of this data alone.
- **No check finds a false sentence.** What a person wrote in `map.json` is published as it stands: `says` of an executable, `statement`, `input`,
  `seen`, `stock` and `theorem` of a violation, the notes of a pass, `not_covered`, the trust table. Change one to a falsehood, run `--write`, and
  the page has it and `--check` passes. What is checked of such a row is that the files, functions, tests, edges and laws that it names exist, and that
  a text quoted from another place stands there. The digest `TREE` in `report.py` says that the data changed, not that it is right, and whoever changes
  the data can update it. So a change of a sentence needs a reader who opens the code that it names.
- No check: whether the sentence for a premise is a good description of its Lean text, which of the open laws it belongs to,
  whether a theorem speaks about the function that production runs, and which theorems of an edge are its general ones. Only the
  premises of the general ones are listed as open. These were done by reading. `report.py` pins this data, so a change is seen.
  An edge may be called proved only with the general theorems that `PROVED` in `proof_map.py` names.
- No check in the map: what a definition inside a premise or an equation means. When `validateDecl` accepts more, the text of the
  theorems stays the same. Such a change is in the sources, whose digests `report.py` compares: `TREE` for the main package and
  `MACHINE_TREE` for the packages in `verification/machine-code`. The CPU models that `fetch.sh` loads are fixed by the manifests
  there. A changed digest says that somebody must look, not what changed in meaning.

### The five tables of the coverage

[`levels.py`](levels.py) makes the parts "Coverage at five levels", "Known violations" and "Unsupported, by edge" of the page.
The sentences and the list of passes, routes and violations are in `map.json`, written by hand (see above for what no check finds); the numbers are in [`levels.json`](levels.json), one row for
each function of each program. [`MeasureLevels.lean`](MeasureLevels.lean) finds which pass changes what, which functions `main` reaches,
and which functions are on a cycle of calls; `Measure.lean` and `MeasureRuntimeCalls.lean` decide the conditions of the theorems;
`MeasureIngestBlockers.lean` finds the constructs that keep functions out of `ingest`.

```sh
lake build LeanNativeProofs
python3 -I verification/continuity/levels.py --measure              # what is missing, or everything again; one program at a time
python3 -I verification/continuity/levels.py --measure bit_count    # one program again
python3 -I verification/continuity/proof_map.py --write
```

`levels.json` has the commit, the date and a digest for each group of files on which the numbers depend. When one of them changes,
`--check` prints a warning that says which; it does not fail. The page has only what the measure gave, and `--check` compares all of it. The next `--measure` then starts from nothing; if only
`MeasureIngestBlockers.lean` changed, it runs that script alone. To add a violation,
add a row to `violations` in `map.json`: link to the register if it tells the case, and name a test or write "no test".

When `--check-premises` says that the map forgets a premise, add it to the theorem in `map.json` with its law. Do not
change the theorem to fit the map. A premise can be called closed only when its text is, letter by letter, in
`CLOSED_FORMS` (`proof_map.py`); add a text only for something that every run fulfils. Where a theorem asks for a structure of `BUNDLES`,
each field of it is a premise of its own. `statement` is the SHA-256 of the whole statement as Lean prints it with all types, so
that an argument which is no assumption, such as `(x : Empty)`, cannot come in unseen. After a change read the new
statement, then copy the value from the message.

[`Measure.lean`](Measure.lean) says for one program which functions fulfil the conditions of the theorems on the edges
`ingest`, `opt`, `lower` and `heap`. The page explains the numbers.

```sh
lake env lean --run verification/continuity/Measure.lean FILE.lean   # needs `lake build LeanNativeProofs`; prints JSON
```

[`ownership.json`](ownership.json) says for 100 runtime functions which arguments they take and which they borrow. The page is
[`docs/runtime-ownership.md`](../../docs/runtime-ownership.md). **Each row is an assumption**, read from the `@&` marks of the
toolchain; no theorem proves one.

```sh
python3 -I verification/continuity/ownership.py --check          # no compiler; also in proof_map.py --check
python3 -I verification/continuity/ownership.py --check-source   # makes the table again from its sources; needs `lake build lean-native`
python3 -I verification/continuity/ownership.py --test           # runs the functions and looks at reference counts; needs clang
python3 -I verification/continuity/ownership.py --write          # after a change of the toolchain or of the shims
```

[`runtime-laws.json`](runtime-laws.json) has one row for each known statement about code outside the module that a theorem of the package `main` in the map takes as a
premise, and for the laws of `NatShimSpec` and `SumLaw`, which no theorem of the map takes. The premises of the other packages (`image`, `arm64`, `x86`, `arm64-plans`; `UNSCANNED`) are not read, and some speak about outside
functions, such as `Entry.Others` in `x86`. `STRUCTURES` and `DEFINITIONS` in [`runtime_laws.py`](runtime_laws.py) list the laws; the page is
[`docs/runtime-laws.md`](../../docs/runtime-laws.md). **Each row is an assumption.** Change a law and its row together.

- `source` and `statement` are hashes of the Lean text and of the statement as Lean prints it with all types. `definitions` has a hash of each
  project definition behind a statement. The passes in `PASSES` are hashed too, but what only their bodies name is not followed. No command writes these three: read what changed, correct
  the rows, then copy the values from the messages. A hash says that something changed, not that the prose is right.
- `users`, `theorems` and `code` are computed from the compiled project. The page states the rules and what they miss.
- What the check finds about outside functions in a premise, and is no law, needs a reason in `NO_ROW`. It is a search by the form of types and can miss a
  premise; `LIMITS` names the limits that are known. What counts are the hypotheses of the theorem itself: `map.json` lists them, and `--check-premises`
  compares each, and a hash of the whole statement, with the compiled theorem, without this search.

```sh
python3 -I verification/continuity/proof_map.py --check            # no compiler: rows, Lean text, page, and the links in map.json
python3 -I verification/continuity/proof_map.py --check-premises   # also the compiled statements and who uses them; test_report.py too
python3 -I verification/continuity/proof_map.py --write-uses       # needs `lake build LeanNativeProofs`; then writes both pages
```

## Certified frontier (`continuity.v3`)

`report.py` pins the reviewed Git tree across `INPUTS` (`TREE`) and the sources in
`verification/machine-code` (`MACHINE_TREE`), and verifies that every
theorem cited in `CONTRACTS` or `SLICE_INSTANCES` exists at a unique source location and, in the main
package, is registered in `LeanNative/Proofs/AxiomAudit.lean`'s `pureKernelTheorems`
(`only [propext, Classical.choice, Quot.sound]`, `0 sorryAx`, `0 native_decide`,
`0 trustCompiler`, `0` `bv_decide` SAT axioms).

Maturity levels are strictly separated:

- **L0**: Unverified boundary (explicit TCB).
- **L1**: Syntactic per-run translation validation or differential evidence (`ingest`:
  `IngestCert.validateDecl = true` across all 8 `SipRound.lean` and `SipMain.lean`
  declarations in `LeanNative/Tests/ContinuitySliceTests.lean`).
- **L2**: Independently verified transformation/model under explicit interface assumptions
  (`heap`: `sipRoundV1Boxed_omni_distinct` and `sipRoundV1Boxed_aliased_rc1_rejected` on
  `l_sipRoundV1___boxed` in `OmniEval`).
- **L3**: Compositionally verified production path with discharged preconditions in the
  pure Lean 4 kernel (`lnir0_to_emitted_llvm_ir`: `opt` -> `cone` -> `lower` -> `attrs` ->
  `print`, connecting universal 64-bit `SipRound` source specifications and `LNIR0`
  `OmniEval` through `optimizeModuleCore`, `BuildExe.closeNativeCone` (`selected`),
  DAG `.jp`/`.jmp` + default-`cases` SSA lowering, `ExtAttrs.emitModuleLLVMExtAttr?`, and
  `LLVMAst.parseModule` to `LLVMAst.execFn` for all `2^128` 64-bit input pairs). A build runs
  the stage `unpackLoops` before `optimizeModuleCore`; `unpackLoops_sipRound` proves that it
  leaves this module as it is.
- **L4**: Validated final executable artifact bound to exact SHA-256 digests and an
  explicitly bounded TCB (`lnir0_to_validated_x86_64_elf`, awarded **only** when
  `validate_artifact.py` produces a `continuity.artifact.v1` receipt).

`BackendReceipt.proved_decls` from `lean-native build-exe` remains an AST round-trip
eligibility flag, never a semantic proof; `report.py --require-certified` fails closed
without an authenticated `continuity.artifact.v1` receipt and rejects raw `BackendReceipt`
inputs.

## What `validate_artifact.py` checks on the live hybrid ELF

Running `lean-native build-exe --backend=hybrid --lto=off` once with
`LEAN_NATIVE_KEEP_WORK_DIR` preserves `stock.c`, `lean_native_rt.bc`, `stock.o`, `lnir.o`,
`sip_main.lnir.ll`, and `sip_main` before temporary cleanup and checks:

1. **C / LLVM IR ABI alignment:** `stock.c` strips all 13 native definitions down to
   `extern` prototypes (`uint64_t l_sipRoundV1(uint64_t, uint64_t)`), `.lnir.ll` defines
   `define ccc i64 @l_sipRoundV1(i64, i64)`, and every non-intrinsic `call` satisfies
   `callSiteExtAttrSafe` (no unannotated narrow `i1`/`i8`/`i16` call arguments/returns).
2. **Symbol partition & relocations:** `stock.o` and `lnir.o` have zero overlapping strong
   global definitions, `<_lean_main>` in `stock.o` has a direct `R_X86_64_PLT32` relocation
   to `l_sipRoundV1`, `<_lean_main>` in the final ELF resolves `callq` directly to
   `<l_sipRoundV1>`'s VMA, and `<l_sipRoundV1>` (29 bytes) and `<l_rotl64Sip>` (17 bytes)
   contain **0** internal relocations.
3. **Pure-kernel x86-64 `.text` equivalence:** `<l_sipRoundV1>` and `<l_rotl64Sip>` `.text`
   bytes in `lnir.o` and the final ELF match byte-for-byte against `x86SipRoundV1Bytes` and
   `x86Rotl64SipBytes`, whose decoded register-machine semantics are proved equal to
   `sipRoundV1Spec` and `rotl64SipSpec` for all `2^128` 64-bit input pairs in
   `LeanNative/Proofs/Continuity/SipRoundSlice.lean`.
4. **Live vectors & 3 falsification controls:** verifies `(1, 2) -> 15032795139`,
   `(18446744073709551615, 1) -> 1073750016`, SipHash-2-4 IV/boundary/32 PRNG pairs, and
   `2^64` rejection; rejects swapped `stock.o`/`lnir.o` providers and unstripped `stock.c`;
   and patches byte 24 (`0x11 -> 0x12`, rotation `17 -> 18`) inside `<l_sipRoundV1>` in the
   final ELF, confirming live stdout changes from `15032795139` to `8590737411` (proving CPU
   execution dispatches to `lnir.o`'s `<l_sipRoundV1>`) and that both the `.text` byte gate
   and vector gate reject the mutated binary.

## Remaining discontinuities (`proof_gap_ledger`)

`front` and `lcnf` remain `L0` (Lean 4.37 elaborator and `.impure` LCNF lack a formal
operational semantics in Lean; `ingest` is `L1` syntactic uniqueness only). Boxed-wrapper
`ByteMem` lowering across internal scalar helper calls (`heap`, `L2`), general Clang `-O3`
x86-64 translation validation beyond the kernel-decoded slice functions, narrow-integer
call-site `PP`/`Parse` extension attributes, and stock `EmitC` `_lean_main` stdin/stdout
marshaling are tracked with explicit closure criteria in `proof_gap_ledger`.
