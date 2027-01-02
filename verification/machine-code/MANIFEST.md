# Manifests of the CPU models

A CPU model may count as one trusted entry only if CI enforces its complete manifest. The limit of six entries in `TRUST_RATCHET`
stays. The models are no entries of `TRUSTED.md` yet: no claim about the product uses them.

| | x86-64 | arm64 |
|---|---|---|
| Upstream | anthropics/rattle `3237c149`, with `port.patch` | google-deepmind/code-verification `af5086ea`, unchanged |
| Instruction forms | all in `X86Lower/Forms.lean`, each with a hardware run | all 188 in `ArmLower/Forms.lean`, each with two hardware runs |
| Status | complete | complete |

The sizes are in [TRUSTED_SIZE.md](../continuity/TRUSTED_SIZE.md).

## Files
- `x86-64/manifest.json`, `arm64/manifest.json`: upstream URL, commit and licence; each local patch (hash, lines, files, lines added and
  removed); every file of the model that our theorems import, and the other Lean files of the same libraries, with SHA-256 and
  lines; the build files of the packages that these libraries are in; each form with the hardware runs that cover it; each run with file, hash, CPU, date, seed and cases; what was not tested.
- `manifest.py` checks them, `manifest.py --write` writes them. `test_manifest.py` plants the faults.
- `x86-64/lower/evidence/`, `arm64/lower/evidence/`: the logs of the hardware runs, written by `test/evidence.sh` next to them.
- `../continuity/report.py`: `MANIFESTS` has the digest of each manifest. No script writes it.
- `../continuity/TRUSTED_SIZE.md`: the size of the trusted code, checked by `../continuity/trusted_size.py`.

## What the check does
It computes everything again and only then compares, so a manifest cannot vouch for itself.
1. **Imports.** For both CPUs it follows the imports from every file of the lowering and of the packages that use it: `X86Lower` and `Kernels`,
   `ArmLower` and `Feas`, and for each CPU `Installed`, `Entry` and `Image`; the lakefiles say where modules are.
   An import that is neither Lean, Std, Init nor exactly one file is an error; the one exception is `LeanSys`, which the root package
   requires from another repository, and only for files below `LeanNative/`. The files found must be exactly those of the manifest. So must the
   other files below the first name of each root of these libraries (`Arm64/`, `AsmCore/`), whether a lakefile names them or not.
2. **Content.** x86: `port/` is at the commit that `fetch.sh` names. A git commit is a hash of its content; the check applies the patch to
   a temporary index of that commit, and every file of the working tree must have the hash it finds there, with none missing and none extra. So
   neither the network nor the working tree has to be trusted. ARM: the same for each file of `vendor/`, except that files left out of `vendor/`
   are no error, as long as no import needs them. If the upstream tree is not there, the check fails. `--offline` does the rest and says what it left out.
3. **Forms.** x86: a small reader evaluates the lists of `X86Lower/Forms.lean` and refuses syntax that it does not know. `emit_forms` proves
   that the lowering emits nothing else.
4. **Evidence.** Each form needs a row with cases and without differences. The log names the model's commit, the patch, and every file of
   this repository that decides the cases: `Depends.lean` follows the definitions in Lean. If one of them has another hash now, the
   log is evidence for another revision and the check fails. `manifest.py` has its own list of these files (`bound`), and a log must name
   exactly them, so a log cannot leave one out. The same goes for the processors (`processors`): exactly one log for each, by the name
   that the test program wrote into the log. CI does not run `Depends.lean`: while none of the listed files changes, their definitions name
   nothing new, and after a change the new run makes a new list, which a reviewer compares.
5. **Review.** Any change of a manifest fails until its digest in `report.py` is changed by hand. `report.py` also refuses an entry
   of `TRUSTED.md` whose manifest does not say `complete`, or for a single file of a model.
   **CI can demand the changed digest, not the review.** `CODEOWNERS` names an owner for these files, but `main` has no branch protection on GitHub (26
   December 2026), so GitHub itself does not stop a merge without review or with a failed check. The review is a rule of this project until the
   protection is turned on in the settings of the repository.

## When something changes
- Model, patch or imports: `fetch.sh`, then `manifest.py --write`, review, digest in `report.py`, and last `trusted_size.py --write`, which
  checks the digests before it writes.
- A file that a log names, for example `LeanNative/Backend/TargetIR.lean` or `X86Lower/Mem.lean`: also a new hardware run on an x86-64 processor with
  AVX-512 F, DQ and VL. The run has one thread and takes about a quarter of an hour. Even a changed comment needs it; the check cannot tell the difference.
- Other proofs of the lowering: nothing, unless they import another file of the model.

## ARM
The forms are the 188 rows of `arm64/lower/test/forms-spark.tsv`; `FormsTested.lean` compares them with `Forms.lean` in the
Lean build, not here. Each log in `arm64/lower/evidence/` is one run of `difftest/emitted.py` on one kind of core. It names the hash of that
table and of the files that decide the cases, and has the same lines at its top as an x86 log. `arm64/lower/test/evidence.sh` writes it.

Both logs ran on one DGX Spark at `e47f3e37`, on a Cortex-X925 and a Cortex-A725. A log for another revision, a missing log and a form without
a run are errors, as for x86. So a change of the forms, or of another file that the logs name, needs new runs on both cores in the same
pull request; `arm64/lower/HARDWARE.md` has the commands.

## CI
Two places. One step of `roadmap-conformance.yml`, for every pull request against `main` and every push to `main`: fetch both trees, check, plant the faults,
check the size and print its change against `main`. No Lean build.

The job `machine-code` of `ci.yml`: fetch both trees, check, then `ci_build.py`, which builds every `lean_lib` and `lean_exe` of every package below this
directory; then the kernel checks every safe constant of their modules a second time, and their axioms are audited (`Audit.lean`). So a proof such as `emit_forms` is
checked again there. A Lean file that no target builds is an error, unless it is one of the scripts that `ci_build.py` names one by one. It runs on every push to `main`, and on a pull request
that changes a file of this directory other than Markdown, a file of the root that these packages import (`machine_code_cone` in `scripts/ci_classify.py`),
or a build file of the root or of CI. It does not run the packages' test scripts (`run.sh`, `link.sh`, the programs `cases`, `tamper` and `gate`),
the hardware tests or `difftest/`. What the packages import from the root or from a fetched model is not checked a second time.

The job `lean-mlir-bridge` of `ci.yml` runs `ci_build.py --bridge`: it builds every module of `verification/lean-mlir-bridge` with that package's own
toolchain, Mathlib from source, and checks and audits what these modules declare in the same way, Mathlib itself not a second time. It runs on every push to `main`, and on a pull request that changes
a file of that directory other than Markdown (also its copies of root modules, which another check holds equal to the root), `Audit.lean`, `ci_build.py`, or a build file of the root or of CI.

## What a manifest does not show
- **That the model is right.** It shows which text is trusted, that it is the reviewed one, and which evidence exists.
- That a log is honest, also about its processor. It ties a log to a revision; a person ran the test, and a reviewer has to believe the log or run it again.
- What the hardware runs leave out: other processors, faults, several threads, and everything under `not_tested`.
- That the theorems say what a reader expects. Their own definitions, such as the meaning of the loop language, are not part of the model.
