# Manifests of the CPU models

A CPU model may count as one trusted entry only if CI enforces its complete manifest. The limit of six entries in `TRUST_RATCHET`
stays. The models are no entries of `TRUSTED.md` yet: no claim about the product uses them.

| | x86-64 | arm64 |
|---|---|---|
| Upstream | anthropics/rattle `3237c149`, with `port.patch` | google-deepmind/code-verification `af5086ea`, unchanged |
| Instruction forms | all in `X86Lower/Forms.lean`, each with a hardware run | 188, all in `ArmLower/Forms.lean`; two hardware runs, both at an earlier revision |
| Status | complete | **incomplete**: cannot be an entry |

The sizes are in [TRUSTED_SIZE.md](../continuity/TRUSTED_SIZE.md).

## Files
- `x86-64/manifest.json`, `arm64/manifest.json`: upstream URL, commit and licence; each local patch (hash, lines, files, lines added and
  removed); every file of the model that our theorems import, and the other Lean files of the same libraries, with SHA-256 and
  lines; build files; each form with the hardware runs that cover it; each run with file, hash, CPU, date, seed and cases; what was not tested.
- `manifest.py` checks them, `manifest.py --write` writes them. `test_manifest.py` plants the faults.
- `x86-64/lower/evidence/`, `arm64/lower/evidence/`: the logs of the hardware runs, written by `test/evidence.sh` next to them.
- `../continuity/report.py`: `MANIFESTS` has the digest of each manifest. No script writes it.
- `../continuity/TRUSTED_SIZE.md`: the size of the trusted code, checked by `../continuity/trusted_size.py`.

## What the check does
It computes everything again and only then compares, so a manifest cannot vouch for itself.
1. **Imports.** It follows the imports from every file of `X86Lower`, `Kernels`, `ArmLower` and `Feas`; the lakefiles say where modules are.
   An import that is neither Lean, Std, Init nor exactly one file is an error. The files found must be exactly those of the manifest.
2. **Content.** x86: `port/` is at the commit that `fetch.sh` names. A git commit is a hash of its content; the check applies the patch to
   a temporary index of that commit, and every file of the working tree must have the hash it finds there, with none missing and none extra. So
   neither the network nor the working tree has to be trusted. ARM: the same for each file of `vendor/`, except that files left out of `vendor/`
   are no error, as long as no import needs them. If the upstream tree is not there, the check fails. `--offline` does the rest and says what it left out.
3. **Forms.** x86: a small reader evaluates the lists of `X86Lower/Forms.lean` and refuses syntax that it does not know. `emit_forms` proves
   that the lowering emits nothing else.
4. **Evidence.** Each form needs a row with cases and without differences. The log names the model's commit, the patch, and every file of
   this repository that decides the cases: `Depends.lean` follows the definitions in Lean. If one of them has another hash now, the
   log is evidence for another revision and the check fails.
5. **Review.** Any change of a manifest fails until its digest in `report.py` is changed by hand. `report.py` also refuses an entry
   of `TRUSTED.md` for an incomplete manifest or for a single file of a model.

## When something changes
- Model, patch or imports: `fetch.sh`, then `manifest.py --write`, `trusted_size.py --write`, review, digest in `report.py`.
- A file that a log names, for example `LeanNative/Backend/TargetIR.lean` or `X86Lower/Mem.lean`: also a new hardware run on an x86-64 processor with
  AVX-512 F, DQ and VL. The run has one thread and takes about a quarter of an hour. Even a changed comment needs it; the check cannot tell the difference.
- Other proofs of the lowering: nothing, unless they import another file of the model.

## ARM
The forms are the 188 rows of `arm64/lower/test/forms-spark.tsv`; `FormsTested.lean` compares them with `Forms.lean` in the
Lean build, not here. Each log in `arm64/lower/evidence/` is one run of `difftest/emitted.py` on one kind of core. It names the hash of that
table and of the files that decide the cases, and has the same lines at its top as an x86 log. `arm64/lower/test/evidence.sh` writes it.

A log for another revision counts for no form. For x86 that is an error. For ARM the status says it, `incomplete: ... evidence for another
revision: ...`, and `report.py` refuses the entry. This is `may_be_incomplete` in `manifest.py`; remove it with the first complete manifest.

Both logs that are here ran at `11d35e7c`, and `ArmLower/Forms.lean` changed after it. The snippets and the table that the test makes from it are
the same byte for byte (seed 1), so a new run would be expected to give the same. The check does not know that and does not guess: the
manifest stays `incomplete` until `evidence.sh` ran at the present revision, which `arm64/lower/HARDWARE.md` describes.

## CI
One step of `roadmap-conformance.yml`, for every pull request and every push to `main`: fetch both trees, check, plant the faults, check the size and
print its change against `main`. No Lean build. So CI does not check `emit_forms` or the other machine code theorems again; a job that builds
the x86 lowering with its model costs about 5 minutes on 8 cores (17 minutes of CPU time), one for ARM 1.2 minutes (1.5), measured without
the installation of Lean; the x86 job needs the fetched model.

## What a manifest does not show
- **That the model is right.** It shows which text is trusted, that it is the reviewed one, and which evidence exists.
- That a log is honest. It ties a log to a revision; a person ran the test, and a reviewer has to believe the log or run it again.
- What the hardware runs leave out: other processors, faults, several threads, and everything under `not_tested`.
- That the theorems say what a reader expects. Their own definitions, such as the meaning of the loop language, are not part of the model.
