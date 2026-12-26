# Manifests of the CPU models (design)

A CPU model counts as one trusted entry only if CI enforces its complete manifest. The limit of six entries in
`TRUST_RATCHET` stays. The models are not entries of `TRUSTED.md` yet: no product claim uses them.

## Files
- `x86-64/manifest.json`, `arm64/manifest.json`: one per CPU. Upstream URL, commit and licence; each local patch with hash and
  lines; **every** model file that our theorems import (closure of the imports) with SHA-256 and lines; the other Lean files of
  the same upstream packages; build files; the instruction forms; the hardware evidence of each form.
- `manifest.py`: `--write` generates the two files, no option checks them. The check computes everything again and only then
  compares, so a wrong manifest cannot vouch for itself. Python standard library, `-I`, errors by `sys.exit`.
- `test_manifest.py`: plants each fault in a copy and requires the failure with its own message.
- `../continuity/report.py`: `MANIFESTS` holds the digest of each manifest, like `TRUSTED_TEXT`. No script writes it.
- `../continuity/TRUSTED_SIZE.md`: the published size.

## What the check does
1. **Imports.** From every file of `X86Lower`, `Kernels`, `ArmLower`, `Feas` it follows the imports. A name that is neither
   Lean, Std, Init nor exactly one file is an error. The upstream files found must be exactly those of the manifest.
2. **Content.** x86: the fetched tree has HEAD at the pinned commit; git's own objects of that commit plus `port.patch`, applied
   to a temporary index, give the blob id of each file, and the working file must have it. So neither the network nor the
   working tree is trusted. ARM: each file of `vendor/` has the blob id of the upstream commit. A missing upstream tree fails;
   `--offline` checks the rest and says what it left out.
3. **Forms.** x86: the lists of `Forms.lean` (275 forms, complete by `emit_forms`) are evaluated by a small strict reader that
   refuses syntax it does not know. ARM: `main` has no list of forms yet; it comes with PR #384 (`mc/arm64-hw`).
4. **Evidence.** One row per form: cases, differences. The header names CPU, date, seed, and the hashes of the model, the patch,
   the definitions of the forms and the test program. Another hash means "evidence for another revision".
   x86 has only prose in `HARDWARE.md` today, so the test runs again here (EPYC, AVX-512) and its log is committed.
5. **ARM is incomplete and says so.** Until `ArmLower/Forms.lean` exists its manifest has the status `incomplete` with the reason.
   `report.py` refuses an entry of `TRUSTED.md` for a manifest that is not complete. When the list arrives, the check demands the
   table of #384 for each form; the status cannot stay as it is.

## Published size
Files and lines per entry, split into "in use by the product" (the three files of `TRUSTED.md`, 2,576 lines) and "experimental, not
relied on yet" (x86: 535 files, 80,677 lines; ARM: 21 files, 13,462 lines). CI computes it from the files and prints the change
against `main`. Lean, clang/LLVM, linker, loader, OS and hardware have no size here; they are listed by name and version.

## CI
One step in the job for pins of `roadmap-conformance.yml`, which also runs for changes of documents only. It fetches the two
commits (sparse, one commit deep), runs the tests, the check, and the size. No Lean build.

## What a manifest does not show
That the model is right. It shows which text is trusted, that it has not changed, and which evidence exists.
