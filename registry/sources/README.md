# Optimization Knowledge Provenance Manifests (`registry/sources/`)

Reproducible upstream revision pins, SPDX licensing metadata, and clean-room formalization policy for external compilers, formal verifiers, equality-saturation engines, and systems benchmark corpora studied by the `lean-native` optimization program.

- **Clean-room entries** have `redistribution_policy = "independent_mathematical_formalization_only"`: no source is copied or redistributed, in particular no GPL or non-commercial code (`GCC`, `CompCert`) and no restricted corpus (`PIE`, `HighLoad.fun`). Identities and abstract domains are independently stated and kernel-proved in Lean 4.
- **Reuse with attribution**, `"permissive_reuse_with_attribution"`, is allowed only for sources whose MIT licence was reviewed, today `SRC-FTLC`. `REVIEWED_REUSE` in the validator fixes the revision, copyright line, licence text (kept in `notices/`) and `excluded_paths`, the parts under other or additional terms: a new source or revision needs a reviewed change there. `notices/SRC-FTLC.txt` is FTLC's whole licence file, so it also names the terms of the excluded math routines. Every file that adapts code is listed in `derived_files` and contains the copyright line. That list is empty: nothing has been copied so far. The validator cannot find an adapted file that nobody listed, nor see from which upstream file a listed one was adapted; reviewers must check both. A borrowed transformation is still stated and proved for Lean's semantics, because C and C++ undefined behaviour does not carry over.
- **Validation**:
  ```bash
  python3 registry/sources/validate_sources.py --self-test
  python3 registry/sources/validate_sources.py --check
  ```
