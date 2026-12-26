# Optimization Knowledge Provenance Manifests (`registry/sources/`)

Reproducible upstream revision pins, SPDX licensing metadata, and clean-room formalization policy for external compilers, formal verifiers, equality-saturation engines, and systems benchmark corpora studied by the `lean-native` optimization program.

- **Clean-room entries** have `redistribution_policy = "independent_mathematical_formalization_only"`: no source is copied or redistributed, in particular no GPL or non-commercial code (`GCC`, `CompCert`) and no restricted corpus (`PIE`, `HighLoad.fun`). Identities and abstract domains are independently stated and kernel-proved in Lean 4.
- **Reuse with attribution**, `"permissive_reuse_with_attribution"`, is allowed only for MIT sources, today `SRC-FTLC`. The licence text is kept in `notices/`, parts under another licence are named in `excluded_paths`, and every file that adapts code is listed in `derived_files` and contains the copyright line. The list is empty: nothing has been copied so far. The validator cannot find an adapted file that nobody listed; reviewers must look for that. A borrowed transformation is still stated and proved for Lean's semantics, because C and C++ undefined behaviour does not carry over.
- **Validation**:
  ```bash
  python3 registry/sources/validate_sources.py --self-test
  python3 registry/sources/validate_sources.py --check
  ```
