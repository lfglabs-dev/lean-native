# Optimization Knowledge Provenance Manifests (`registry/sources/`)

Reproducible upstream revision pins, SPDX licensing metadata, and clean-room formalization policy for external compilers, formal verifiers, equality-saturation engines, and systems benchmark corpora studied by the `lean-native` optimization program.

- **Clean-Room Rule**: Every entry enforces `redistribution_policy = "independent_mathematical_formalization_only"`. No upstream compiler source, GPL/non-commercial code (`GCC`, `CompCert`), or restricted benchmark corpus (`PIE`, `HighLoad.fun`) is copied or redistributed; mathematical identities and abstract domains are independently stated and kernel-proved in Lean 4.
- **Validation**:
  ```bash
  python3 registry/sources/validate_sources.py --self-test
  python3 registry/sources/validate_sources.py --check
  ```
