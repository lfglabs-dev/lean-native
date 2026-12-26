# Review of the FTLC optimiser

FTLC at revision 2233c5577e30965c7735b2ea15bb3e5c34c0a0a5, compared with LLVM, GCC, Cranelift, Go and lean-native cabc1177.
Source and licence: `registry/sources/manifest.json`, entry `SRC-FTLC`. No FTLC text or code is copied here.

- `matrix/PROPOSALS.md`: 18 proposals with correctness condition, negative tests, effort and a hypothesis that can fail.
- `matrix/MATRIX.md`: 63 transformation families in six compilers, both reviews merged. Made from `rows.py` by `check_matrix.py`.
- `review-1/`, `review-2/`: detailed review of the passes, with the test programs and their output.
- `loops/`: loops and vectors, what LLVM does with our code; `rows.json` is the second review's part of the matrix as delivered.
- `measurements/`: compile time and speed of FTLC, clang and gcc, and where the time of our own `build-exe` goes.
- `registers/`: how FTLC checks register moves, and a proved checker for ours (the Lean file is not in this folder).

The `raw/` folders named in `loops/`, `measurements/` and `registers/` are not in the repository.

This is research, not a claim about the compiler. No pass described here exists because of this folder. Timings are the
author's, on small programs made for one question each. The proofs in `matrix/runs/E.lean` are about Lean functions, not
about our intermediate language.
