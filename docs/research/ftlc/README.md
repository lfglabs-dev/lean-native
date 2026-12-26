# Review of the FTLC optimiser

FTLC at revision 2233c5577e30965c7735b2ea15bb3e5c34c0a0a5, compared with LLVM, GCC, Cranelift, Go and lean-native cabc1177.
Source and licence: `registry/sources/manifest.json`, entry `SRC-FTLC`. No FTLC text or code is copied here.

- `matrix/PROPOSALS.md`: 13 proposals with correctness condition, negative tests, effort and a hypothesis that can fail.
- `matrix/MATRIX.md`: 61 transformation families in six compilers. Made from `rows.py` by `check_matrix.py`.
- `review-1/`, `review-2/`: detailed review of the passes, with the test programs and their output.

This is research, not a claim about the compiler. No pass described here exists because of this folder. Timings are the
author's, on small programs made for one question each. The proofs in `matrix/runs/E.lean` are about Lean functions, not
about our intermediate language. The rows on loops and vectors will be extended by a second review.
