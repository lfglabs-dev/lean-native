# Review of the FTLC optimiser

FTLC at revision 2233c5577e30965c7735b2ea15bb3e5c34c0a0a5, compared with LLVM, GCC, Cranelift, Go and lean-native cabc1177.
Source and licence: `registry/sources/manifest.json`, entry `SRC-FTLC`. No FTLC text or code is copied here.

- `matrix/PROPOSALS.md`: 18 proposals with trigger, correctness condition, negative tests, effort and a hypothesis that can fail, and
  a table of what is merged or in work.
- `matrix/MATRIX.md`: 63 transformation families in six compilers, both reviews merged. Made from `rows.py` by `check_matrix.py`.
- `review-1/`, `review-2/`: detailed review of the passes, with the output of the test programs.
- `loops/`: loops and vectors, what LLVM does with our code; `rows.json` is the second review's part of the matrix as delivered.
- `measurements/`: compile time and speed of FTLC, clang and gcc, and where the time of our own `build-exe` goes.
- `registers/`: how FTLC checks register moves, and a proved checker for ours (the Lean file is not in this folder).

**Test programs and proofs** (`.c`, `.lean`) are not in this tree, since the project counts each C file and each `unsafe` Lean file
of its tree as trusted code. They are in commit [`92b649bf`](https://github.com/lfglabs-dev/lean-native/tree/92b649bfce0eec449fcd3402adce3a513334071a/docs/research/ftlc). `programs.sh REVIEW DIR` fetches
them; the `runs/run.sh` scripts call it. A name such as `E.lean` in a report means the file at the same path in that commit.

The `raw/` folders named in `loops/`, `measurements/` and `registers/` are not in the repository.

This is research, not a claim about the compiler. No pass described here exists because of this folder. All timings are
the authors' own, not independent. Those in `matrix/` are on small programs made for one question each. Those in
`measurements/` are on 50 small C files, SQLite 3.50.4 (262,899 lines) and a SQLite workload, 37 benchmark programs (24 ordinary, 13
native), and builds of five lean-native programs. The proofs in `E.lean` are about Lean functions, not
about our intermediate language.
