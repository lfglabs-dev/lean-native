# Test programs of the FTLC review

The programs (`.c`, `.lean`) that the documents in `docs/research/ftlc` on the main branch refer to. They are kept apart
because lean-native lists every C file of its tree as trusted code, and these are not part of the compiler.
The scripts that use them are on the main branch, in `matrix/runs`, `review-1/runs` and `review-2/runs`, and name this
commit. All programs were written for the review; nothing is taken from FTLC. Licence: `LICENSE`.

`matrix/runs/E.lean` proves `loopW_eq` and the guards `guarded` (`n < 2^64`) and `guarded63` (`n < 2^63`) for proposal P1,
and `fast_eq` for proposal P3.
