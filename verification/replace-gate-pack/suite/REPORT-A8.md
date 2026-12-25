# Replacement gate at 9e9d107f, Lean 4.37.1, A8.1 rows (2026-12-25)
Final number of rows: **702** (640 old + 62 new); all pass on the new gate in `suite-run.log`, the complete suite run. **`selfcheck.sh` FAILED (exit 1)**: its last check ran out of inodes.
## Setup
box-node-15b52f590e0eb15d, Linux 7.0.0-44 x86_64, 16 cores, 31 GB; user orbnode (uid 996, not root); Lean 4.37.1 (6be762c4573d).
`suite-run.log` ran `gate-command.sh` = `lean --run gate/src/LeanNative/Roadmap/Replace/Gate.lean` (built with `gate/build.sh`, unchanged). That file's SHA-256 is
e247564fe2aa6b7b26860bf260dd0bef5c67430b0b8f3b7f34a0f0419d7ad696 (mtime 17:39:12Z, run began 17:50:29Z). The log itself does not print the hash.
## Runs
| run (log) | result | exit, seconds |
|---|---|---|
| `small.sh` (`small-run.log`, `small-logs/`) | own 51/51, r4 20/20, a7 10/10, index 13/13, metadata 5/5 ACCEPTED, same-expr 108/0 bad | 0, 434 |
| new rows only | 62/62 | 0 |
| suite (`suite-run.log`) | 702/702 (640 old + 62 new) | 0, 2974 |
| evidence (`evidence-run.log`) | 701/702 fixtures shown | 1, 751 |
| index evidence after the fix (`evidence-index-run.log`) | 62/62 shown | 0, 203 |
| selfcheck (`self-run.log`) | FAILED in the last check only; all earlier checks as expected | 1, 5770 |

Suite, evidence and selfcheck ran with `REPLACE_GATE_JOBS=8` (default 3); evidence ran alongside the other two.
After these runs: `evidence.py` `index` now compares whole elements only (it accepted substrings; no tag changed), and a comment heading moved in `suite.py`.
`suite-run.log`, `evidence-run.log` and `self-run.log` predate both edits; of evidence, only the 62 index rows were rerun.
## Not ok
- selfcheck `rules, broken: name-nocase`: no TOTAL line, `OSError: [Errno 28]`. Infrastructure, not gate/suite/contract: fixture dirs kept by my failing runs used up the inodes. I removed them and reran that check alone once (`name-nocase-rerun.log`): as expected, 80/82, only the two `wrong_case` rows fail. The full selfcheck was not rerun.
- `shadow_init_constant`, evidence only: suite/evidence limit, not the gate. 4.37.1 `import` no longer checks a module against what it imported itself,
  so stock Lean cannot show this duplicate. The suite row passes (SHADOW).
## New rows (`suite-a8.patch`, against 9e9d107f: `Plant.lean`, `suite.py`, `evidence.py`, `expected.tsv`)
31 refusals, each with an `~ok` twin: either tree missing; other value for `fn`, theorem, unreached constant, unimported module; key only in tree / only in
arrays; order; key twice; wrong key; equal copy (`fn`, unreached); forged hash in a key, a prefix node, a prefix inside a key; other shape (leaf as node,
empty node); the same for `extraConstTrie?`; before SHADOW, after DIGEST and PARTS. Evidence compares each stored tree with Lean's, hashes and addresses
included, and requires the twin's to be equal. An equal copy needs a byte patch, because Lean's compactor merges equal objects.
## What the contract does not settle (no expectation guessed)
- Order against A1.3: both are IMPORT, so no row can see it. `order_IMPORT_index_with_A1_3` checks the code only (the gate reports the A1.3 detail).
- The detail text of an A8.1 refusal is not fixed and is not asserted.
- Step-1 codes faulting in different modules (e.g. a bad tree in one, a wrong digest in a later one): no row.
- "Equal copy" for `extraConstTrie?` does not apply (values are Unit). Order of siblings with equal hashes: no row. "Same shape" I read as same node kind.
## Independence and history
- Rows were written from the contract text; `Gate.lean`, `NOTES.md` of this commit and `index-cases/` were not opened before they ran (`small.sh` ran the
  index cases; I read its summary after writing). But in the previous task I had read the OLD `Gate.lean` and reported the two-copies flaw: not a blind author.
- The old-gate second pass had already finished when the request arrived (suite 640/640, selfcheck exit 0, evidence 639/640); kept in `old-gate/`.
- Nothing was pushed. No row was dropped or skipped; the one rerun is the check above, both outcomes given.
