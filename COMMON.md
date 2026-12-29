# Rules for all three tasks
- Repository: https://github.com/lfglabs-dev/lean-native. Base: `refs/raw/dec29/range-cover` (main 4510d0a6 plus one reviewed-soon PR). Lean 4.37.1.
- No `sorry`, `admit`, `native_decide`, new axiom, `debug.skipKernelTC`. No weakened statement, test, lint or CI gate. No raised limit
  (trusted entries, sections, files, `maxRecDepth`, heartbeats, 300 s per module), no lint exemption, no cache-policy change.
- No handwritten kernel in C, assembly or LLVM text. Benchmark sources stay unchanged. No benchmark name in the compiler.
- Held-out programs, never tune on them: calculator, edit_distance, hashmap_churn, priority_queue, records, rle, text_format, union_find.
- No `inductive` under `LeanNative/Proofs/**`. New theorems go into `LeanNative/Proofs/AxiomAudit.lean`. Split a module that gets slow.
- Every sentence in docs, map and PR text must be checked against the code. Say what is proved, assumed, tested, not done.
- After a change of the pipeline or of a fragment check run `verification/continuity/Measure.lean` and `MeasureRuntimeCalls.lean`, compare
  with the base, and update `verification/continuity/map.json` (then `python3 -I verification/continuity/proof_map.py --write`). A theorem
  that `report.py` REQUIRED names must also be in `report_contracts` of map.json; run `test_report.py` on a committed tree.
- One heavy job at a time on the machine, `LEAN_NUM_THREADS` at most 4, `SANDBOXED_ALLOW_RAW_LAKE=1` if `lake` asks for it, `LEAN_NATIVE_TELEMETRY=off`.
- Do not push and do not open a PR; the machine has no credentials. Commit in small steps. After each finished step write a git bundle over the
  base commit, plus `RESULT.md`, to `/var/lib/orb-node/work/out/` (each file under 20 MiB). Nothing may exist only in the working tree.
- Commit messages end with `Co-Authored-By: Claude Code <noreply@anthropic.com>`; no other attribution lines.
- Final answer: at most 20 lines, starts with DONE, BLOCKED or NOT_FEASIBLE, with commit ids, paths, checks run and their results, and open points.
