# Task R: bring #428 (functions replaced by proved machine code in normal builds) onto today's main
The owner approved on 29 December: "Approve the extended TRUSTED.md entry 'Replacement of functions: gate, authorization and installation'".
**The owner did not approve a higher limit.** The old branch raises `max_trusted_file_entries` 6 -> 13 and `max_trusted_subsections` 5 -> 6. Both raises must go.

Start: `refs/raw/dec27/x2-6-d-repair` (bc2ffb53), the last repaired version of #428. Read `vote-result.md` (binding conditions of the vote) and
`x2-6-RESULT.md` in this directory, and the text of PR #428.
1. First, before any port (about one hour): on today's `report.py`, `TRUSTED.md`, `trusted_size.py`, write `out/TRUST.md`: every file and assumption that the route
   relies on, its lines, why it is trusted, and whether it fits the present limits (6 file entries, 5 subsections, 3 sections). The replacement entry
   extends the present `### Replacement gate`. The CPU model stays its own entry. Do not merge unrelated assumptions, do not move code between
   files to save an entry, and do not hide a relied-on file as "named without an entry" if it is of the kind that has an entry today.
   Look for ways to need less trust: check a result instead of trusting its producer, reuse the present gate, prove the deciding code.
   If it does not fit honestly: answer BLOCKED with this file, the exact numbers and the smallest honest options. Do not raise a limit.
2. If it fits: port onto the base. Main now has ThinLTO by default, a static runtime, `ToolchainOrigin`, #522's rule for name clashes and the packages of #404/#416.
   Keep all conditions of the vote. `RuleEngine.lean` with `debug.skipKernelTC` may not come in.
3. Tests: all route tests, the 13 attacks on each route, changed bytes refused after linking, fallback on a CPU without AVX-512, default flags and
   `--no-kernel`. `TRUSTED_LINES` values are for an independent reviewer: list the old and new counts, say that you set them.
4. Full build, lint, audit, `report.py`, `test_report.py`, `manifest.py`, `test_manifest.py`. PR text with `### Spec Brief`.
