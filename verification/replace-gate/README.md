# Attack suite of the replacement gate

800 rows against `Gate.accept` in `LeanNative/Driver/ReplaceGate.lean`; the checks of the program around the function are in
`Tests/KernelRouteTests.lean` and `verification/first-kernel/check.py`. Each row is a set of files that the gate must refuse with one
given code, or must accept. `expected.tsv` holds the codes, `EVIDENCE.md` says what each row is.

    lake build && (cd verification/replace-gate && lake build)
    echo 'exec <repo>/verification/replace-gate/.lake/build/bin/replace-gate "$@"' > gate-command.sh
    verification/replace-gate/run.sh <toolchain> <repo> <absolute gate-command.sh> [--only <regex>]
    verification/replace-gate/evidence.sh <toolchain> <repo> [<regex>]   # stock Lean alone: the rows are what they claim
    verification/replace-gate/selfcheck.sh <toolchain> <repo>            # wrong gates fail the suite

`<toolchain>` is the folder of Lean 4.37.1, `<repo>` an absolute path. Run as an ordinary user on x86-64 Linux, not as
root. `REPLACE_GATE_JOBS` sets the number of parallel jobs.

- The suite accepts one version of `Kernel.lean`: `KERNEL_SHA` in `suite.py`. A change of that file needs a new run.
- `GateMain.lean` calls the compiled `Gate.accept` of `lean-native`. No product links it.
- Not in CI: the run takes longer than 10 minutes.
