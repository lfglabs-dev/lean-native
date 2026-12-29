**The case `count` is missing in `Steps.lean` of #416 at 19a1d95a: it does not build. #404 is on the approved head daec19f5, which has it.**

Bundles (fetch over the named base). #416 moved while I worked, so step 1 exists on both heads; the work is the same.
| bundle | branch | commit | base |
|---|---|---|---|
| `x2-6-programs-daec19f5.bundle` | `x2/programs-daec19f5`, `x2/programs-lower-daec19f5` | 9b9ad026, 750177d2 | **#416 approved, daec19f5: use this one** |
| `x2-6-programs.bundle` | `x2/programs`, `x2/programs-lower` | 47d77fdf, bfb609fb | 19a1d95a, as ordered (has my `count` fix) |
| `x2-6-d.bundle` | `x2/d-repair` | bc2ffb53 | B 1315462a |

**1. #404 on #416: done.** On 47d77fdf and bfb609fb: full build, proofs, tests, lint, all packages; 116 of 164 functions have a proved plan (all 106 of #404, 10 new);
81 plans on the CPU: 1458 cases, 0 failures; `run.sh`: 14540 and 14454 cases, 0 failures, 4 of 4 planted faults found; 401 wrong plans and 4 lying functions refused;
`gate`: 125 modules, 0 failures; the three standard axioms; `leanchecker` and the tests of the lowerer and the entry pass.
- Of the cases, 297, 3430 and 3441 are calls that the entry must decline, and does. Earlier texts did not give this split.
- On 9b9ad026 and 750177d2 (daec19f5) I ran the same set, with the same numbers. There also a plain `lake build` (default targets) of the root, all 11 machine-code packages
  and `gate-equation`: 13 of 13 pass on each commit (`logs/new-defaults.log`). My package needs no `count` case: it has no `Size.lean`, and `Plans` builds.
- **Red: `audit-spec Rules`**, 43 of 253 theorems trivial, 0 vacuous; two are mine (`wide_is`, `wide_widen`), the others are in #416.
- Not repeated from out/5: hardware forms, byte tampering, the ARM64 plans on these rules, times. `PR-404.md` and `PROGRAMS.md` have the details.

**2. `by_byte`: done.** #416's list did not have `Nat.land`. One entry in `quiet` closes it, with the test `nat_land`. `Nat.lor` and `Nat.xor` are left out:
the search has no term for them, so no test could reach the entry.

**3. D on the final B: merged, builds, all route tests pass; not mergeable, as before.** `moduleText?` is replaced by `emitModuleLLVMExtAttr?`;
the object with the callers takes `resolveRuntimeArtifact "off"`. Route tests: 22 of 22 steps pass, plain and with LTO and dataflow.
- The build and most route tests ran at 2a17a4b2. After it only `TRUSTED.md`, `TRUSTED_SIZE.md`, `test_manifest.py`, pins and generated files changed.
- **Red by the file limit, not raised:** 14 trusted files against 6. This fails L3, `report.py`, two observatory self-tests and 10 of the 11 errors in `test_report.py`.
- **Red until a reviewer acts:** `TRUSTED_LINES` still says 217, 273 and 124; `KernelRoute.lean`, `ImageRoute.lean` and `Entry/Code.lean` have 216, 272 and 141.
  Somebody else must read the change and set them; I did not. The rest of the failures in `test_report.py` (9 failures, 11 errors of 15 tests) come from this.
- **A reviewer must also read:** the TREE and TRUSTED_TEXT pins, which I set, and the bullet on `Code.lean` in `TRUSTED.md` (one new condition: Lean's compiler wrote the file).
- Repaired: `test_manifest.py` expected 547 trusted files, D has had 548 since an earlier merge brought `Entry/Code.lean`. Now 44 of 44 pass.
- D must not be merged before the user decides about trust.

**The four files you named:** D differs from B only in `JoinedWitness.lean`, one line in `joined_met` (`fun h n Q q` is `fun h Q q`).
**Memory:** `memory.events` is 0 everywhere (low, high, max, oom). My guard stopped one run at 21365 MiB: three `leanchecker` at once. Run again one by one, it passes.
GitHub's workflow does not build `verification/machine-code`. Raw logs: `logs/`.

DONE. D stays BLOCKED on the user's decision about the trusted-file limit and on the reviewer's line counts.
