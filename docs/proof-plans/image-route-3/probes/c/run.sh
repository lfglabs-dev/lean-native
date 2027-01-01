#!/bin/bash
# Usage: run.sh CLONE WORK. Compiles FeatureWord.lean in the package `plans` of CLONE, then a copy with one bit changed, which must fail.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; bad=$(cd "$2" && pwd)/Bad.lean
cd "$1/verification/machine-code/x86-64/plans"
lake build Plans.Computes Entry.CpuWordProof 2>&1 | tail -1
echo "== FeatureWord.lean"
time lake env lean "$here/FeatureWord.lean" && echo accepted
echo "== one bit changed in the number of the theorem: must fail"
sed "s/^theorem routine_makes : MakesFeatureWord 175 [0-9]*/theorem routine_makes : MakesFeatureWord 175 (featureWordNumber ^^^ 2 ^ 700)/" "$here/FeatureWord.lean" > "$bad"
if lake env lean "$bad"; then echo "ACCEPTED: wrong"; exit 1; else echo refused; fi
