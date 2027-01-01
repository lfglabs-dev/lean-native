#!/bin/bash
# Usage: run.sh CLONE WORK. Runs probe (a) for each program and form.
set -u
here=$(cd "$(dirname "$0")" && pwd); clone=$1; work=$2; mkdir -p "$work"
cd "$clone"
export LEAN_PATH="$(lake env printenv LEAN_PATH):$clone/verification/machine-code/image/.lake/build/lib/lean"
for p in keep scale chain stock; do for form in same own same-inline own-inline; do
  echo "== $p, form $form"
  rm -f "$work/$p/$form.exe"
  LEAN_NATIVE_KEEP_WORK_DIR="$work/$p/$form" lean --run "$here/SameModule.lean" "$here/$p.lean" $p "$work/$p" $form 2>&1
  echo "exit $?"
  [ -x "$work/$p/$form.exe" ] && for n in 0 3 10 1000; do echo "n=$n: $("$work/$p/$form.exe" $n)"; done
done; done
