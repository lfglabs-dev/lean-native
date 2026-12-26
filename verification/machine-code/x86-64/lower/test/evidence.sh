#!/bin/sh
# Runs `hardware.sh` and writes its log with everything that identifies the run: `../../manifest.py` reads it.
# test/evidence.sh OUT [SEED [CASES-PER-FORM]]; CC can be set. Run after `lake build`. OUT is written only if the test passes.
set -eu
out=$(realpath "$1") seed=${2:-1} cases=${3:-512}
cd "$(dirname "$0")/.."
root=$(realpath ../../../..)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -I ../../manifest.py --upstream x86-64
lake env lean -o "$tmp/Hardware.olean" test/Hardware.lean
{
  echo "test hardware.sh"
  echo "date $(date -u +%Y-%m-%dT%H:%MZ)"
  echo "upstream $(git -C ../port rev-parse HEAD)"
  echo "patch $(sha256sum < ../port.patch | cut -d ' ' -f 1)"
  echo "system $(uname -sr)"
  echo "compiler $(${CC:-clang} --version | head -n 1)"
  echo "lean $(lake env lean --version)"
  echo "seed $seed"
  echo "cases $cases"
  lake env sh -c 'LEAN_PATH=$LEAN_PATH:$1 TEST=Hardware lean ../../Depends.lean' sh "$tmp" > "$tmp/modules"
  sed -n -e 's|\.|/|g' -e 's|^LeanNative/.*|&.lean|p' -e 's|^Kernels/.*|verification/machine-code/x86-64/kernels/&.lean|p' \
    -e 's|^X86Lower/.*|verification/machine-code/x86-64/lower/&.lean|p' "$tmp/modules" > "$tmp/files"
  for f in Hardware.lean hardware.c hardware.sh; do echo "verification/machine-code/x86-64/lower/test/$f"; done >> "$tmp/files"
  (cd "$root" && LC_ALL=C sort "$tmp/files" | xargs sha256sum) > "$tmp/sums"
  sed 's/^/file /' "$tmp/sums"
  echo "log"
} > "$tmp/out"
if test/hardware.sh "$seed" "$cases" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
[ "$code" = 0 ] || exit "$code"
# The files must not have changed during the run.
(cd "$root" && sha256sum --quiet -c "$tmp/sums")
cat "$tmp/out" "$tmp/log" > "$out"
