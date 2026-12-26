#!/bin/sh
# Runs `../../difftest/emitted.py` on one core and writes its log with everything that identifies the run: `../../../manifest.py` reads it.
# CORE=n test/evidence.sh OUT [SEED [SCALE]]; run after `lake build`. OUT is written only if the test passes.
# The table of the run becomes `forms-spark.tsv`. All cores must give the same one, else the log of the core before is outdated.
set -eu
out=$(realpath "$1") seed=${2:-1} scale=${3:-5}
cd "$(dirname "$0")/.."
root=$(realpath ../../../..)
here=verification/machine-code/arm64
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -I ../../manifest.py --upstream arm64
lake env lean -o "$tmp/Snippets.olean" test/Snippets.lean
lake env sh -c 'LEAN_PATH=$LEAN_PATH:$1 TEST=Snippets lean ../../Depends.lean' sh "$tmp" > "$tmp/modules"
sed -n -e 's|\.|/|g' -e 's|^LeanNative/.*|&.lean|p' -e "s|^ArmLower/.*|$here/lower/&.lean|p" "$tmp/modules" > "$tmp/files"
for f in lower/test/Snippets.lean difftest/emitted.py difftest/cases.py difftest/compare.py difftest/Run.lean; do echo "$here/$f"; done >> "$tmp/files"
(cd "$root" && LC_ALL=C sort "$tmp/files" | xargs sha256sum) > "$tmp/sums"
date=$(date -u +%Y-%m-%dT%H:%MZ)
if python3 -I ../difftest/emitted.py native "$tmp/run" "$seed" "$scale" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
[ "$code" = 0 ] || { trap - EXIT; echo "failed; the cases are in $tmp/run"; exit "$code"; }
# The files must not have changed during the run.
(cd "$root" && sha256sum --quiet -c "$tmp/sums")
cases=$(sed -n 's/^\([0-9]*\) cases of .* snippets$/\1/p' "$tmp/log")
{
  echo "test emitted.py"
  echo "date $date"
  echo "upstream $(sed -n 's/^pin=//p' ../fetch.sh)"
  echo "system $(uname -sr)"
  echo "compiler $(clang --version | head -n 1)"
  echo "lean $(lake env lean --version)"
  echo "seed $seed"
  echo "scale $scale"
  echo "cases $cases"
  sed 's/^/file /' "$tmp/sums"
  echo "file $(sha256sum < "$tmp/run/forms.tsv" | cut -d ' ' -f 1)  $here/lower/test/forms-spark.tsv"
  echo "log"
  cat "$tmp/log"
} > "$tmp/out"
cmp -s "$tmp/run/forms.tsv" test/forms-spark.tsv || { cp "$tmp/run/forms.tsv" test/forms-spark.tsv; echo "forms-spark.tsv has a new table"; }
cp "$tmp/out" "$out"
