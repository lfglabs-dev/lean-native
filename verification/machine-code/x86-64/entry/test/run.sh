#!/bin/sh
# The entries on this machine (it needs AVX-512), with the feature words of CPUs with and without it; needs clang, gcc, ld.lld and python3.
# test/run.sh [SEED [PLANS]]; CC and IMAGE can be set. Run after `lake build` here and in ../../image.
set -eu
cd "$(dirname "$0")/.."
cc=${CC:-clang}
image=${IMAGE:-../../image/.lake/build/bin/image}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
$cc -O1 -Wall test/harness.c -o "$tmp/harness"
lake env lean --run test/Cases.lean "$tmp/cases" "${1:-1}" "${2:-450}" > "$tmp/log"
cat "$tmp/log"
want=$(sed -n 's/.* all: \([0-9]* cases, [0-9]* run\),.*/\1/p' "$tmp/log")
case $want in "" | 0*) echo "NOT passed: no cases"; exit 1;; esac
if "$tmp/harness" "$tmp/cases" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
if [ "$code" != 0 ] || ! grep -q "^$want .* 0 failures\$" "$tmp/log"; then echo "NOT passed: exit code $code, expected $want"; exit 1; fi
echo "wrong code, 4 failures expected:"
lake env lean --run test/Cases.lean "$tmp/wrong" 1 1 wrong
if "$tmp/harness" "$tmp/wrong" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
if [ "$code" != 1 ] || ! grep -q '^4 cases.* 4 failures$' "$tmp/log"; then echo "NOT passed: a wrong case was not reported"; exit 1; fi
: > "$tmp/none"
if "$tmp/harness" "$tmp/none" > "$tmp/log"; then code=0; else code=$?; fi
if [ "$code" != 2 ] || ! grep -q '^no cases$' "$tmp/log"; then echo "NOT passed: a file without cases, exit code $code"; exit 1; fi
echo "linked programs:"
lake env lean --run test/Bytes.lean "$tmp"
"$image" object x86_64 "$tmp/k.o" filter_mod3="$tmp/filter_mod3.bin"
for kind in exec pie; do
  [ $kind = pie ] && { c=-fPIE; l=-pie; } || { c=-fno-pie; l=-no-pie; }
  for f in caller main; do $cc -O2 -Wall $c -c test/$f.c -o "$tmp/$f.o"; done
  $cc $l -fuse-ld=lld -Wl,-z,separate-loadable-segments "$tmp/main.o" "$tmp/caller.o" "$tmp/k.o" -o "$tmp/$kind"
  if "$tmp/$kind" > "$tmp/log"; then code=0; else code=$?; fi
  echo "$kind: $(cat "$tmp/log")"
  if [ "$code" != 0 ] || ! grep -q ': 624 cases, 0 failures$' "$tmp/log"; then echo "NOT passed: the linked program, exit code $code"; exit 1; fi
  lake env lean --run test/Receipt.lean "$tmp/$kind" "$tmp/filter_mod3.bin" kept "$tmp/caller.o" > "$tmp/log"
  cat "$tmp/log"
  if ! grep -q "^sha256 $(sha256sum "$tmp/filter_mod3.bin" | cut -d' ' -f1)$" "$tmp/log"; then echo "NOT passed: sha256sum disagrees"; exit 1; fi
  echo "sha256sum agrees"
done
echo "the feature word:"
"$image" object x86_64 "$tmp/w.o" cpu_feature_word="$tmp/cpu_feature_word.bin"
$cc -O1 -Wall -fuse-ld=lld test/word.c "$tmp/w.o" -o "$tmp/word"
python3 test/word.py "$tmp/word"
echo passed
