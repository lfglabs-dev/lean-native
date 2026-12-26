#!/bin/sh
# The entries under qemu, on a CPU with SVE and on one without it; needs clang, ld.lld and qemu-aarch64.
# test/run.sh [SEED [PLANS]]; QEMU, CC and IMAGE can be set. Run after `lake build` here and in ../../image.
set -eu
cd "$(dirname "$0")/.."
qemu=${QEMU:-qemu-aarch64}; cc="${CC:-clang} --target=aarch64-linux-gnu -ffreestanding -fno-stack-protector"
image=${IMAGE:-../../image/.lake/build/bin/image}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
$cc -nostdlib -static -O1 -fuse-ld=lld -Wall test/harness.c -o "$tmp/harness"
lake env lean --run test/Cases.lean "$tmp/cases" "${1:-1}" "${2:-400}"
for cpu in max max,sve-default-vector-length=16 max,sve-default-vector-length=256 max,sve=off; do
  echo "CPU $cpu:"
  "$qemu" -cpu $cpu "$tmp/harness" "$tmp/cases"
done
echo "the filters that write a Lean array:"
lake env lean --run test/Cases.lean "$tmp/boxed" "${1:-1}" 1 boxed
for cpu in max max,sve-default-vector-length=16 max,sve-default-vector-length=256 max,sve=off; do
  echo "CPU $cpu:"
  "$qemu" -cpu $cpu "$tmp/harness" "$tmp/boxed"
done
echo "the same with wrong code, 2 failures expected:"
lake env lean --run test/Cases.lean "$tmp/wrong" 1 1 boxed-wrong
if "$qemu" -cpu max "$tmp/harness" "$tmp/wrong" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
if [ "$code" != 1 ] || ! grep -q '2 cases, 2 run and 0 refused by the guard, 2 failures$' "$tmp/log"; then echo "NOT passed: a wrong case was not reported"; exit 1; fi
echo "wrong code, 3 failures expected:"
lake env lean --run test/Cases.lean "$tmp/wrong" 1 1 wrong
if "$qemu" -cpu max "$tmp/harness" "$tmp/wrong" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
if [ "$code" != 1 ] || ! grep -q '3 cases, 0 run and 3 refused by the guard, 3 failures$' "$tmp/log"; then echo "NOT passed: a wrong case was not reported"; exit 1; fi
echo "the SVE bit set by force: right with SVE, an illegal instruction without it:"
lake env lean --run test/Cases.lean "$tmp/illegal" 1 1 illegal
"$qemu" -cpu max "$tmp/harness" "$tmp/illegal"
if (ulimit -c 0; exec "$qemu" -cpu max,sve=off "$tmp/harness" "$tmp/illegal") > "$tmp/log" 2>&1; then code=0; else code=$?; fi
if [ "$code" != 132 ]; then cat "$tmp/log"; echo "NOT passed: exit code $code, not an illegal instruction"; exit 1; fi
echo "illegal instruction"
echo "linked programs:"
lake env lean --run test/Bytes.lean "$tmp/filter.bin"
"$image" object aarch64 "$tmp/k.o" filter_mod3="$tmp/filter.bin"
for kind in exec pie; do
  [ $kind = pie ] && { c=-fPIE; l=-static-pie; } || { c=-fno-pie; l=-static; }
  for f in caller main; do $cc -O2 $c -c test/$f.c -o "$tmp/$f.o"; done
  $cc -nostdlib -fuse-ld=lld -Wl,-z,separate-loadable-segments $l "$tmp/main.o" "$tmp/caller.o" "$tmp/k.o" -o "$tmp/$kind"
  for cpu in max max,sve=off; do "$qemu" -cpu $cpu "$tmp/$kind"; echo "$kind, CPU $cpu: right"; done
  lake env lean --run test/Receipt.lean "$tmp/$kind" "$tmp/filter.bin" "$tmp/caller.o" > "$tmp/log"
  cat "$tmp/log"
  if ! grep -q "^sha256 $(sha256sum "$tmp/filter.bin" | cut -d' ' -f1)$" "$tmp/log"; then echo "NOT passed: sha256sum disagrees"; exit 1; fi
  echo "sha256sum agrees"
done
echo passed
