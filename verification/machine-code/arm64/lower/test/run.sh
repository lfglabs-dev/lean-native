#!/bin/sh
# Compiled bytes under qemu against `K.denote`; needs clang, ld.lld and qemu-aarch64 with SVE.
# test/run.sh [SEED [PROGRAMS]]; QEMU and CC can be set. Run after `lake build`.
# QEMU=native CORE=n runs on core n of this ARM64 Linux machine, with the vector length of the machine.
set -eu
cd "$(dirname "$0")/.."
qemu=${QEMU:-qemu-aarch64}
if [ "$qemu" = native ]; then
  [ "$(uname -m)" = aarch64 ] || { echo "native needs an ARM64 machine"; exit 2; }
  : "${CORE:?set CORE, the core to run on}"
  taskset -c "$CORE" true
  lengths=$(cat /proc/sys/abi/sve_default_vector_length)
  echo "core $CORE, MIDR $(cat "/sys/devices/system/cpu/cpu$CORE/regs/identification/midr_el1")"
else
  lengths="16 32 64 256"
fi
# run BYTES ARG..: the harness with vectors of BYTES bytes
run() {
  bytes=$1; shift
  if [ "$qemu" = native ]; then taskset -c "$CORE" "$@"
  else "$qemu" -cpu "max,sve-default-vector-length=$bytes" "$@"; fi
}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
${CC:-clang} --target=aarch64-linux-gnu -ffreestanding -nostdlib -static -O1 -fno-stack-protector \
  -fuse-ld=lld -Wall test/harness.c -o "$tmp/harness"
lake env lean --run test/Cases.lean "$tmp/cases" "${1:-1}" "${2:-300}" > "$tmp/log"
cat "$tmp/log"
want=$(sed -n 's/^all: \([0-9]* cases\),.*/\1/p' "$tmp/log")
case $want in "" | 0*) echo "NOT passed: no cases"; exit 1;; esac
for bytes in $lengths; do
  echo "SVE vectors of $bytes bytes:"
  if run "$bytes" "$tmp/harness" "$tmp/cases" > "$tmp/log"; then code=0; else code=$?; fi
  cat "$tmp/log"
  if [ "$code" != 0 ] || ! grep -q "^$want, 0 failures\$" "$tmp/log"; then echo "NOT passed: exit code $code, expected $want"; exit 1; fi
done
echo "wrong code, 4 failures expected:"
lake env lean --run test/Cases.lean "$tmp/wrong" 1 wrong
if run 16 "$tmp/harness" "$tmp/wrong" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
if [ "$code" != 1 ] || ! grep -q "^4 cases, 4 failures" "$tmp/log"; then
  echo "NOT passed: a wrong case was not reported"
  exit 1
fi
: > "$tmp/none"
if run 16 "$tmp/harness" "$tmp/none" > "$tmp/log"; then code=0; else code=$?; fi
if [ "$code" != 1 ] || ! grep -q '^0 cases, 0 failures$' "$tmp/log"; then echo "NOT passed: a file without cases, exit code $code"; exit 1; fi
echo passed
