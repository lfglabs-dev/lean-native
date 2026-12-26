#!/bin/sh
# The number of instructions of one call of entries that filter multiples of 3 into a Lean array: test/count.sh FILE...
# FILE is machine code as test/Bytes.lean writes it. Needs clang, ld.lld, llvm-nm and qemu-aarch64; QEMU, CC, NM and SIZES can
# be set. Also checks every result, on a CPU with SVE and on one without it.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
qemu=${QEMU:-qemu-aarch64}
sizes=${SIZES:-0 1 3 4 8 15 16 17 24 28 31 32 33 48 64 128 1024 100000}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in "$@"; do
  printf '.globl filter\n.type filter, %%function\n.balign 16\nfilter: .incbin "%s"\n.size filter, . - filter\n' "$f" > "$tmp/f.s"
  ${CC:-clang} --target=aarch64-linux-gnu -O2 -ffreestanding -fno-stack-protector -nostdlib -static -fuse-ld=lld -Wall \
    "$here/count.c" "$tmp/f.s" -o "$tmp/count"
  set -- $(${NM:-llvm-nm} -S "$tmp/count" | grep ' filter$')
  echo "$f, $(wc -c < "$f") bytes"
  for cpu in max,sve-default-vector-length=16 max,sve=off; do
    for n in $sizes; do
      "$qemu" -cpu $cpu -one-insn-per-tb -d exec,nochain -dfilter "0x$1+0x$2" -D "$tmp/trace" "$tmp/count" $n ||
        { echo "NOT passed: $cpu, $n numbers"; exit 1; }
      printf '%s:%s ' $n "$(grep -c '^Trace' "$tmp/trace" || true)"
    done
    echo "($cpu)"
  done
done
