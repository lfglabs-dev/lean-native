#!/bin/sh
# Makes Plans/Programs.lean again: test/programs.sh [DIR]. Needs clang and ld.lld (those of the Lean toolchain will do).
set -eu
cd "$(dirname "$0")/.."
tmp=${1:-$(mktemp -d)}
image=${IMAGE:-../../image/.lake/build/bin/image}
lake env lean --run test/Codes.lean "$tmp"
clang --target=x86_64-linux-gnu -Os -ffreestanding -fno-stack-protector -fno-ident -fno-asynchronous-unwind-tables \
  -fomit-frame-pointer -fcf-protection=none -fno-pie -c test/tail.c -o "$tmp/c.o"
for name in filter refusal; do
  "$image" object x86_64 "$tmp/$name.o" entry="$tmp/$name.bin"
  clang --target=x86_64-linux-gnu -nostdlib -static -fuse-ld=lld -Wl,-T,../entry/test/small.ld -Wl,-e,pass \
    -Wl,-z,max-page-size=4096 -Wl,--build-id=none "$tmp/c.o" "$tmp/$name.o" -o "$tmp/$name"
done
python3 -I test/programs.py "$tmp" > Plans/Programs.lean
