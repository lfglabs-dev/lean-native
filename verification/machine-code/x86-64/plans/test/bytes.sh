#!/bin/sh
# Makes Plans/ByteCodes.lean, Plans/ByteLanesCodes.lean and Plans/ByteProgram.lean again: test/bytes.sh [DIR]. Needs clang and ld.lld (those of the Lean toolchain will do).
set -eu
cd "$(dirname "$0")/.."
tmp=${1:-$(mktemp -d)}
image=${IMAGE:-../../image/.lake/build/bin/image}
lake env lean --run test/ByteCodes.lean "$tmp"
lake env lean --run test/ByteExpected.lean "$tmp/expected.bin"
clang --target=x86_64-linux-gnu -Os -ffreestanding -fno-stack-protector -fno-ident -fno-asynchronous-unwind-tables \
  -fomit-frame-pointer -fcf-protection=none -fno-pie -c test/tail.c -o "$tmp/c.o"
"$image" object x86_64 "$tmp/hash.o" entry="$tmp/hash.bin"
clang --target=x86_64-linux-gnu -nostdlib -static -fuse-ld=lld -Wl,-T,../entry/test/small.ld -Wl,-e,pass \
  -Wl,-z,max-page-size=4096 -Wl,--build-id=none "$tmp/c.o" "$tmp/hash.o" -o "$tmp/hash"
python3 -I test/bytes.py "$tmp" codes > Plans/ByteCodes.lean
python3 -I test/bytes.py "$tmp" lanes > Plans/ByteLanesCodes.lean
python3 -I test/bytes.py "$tmp" program > Plans/ByteProgram.lean
