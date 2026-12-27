#!/bin/sh
# Makes Entry/Example.lean again: test/example.sh [DIR]. Needs clang and ld.lld (those of the Lean toolchain will do).
set -eu
cd "$(dirname "$0")/.."
tmp=${1:-$(mktemp -d)}
image=${IMAGE:-../../image/.lake/build/bin/image}
lake env lean --run test/Bytes.lean "$tmp"
"$image" object x86_64 "$tmp/k.o" filter_mod3="$tmp/filter_mod3.bin"
clang --target=x86_64-linux-gnu -Os -ffreestanding -fno-stack-protector -fno-ident -fno-asynchronous-unwind-tables \
  -fomit-frame-pointer -fcf-protection=none -fno-pie -c test/caller.c -o "$tmp/c.o"
clang --target=x86_64-linux-gnu -nostdlib -static -fuse-ld=lld -Wl,-T,test/small.ld -Wl,-z,max-page-size=4096 \
  -Wl,--build-id=none "$tmp/c.o" "$tmp/k.o" -o "$tmp/p"
python3 -I test/example.py "$tmp/p" "$tmp/c.o" "$tmp/filter_mod3.bin" > Entry/Example.lean
