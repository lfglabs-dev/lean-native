#!/bin/sh
# `lean-native build-exe` leaves no program when `x86-entry check` does not accept the linked file: test/buildexe/refuse.sh.
# Run after `lake build` here, `lake build x86-entry` here, and `lake build` in the root package.
set -eu
cd "$(dirname "$0")/../.."
native=${NATIVE:-../../../../.lake/build/bin/lean-native}
real=$PWD/.lake/build/bin/x86-entry
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean --run test/Bytes.lean "$tmp"
cp test/buildexe/badhelper.py "$tmp"
build() { "$native" build-exe --backend=hybrid $flags --x86-entry "$1" test/buildexe/Thirds.lean -o "$tmp/p" > "$tmp/log" 2>&1; }
for flags in "" "--lto=thin --enable-dataflow"; do
echo "flags: $flags"
build "$real" || { cat "$tmp/log"; exit 1; }
grep -q '"path":"image"' "$tmp/log" || { echo "NOT passed: no image"; exit 1; }
[ "$("$tmp/p" 100)" = "33 11583 100" ] || { echo "NOT passed: wrong answer"; exit 1; }
X86_ENTRY_SECONDS=0 build "$real" || { cat "$tmp/log"; exit 1; }
grep -q 'exit code 3' "$tmp/log" && [ "$("$tmp/p" 100)" = "33 11583 100" ] || { echo "NOT passed: a helper that is too slow"; exit 1; }
echo "slow: ordinary code"
for how in linked object crash silent; do
  printf '#!/bin/sh\nexec python3 -I "%s" "%s" %s "$@"\n' "$tmp/badhelper.py" "$real" $how > "$tmp/helper"
  chmod +x "$tmp/helper"
  # an older program with this name must go too
  echo old > "$tmp/p"
  if build "$tmp/helper"; then echo "NOT passed: $how was accepted"; exit 1; fi
  if [ -e "$tmp/p" ] || [ -e "$tmp/p.unchecked" ]; then echo "NOT passed: $how left a program"; exit 1; fi
  echo "$how: $(tail -n 1 "$tmp/log")"
done
done
echo passed
