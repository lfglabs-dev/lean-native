#!/bin/sh
# `lean-native build-exe` leaves no program when `x86-entry check` does not accept the linked file, and no machine code when the
# gate read another program: test/buildexe/refuse.sh.
# Run after `lake build` here, `lake build x86-entry` here, and `lake build` in the root package.
set -eu
cd "$(dirname "$0")/../.."
native=${NATIVE:-../../../../.lake/build/bin/lean-native}
real=$PWD/.lake/build/bin/x86-entry
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean --run test/Bytes.lean "$tmp"
cp test/buildexe/badhelper.py "$tmp"
lake env lean -o "$tmp/Main.olean" test/buildexe/Thirds.lean
sed 's/% 3 == 0/% 3 == 1/' test/buildexe/Thirds.lean > "$tmp/Other.lean"
helper() { printf '#!/bin/sh\nexec python3 -I "%s" "%s" %s "$@"\n' "$tmp/badhelper.py" "$real" $1 > "$tmp/helper"; chmod +x "$tmp/helper"; }
build() { "$native" build-exe --backend=hybrid $flags --x86-entry "$1" "${2:-test/buildexe/Thirds.lean}" -o "$tmp/p" > "$tmp/log" 2>&1; }
for flags in "" "--lto=thin --enable-dataflow"; do
echo "flags: $flags"
build "$real" || { cat "$tmp/log"; exit 1; }
grep -q '"path":"image"' "$tmp/log" || { echo "NOT passed: no image"; exit 1; }
[ "$("$tmp/p" 5003)" = "1667 29185836 5003" ] || { echo "NOT passed: wrong answer"; exit 1; }
for how in linked object symbol crash silent; do
  helper $how
  # an older program with this name must go too
  echo old > "$tmp/p"
  if build "$tmp/helper"; then echo "NOT passed: $how was accepted"; exit 1; fi
  if [ -e "$tmp/p" ] || [ -e "$tmp/p.unchecked" ]; then echo "NOT passed: $how left a program"; exit 1; fi
  echo "$how: $(tail -n 1 "$tmp/log")"
done
# the proof is about Thirds.lean, the program keeps the numbers with rest 1
helper other
build "$tmp/helper" "$tmp/Other.lean" || { cat "$tmp/log"; exit 1; }
grep -q '"reason":"the gate read another program"' "$tmp/log" || { echo "NOT passed: other"; tail -n 1 "$tmp/log"; exit 1; }
[ "$("$tmp/p" 5003)" != "1667 29185836 5003" ] || { echo "NOT passed: other gives the answer of Thirds.lean"; exit 1; }
echo "other: $("$tmp/p" 5003)"
done
echo passed
