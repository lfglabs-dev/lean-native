#!/bin/sh
# Other bytes in the entry, and no proof changed: test/other.sh. Needs `lake build`, clang and ld.lld.
# Makes the linked program with the kernels of Entry/Other.lean in place of those of the lowering, and compiles Example and
# Witness for it. Witness.lean is the same file, so its theorems hold for these bytes too. Nothing in the package is written.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
cp -r .lake/build/lib/lean "$tmp/lib"
rm "$tmp/lib/Entry/Example."* "$tmp/lib/Entry/Witness."*
sh test/example.sh "$tmp" "$tmp/Example.lean" other
if cmp -s Entry/Example.lean "$tmp/Example.lean"; then echo "NOT passed: the bytes are the same"; exit 1; fi
path=$tmp/lib:$(lake env printenv LEAN_PATH)
LEAN_PATH=$path lean -R "$tmp" -o "$tmp/lib/Entry/Example.olean" "$tmp/Example.lean"
LEAN_PATH=$path lean -o "$tmp/lib/Entry/Witness.olean" Entry/Witness.lean
printf 'import Entry.Witness\n#eval (Entry.entryCode.size, Entry.loadSize)\n#print axioms Entry.five_sve\n#print axioms Entry.large_refused\n' > "$tmp/Ax.lean"
LEAN_PATH=$path lean "$tmp/Ax.lean"
echo "passed: $tmp"
