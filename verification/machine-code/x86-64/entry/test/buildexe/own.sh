#!/bin/sh
# own.sh NATIVE: `Own.lean` with an image and by LLVM alone must print the same, without a leak (200 pages of play).
set -e
here=$(dirname "$(realpath "$0")"); d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
"$1" build-exe --backend=hybrid "$here/Own.lean" -o "$d/image" | grep -q '"path":"image"'
"$1" build-exe --backend=lake-llvm "$here/Own.lean" -o "$d/llvm" > /dev/null
objdump -d "$d/image" | grep -q 'call.*<lean_free_object'
"$d/image" > "$d/a" 2> "$d/pages"; "$d/llvm" > "$d/b" 2> /dev/null; cmp "$d/a" "$d/b"
cat "$d/pages"; awk '{ if ($NF > $(NF-4) + 200) bad = 1 } END { exit bad }' "$d/pages"
echo passed
