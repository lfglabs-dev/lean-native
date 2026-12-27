#!/bin/bash
# usage: programs.sh REVIEW TARGET_DIR      REVIEW is matrix, review-1 or review-2
# Puts the C and Lean test programs of one review into TARGET_DIR. They are not in this tree: lean-native lists every C
# file of its tree as trusted code. They are the commit below; it is a ref of the repository, not part of a branch.
set -eu -o pipefail
COMMIT=92b649bfce0eec449fcd3402adce3a513334071a
HERE=$(cd "$(dirname "$0")" && pwd); P=docs/research/ftlc/$1/runs
mkdir -p "$2"; T=$(cd "$2" && pwd)
cd "$(git -C "$HERE" rev-parse --show-toplevel)"
git cat-file -e "$COMMIT^{commit}" 2>/dev/null || git fetch -q origin "$COMMIT" || { echo "cannot get the test programs: git fetch origin $COMMIT failed" >&2; exit 1; }
git archive "$COMMIT" "$P" | tar -x -C "$T" --strip-components=5
for f in $(git ls-tree --name-only "$COMMIT:$P"); do [ -s "$T/$f" ] || { echo "missing or empty: $T/$f" >&2; exit 1; }; done
