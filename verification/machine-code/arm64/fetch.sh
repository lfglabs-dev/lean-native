#!/bin/bash
# Fetch the file names and hashes of the pinned upstream commit into ./upstream, to compare `vendor/` with them.
# No file content is fetched: other parts of that repository have other licences.
set -euo pipefail
cd "$(dirname "$0")"
pin=af5086ea93b3b41e989462d01991333ff78d5553
if [ ! -d upstream ]; then
  git init -q --bare upstream
  git -C upstream remote add origin https://github.com/google-deepmind/code-verification
fi
git -C upstream cat-file -e "$pin^{commit}" 2>/dev/null || git -C upstream fetch -q --depth 1 --filter=blob:none origin "$pin"
git -C upstream ls-tree -r "$pin" arm64-semantics | wc -l
