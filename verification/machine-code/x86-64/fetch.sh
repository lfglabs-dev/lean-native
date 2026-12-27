#!/bin/bash
# Fetch the pinned model into ./port and apply the port to Lean 4.37.1. Only this commit and `x86-model`, about 30 MB.
set -euo pipefail
cd "$(dirname "$0")"
pin=3237c1496bb7566637d2bacf51c67d8c984d4e56
if [ ! -d port ]; then
  git init -q port
  git -C port remote add origin https://github.com/anthropics/rattle
  git -C port sparse-checkout set x86-model
fi
git -C port cat-file -e "$pin^{commit}" 2>/dev/null || git -C port fetch -q --depth 1 --filter=blob:none origin "$pin"
git -C port checkout -q --force --detach "$pin"
git -C port apply "$PWD/port.patch"
git -C port diff --stat
