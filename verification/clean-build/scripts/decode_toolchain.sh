#!/bin/bash
# decode_toolchain.sh: `check-decode` on every .olean file of the toolchain, so that a new version of Lean cannot change the format unseen.
# Also the contents of the extension entries that the clean compile uses.
# One file is refused on purpose: the one that declares `Quot`. The parts `.olean.server` and `.olean.private` are not read.
D=$(cd "$(dirname "$0")/.." && pwd); L=$(cd "$D" && lean --print-prefix)/lib/lean
find "$L" -name '*.olean' | sort | xargs -n 200 "$D/.lake/build/bin/check-decode" | grep -v ': syntax not read ' | awk -v lib="$L/" '
  / files, .* not the same$/ { files += $1; constants += $3; next }
  $0 == lib "Init/Prelude.olean: a quotient constant" || $0 == lib "Init/Core.olean: a quotient constant" { quot++; next }
  /^entries of [A-Za-z]*: [0-9]+ compared$/ { sub(":", "", $3); entries[$3] += $4; next }
  { print; bad++ }
  END { for (k in entries) print entries[k] " entries of " k | "sort -k4"; close("sort -k4"); print files " files, " constants " constants, " bad+0 " not the same, " quot+0 " refused for Quot"; exit !(files > 0 && !bad && quot == 1) }'
