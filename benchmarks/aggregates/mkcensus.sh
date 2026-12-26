#!/usr/bin/env bash
# mkcensus.sh <repo> <output binary>: compile the census tool against the compiler of <repo>
set -e
here=$(cd "$(dirname "$0")" && pwd); cd "$1"; ulimit -v 24000000
lake env lean --root="$here" "$here/F5Census.lean" -c "$2.c"
lake env leanc -O2 -rdynamic -o "$2" "$2.c" $(find "$PWD/.lake" -name '*.c.o.export' | grep -vE '/Driver/Main\.') $(find "$PWD/.lake/packages" -name '*.a')
