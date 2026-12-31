#!/bin/bash
# vote3.sh <clean-build binary> <new work directory>: the files of the third vote on the design, see `forged.sh`.
exec "$(dirname "$0")/forged.sh" vote3 "$@"
