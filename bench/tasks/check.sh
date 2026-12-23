#!/bin/bash
# bash check.sh PROJECT < File.lean: Lean's messages for the file inside ~/PROJECT (built)
source ~/.elan/env; cd ~/"$1" || exit 1
f=$(mktemp ./TaskXXXXXX.lean); cat > "$f"
timeout 900 lake env lean "$f" 2>&1; echo "exit $?"
rm -f "$f"; echo CHECK_DONE
