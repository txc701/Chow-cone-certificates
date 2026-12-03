#!/bin/sh
# Build the ChowTail modules in dependency order with the Mathlib of the Chow cone repository.
# usage: build.sh <repo-lean-dir> <module> [<module> ...]     (module = file name without .lean)
PROJ="$(cd "$(dirname "$0")" && pwd)"
REPO="$1"; shift
cd "$REPO" || exit 1
mkdir -p "$PROJ/build/ChowTail"
for m in "$@"; do
  rm -f "$PROJ/build/ChowTail/$m.olean"
  OUT=$(PROJ="$PROJ" MOD="$m" lake env sh -c 'LEAN_PATH="$PROJ/build:$LEAN_PATH" lean -R "$PROJ" -o "$PROJ/build/ChowTail/$MOD.olean" "$PROJ/ChowTail/$MOD.lean"' 2>&1)
  RC=$?
  echo "$OUT" | sed "s|$PROJ/||g"
  if [ $RC -ne 0 ] || echo "$OUT" | grep -q "error\|sorryAx"; then echo "FAILED: $m (exit $RC)"; rm -f "$PROJ/build/ChowTail/$m.olean"; exit 1; fi
  if [ ! -f "$PROJ/build/ChowTail/$m.olean" ]; then echo "FAILED: $m (no olean)"; exit 1; fi
  echo "built: $m"
done
