#!/usr/bin/env bash
# Fails closed if building Mathlib would compile anything, or if lake rewrote the manifest.
set -euo pipefail
cd /workspaces/lean-number-theory-game
cpuset="${NTGAME_CPUSET:-6-19}"
export LEAN_NUM_THREADS="${NTGAME_JOBS:-4}"
run() { nice -n 19 taskset -c "$cpuset" "$@"; }
echo "== verifying the cache: no Mathlib module may need compiling"
oleans=$(find .lake/packages/mathlib/.lake/build/lib/lean/Mathlib -name '*.olean' | wc -l)
echo "Mathlib oleans present: $oleans"
test "$oleans" -gt 5000 || { echo "cache incomplete: only $oleans oleans"; exit 1; }
# `--no-build` exits non-zero as soon as any target is out of date.
if ! run lake build Mathlib --no-build >/tmp/nobuild.log 2>&1; then
  echo "cache incomplete: Mathlib would be rebuilt"; tail -20 /tmp/nobuild.log; exit 1
fi
tail -3 /tmp/nobuild.log
cmp lake-manifest.json /workspaces/manifest.orig || { echo "lake rewrote lake-manifest.json"; diff lake-manifest.json /workspaces/manifest.orig || true; exit 1; }
echo "== cache ok"
