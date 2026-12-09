#!/usr/bin/env bash
# Builds the engine's Lean package (GameServer, path dependency ../leangame/server/lean) in
# its own run. Lake 5 computes the game's `extraDep` trace from these modules; building them
# in the same run as the game left the game modules marked out-of-date afterwards (seen in
# the milestone-1 slice), so they are built here, before any game module.
set -euo pipefail
cd /workspaces/lean-number-theory-game
cpuset="${NTGAME_CPUSET:-6-19}"
export LEAN_NUM_THREADS="${NTGAME_JOBS:-4}"
run() { nice -n 19 taskset -c "$cpuset" "$@"; }
echo "== guard: Mathlib must still be fully cached"
run lake build Mathlib --no-build >/dev/null 2>&1 || { echo "Mathlib would be rebuilt"; exit 1; }
echo "== lake build GameServer"
run lake build GameServer 2>&1 | tail -3
test -f ../leangame/server/lean/.lake/build/lib/lean/GameServer.olean || { echo "GameServer.olean missing"; exit 1; }
run lake build GameServer --no-build >/dev/null || { echo "GameServer not up to date after build"; exit 1; }
echo "== GameServer ok"
