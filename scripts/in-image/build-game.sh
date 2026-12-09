#!/usr/bin/env bash
# Builds the game (kernel-checks every level and emits .lake/gamedata via MakeGame).
# Fails on any error or warning in the build log, on `sorry`, and if Mathlib would compile.
set -euo pipefail
cd /workspaces/lean-number-theory-game
cpuset="${NTGAME_CPUSET:-6-19}"
export LEAN_NUM_THREADS="${NTGAME_JOBS:-4}"
run() { nice -n 19 taskset -c "$cpuset" "$@"; }

echo "== assets manifest must match images/"
/workspaces/lean-number-theory-game/scripts/assets-manifest.sh --check

echo "== guard: Mathlib must still be fully cached"
run lake build Mathlib --no-build >/dev/null 2>&1 || { echo "Mathlib would be rebuilt"; exit 1; }

echo "== lake build (LEAN_NUM_THREADS=$LEAN_NUM_THREADS, cpuset $cpuset)"
set +e
run lake build --wfail 2>&1 | tee build.log
status=${PIPESTATUS[0]}
set -e
test "$status" -eq 0 || { echo "lake build failed ($status)"; exit "$status"; }
if grep -nE "warning:|error:|sorry|declaration uses" build.log; then
  echo "build log contains warnings or errors"; exit 1
fi
test -f .lake/gamedata/game.json || { echo "MakeGame emitted no game.json"; exit 1; }
echo "== freshness: a second pass must replay everything"
run lake build --no-build >/tmp/nobuild-game.log 2>&1 || { echo "game targets out of date after build"; tail -5 /tmp/nobuild-game.log; exit 1; }
echo "== build ok: $(ls .lake/gamedata | grep -c '^level__') level files"
