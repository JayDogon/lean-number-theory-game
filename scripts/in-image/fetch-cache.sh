#!/usr/bin/env bash
# Resolves the locked dependency set and downloads the prebuilt Mathlib cache (network).
# The verification is a separate step (verify-cache.sh) so a failed check never repeats
# the download.
set -euo pipefail
cd /workspaces/lean-number-theory-game
cpuset="${NTGAME_CPUSET:-6-19}"
export LEAN_NUM_THREADS="${NTGAME_JOBS:-4}"
run() { nice -n 19 taskset -c "$cpuset" "$@"; }
echo "== toolchain: $(cat lean-toolchain) / $(lean --version)"
test -d ../leangame/server/lean || { echo "engine checkout missing"; exit 1; }
echo "== lake exe cache get"
run lake exe cache get
