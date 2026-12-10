#!/usr/bin/env bash
# Gate 6: headless Chromium (pinned Playwright image) against the running launcher.
# Usage: scripts/browser-tests.sh [base-url] [playwright args...]
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASE="${1:-http://127.0.0.1:3001}"; shift || true
IMAGE="${NTGAME_BROWSER_IMAGE:-ntgame:browser}"
mkdir -p "$ROOT/tests/browser/out"
if ! docker image inspect "$IMAGE" >/dev/null 2>&1 || [ "${FORCE_BUILD:-0}" = 1 ]; then
  DOCKER_BUILDKIT=1 nice -n 19 docker build -t "$IMAGE" -f "$ROOT/docker/Dockerfile.browser" "$ROOT"
fi
curl -sf -m 5 "$BASE/api/data/local/lean-number-theory-game/game" -o /dev/null || { echo "game not reachable at $BASE (run scripts/dev.sh serve or scripts/ea-test.sh first)"; exit 1; }
# --network host: the game is published on the host's loopback only; no port of the test
# container is exposed. The container is the same every run (clean profile per test).
docker run --rm --network host --ipc=host --cpuset-cpus "${NTGAME_CPUSET:-6-19}" \
  -e NTGAME_URL="$BASE" -v "$ROOT/tests/browser/out:/tests/out" "$IMAGE" "$@"
