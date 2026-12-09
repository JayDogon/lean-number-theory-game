#!/usr/bin/env bash
# Append-only upgrade check on the test origin (never the player's): play the OLD release with
# a fresh browser profile (ea.spec.mjs saves it), stop it, start the NEW release on the same
# port and game ID, and verify with upgrade.spec.mjs that proofs, map state, earned cards and
# the game ID survive and that proving still works. Writes build/release/<new>/upgrade.log and
# upgrade.ok (holds "<old image id> -> <new image id>").
#   scripts/upgrade-test.sh <old-tag> <new-tag> "<New world title>|<New world title>|..."   (titles may contain commas)
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; cd "$ROOT"
OLD="${1:?old tag}"; NEW="${2:?new tag}"; WORLDS="${3:-}"
NAME="${NTGAME_TEST_CONTAINER:-ntgame-ea-test}"; PORT="${NTGAME_TEST_PORT:-3003}"; BASE="http://127.0.0.1:${PORT}"
DIR="build/release/${NEW#ntgame:}"; mkdir -p "$DIR"
OLD_ID="$(docker image inspect "$OLD" --format '{{.Id}}')"; NEW_ID="$(docker image inspect "$NEW" --format '{{.Id}}')"
cleanup() { docker rm -f "$NAME" >/dev/null 2>&1 || true; }
trap cleanup EXIT
wait_ready() { local i; for i in $(seq 1 120); do curl -sf -m 2 "$BASE/api/data/local/lean-number-theory-game/game" -o /dev/null && return 0; sleep 1; done; echo "instance did not come up"; return 1; }
run_instance() { # <image id>
  docker run -d --name "$NAME" --label ntgame.launcher=ea-test --cap-drop=ALL --security-opt=no-new-privileges:true \
    --cpuset-cpus "${NTGAME_CPUSET:-6-19}" --cpus "${NTGAME_CPUS:-4}" --memory "${NTGAME_MEMORY:-12g}" --pids-limit 512 \
    -p "127.0.0.1:${PORT}:3000" -e HOST=127.0.0.1 -e PORT=8000 -e CLIENT_PORT=3000 -e NODE_OPTIONS=--dns-result-order=ipv4first \
    -e NTGAME_NICE=19 "$1" >/dev/null; wait_ready; }
rm -f "$DIR/upgrade.ok" tests/browser/out/ea-state.json
{
  echo "== OLD $OLD ($OLD_ID) on $BASE: fresh profile plays World 1 and W2.1"
  cleanup; run_instance "$OLD_ID"
  scripts/browser-tests.sh "$BASE" specs/ea.spec.mjs
  echo "== stop OLD, start NEW $NEW ($NEW_ID) on the same origin"
  cleanup; run_instance "$NEW_ID"
  NTGAME_NEW_WORLDS="$WORLDS" scripts/browser-tests.sh "$BASE" specs/upgrade.spec.mjs
} 2>&1 | tee "$DIR/upgrade.log"
echo "$OLD_ID -> $NEW_ID" > "$DIR/upgrade.ok"
echo "== UPGRADE TEST OK: profile from $OLD survives on $NEW (evidence $DIR/upgrade.log)"
