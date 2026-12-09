#!/usr/bin/env bash
# Dev-loop regression for the build inputs (reviewer request, 2026-12-07): one clean game
# build, a read-only freshness check, a first proof through the real API, and a changed asset
# that really refreshes `.lake/gamedata/images`. Runs against the dev container (scripts/dev.sh).
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PROBE="$ROOT/images/.freshness-probe.txt"
cleanup() { rm -f "$PROBE"; "$ROOT/scripts/assets-manifest.sh" --write >/dev/null 2>&1 || true; }
trap cleanup EXIT
NAME="${NTGAME_DEV_CONTAINER:-ntgame-dev}"
GAME=/workspaces/lean-number-theory-game
BASE="${NTGAME_URL:-http://127.0.0.1:3001}"
inc() { docker exec -w "$GAME" -e LEAN_NUM_THREADS="${NTGAME_CPUS:-4}" "$NAME" bash -c "$1"; }
fail() { echo "FRESHNESS FAIL: $*" >&2; exit 1; }
"$ROOT/scripts/assets-manifest.sh" --check
"$ROOT/scripts/dev.sh" sync
echo "== 1. clean game build (one pass)"
inc 'rm -rf .lake/build .lake/gamedata .i18n && nice -n 19 lake build 2>&1 | grep -v "^✔\|^⚠ \[\|^ℹ" | tail -2'
echo "== 2. read-only freshness check"
inc 'lake build --no-build 2>&1 | tail -1' | tee /tmp/ntgame-nobuild.txt
grep -q "All targets up-to-date" /tmp/ntgame-nobuild.txt || fail "targets out of date right after a clean build"
echo "== 3. first proof through the real API"
"$ROOT/scripts/dev.sh" stop-serve >/dev/null; sleep 2; "$ROOT/scripts/dev.sh" serve
ID=$(curl -s -X POST "$BASE/api/lean/start/local/lean-number-theory-game" | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["id"])')
r=$(curl -s -m 600 -X POST "$BASE/api/lean/instances/$ID/check" -H 'Content-Type: application/json' -d '{"world":"FirstSteps","level":1,"difficulty":2,"inventory":[],"tactics":["rfl"]}')
curl -s -X POST "$BASE/api/lean/instances/$ID/stop" >/dev/null
python3 -I -c 'import json,sys; r=json.loads(sys.argv[1]); assert r.get("completed") is True, r; print("first proof after clean build: completed")' "$r"
echo "== 4. a changed asset refreshes the game data"
stamp="freshness-check $(date -u +%FT%TZ)"
echo "$stamp" > "$PROBE"
"$ROOT/scripts/assets-manifest.sh" --write >/dev/null
"$ROOT/scripts/dev.sh" sync
inc 'nice -n 19 lake build 2>&1 | grep -v "^✔\|^⚠ \[\|^ℹ" | tail -1'
inc "grep -q \"$stamp\" .lake/gamedata/images/.freshness-probe.txt" || fail "gamedata/images not refreshed after the asset change"
inc 'lake build --no-build 2>&1 | tail -1' | grep -q "All targets up-to-date" || fail "out of date after the asset rebuild"
echo "asset change refreshed .lake/gamedata/images and the tree is fresh again"
echo "== 5. the probe asset is removed again (host tree unchanged)"
rm -f "$PROBE"; "$ROOT/scripts/assets-manifest.sh" --write >/dev/null; "$ROOT/scripts/dev.sh" sync
echo "FRESHNESS OK"
