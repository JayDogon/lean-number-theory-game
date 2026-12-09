#!/usr/bin/env bash
# Run a release candidate image as an isolated test instance and record the evidence that
# scripts/release.sh verify/promote requires.
#   scripts/ea-test.sh <tag> [step ...]     steps: smoke | replay | browser   (default: all three)
#   e.g. scripts/ea-test.sh ntgame:ea-2026-12-07-r1 browser
# Test instance: container ntgame-ea-test on http://127.0.0.1:3003 (player: ntgame-play on 3000,
# dev: ntgame-dev on 3001). smoke = API checks; replay = strict fixture replay; browser = fresh-
# profile packet (slice + World 1 end-to-end + map unlock of World 2 + W2.1 error/repair), then
# `docker restart` and the resume spec with the saved profile. Each step writes its own evidence
# under build/release/<tag>/ (smoke.log+smoke.ok, replay.log+replay-report.json, browser.log+
# browser.ok); the .ok files hold the image ID. The test container is removed at the end.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; cd "$ROOT"
TAG="${1:?release tag}"; shift || true
STEPS=("$@"); [ "${#STEPS[@]}" -gt 0 ] || STEPS=(smoke replay browser)
NAME="${NTGAME_TEST_CONTAINER:-ntgame-ea-test}"; PORT="${NTGAME_TEST_PORT:-3003}"
BASE="http://127.0.0.1:${PORT}"; DIR="build/release/${TAG#ntgame:}"; mkdir -p "$DIR"
IMAGE_ID="$(docker image inspect "$TAG" --format '{{.Id}}')"
cleanup() { docker rm -f "$NAME" >/dev/null 2>&1 || true; }
trap cleanup EXIT
cleanup
wait_ready() { local i; for i in $(seq 1 120); do curl -sf -m 2 "$BASE/api/data/local/lean-number-theory-game/game" -o /dev/null && return 0; sleep 1; done; echo "test instance did not come up"; docker logs "$NAME" | tail -20; return 1; }
run_instance() {
  docker run -d --name "$NAME" --label ntgame.launcher=ea-test --label "ntgame.release=$TAG" \
    --cap-drop=ALL --security-opt=no-new-privileges:true \
    --cpuset-cpus "${NTGAME_CPUSET:-6-19}" --cpus "${NTGAME_CPUS:-4}" --memory "${NTGAME_MEMORY:-12g}" --pids-limit 512 \
    -p "127.0.0.1:${PORT}:3000" -e HOST=127.0.0.1 -e PORT=8000 -e CLIENT_PORT=3000 -e NODE_OPTIONS=--dns-result-order=ipv4first \
    -e NTGAME_NICE=19 "$IMAGE_ID" >/dev/null
  wait_ready
}
echo "== $TAG ($IMAGE_ID) as $NAME on $BASE; steps: ${STEPS[*]}"
run_instance
for s in "${STEPS[@]}"; do
  case "$s" in
    smoke)
      rm -f "$DIR/smoke.ok"; echo "== smoke"
      scripts/smoke-api.sh "$BASE" 2>&1 | tee "$DIR/smoke.log"; echo "$IMAGE_ID" > "$DIR/smoke.ok" ;;
    replay)
      rm -f "$DIR/replay-report.json"; echo "== strict replay"
      NTGAME_IMAGE_ID="$IMAGE_ID" NTGAME_REPLAY_OUT="$ROOT/$DIR/replay-report.json" scripts/replay-levels.sh "$BASE" 2>&1 | tee "$DIR/replay.log" ;;
    browser)
      rm -f "$DIR/browser.ok" tests/browser/out/ea-state.json; echo "== browser: fresh profile (slice, World 1 end to end, map unlock, W2.1 error/repair)"
      scripts/browser-tests.sh "$BASE" specs/slice.spec.mjs specs/ea.spec.mjs specs/images.spec.mjs 2>&1 | tee "$DIR/browser.log"
      echo "== restart the instance, then resume with the saved browser profile"
      docker restart "$NAME" >/dev/null; wait_ready
      scripts/browser-tests.sh "$BASE" specs/ea-resume.spec.mjs 2>&1 | tee -a "$DIR/browser.log"
      echo "$IMAGE_ID" > "$DIR/browser.ok" ;;
    *) echo "unknown step $s"; exit 2 ;;
  esac
done
echo "== EA TEST OK ($TAG; steps ${STEPS[*]}); evidence in $DIR"
