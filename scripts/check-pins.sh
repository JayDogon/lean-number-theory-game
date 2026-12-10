#!/usr/bin/env bash
# Gate 1: record and assert the resolved pin tuple of an image (default ntgame:play).
# Writes docker/versions.lock when called with --write; otherwise compares against it.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
IMAGE="${NTGAME_IMAGE:-ntgame:play}"
MODE="${1:-check}"
LOCK="${NTGAME_LOCK_OUT:-$ROOT/docker/versions.lock}"
want_leangame=8e19f0f298cf34654a5c7d68482987b44296e010
want_mathlib=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
# hhu-adam/GameServer tag v4.36.0 (approved by the reviewer on 2026-12-07): its tree equals the
# engine's server/lean subtree at the host commit, which is what the game builds against.
want_gameserver=5a20d428de380aa233285ef465df3b37d909fd05
want_gameserver_tree=56a6725f82d6694d53d2a416e015341e30f0bfff
want_toolchain="leanprover/lean4:v4.36.0"
base_digest=sha256:008d90daa542ed4e8c53a0233eb482d028d050700d01a4f4206a8efc89466b39

probe() {
  docker run --rm --entrypoint bash "$IMAGE" -c '
set -e
cd /workspaces/leangame
echo "leangame_sha=$(git rev-parse HEAD)"
echo "leangame_tag=$(git describe --tags --exact-match 2>/dev/null || echo untagged)"
echo "engine_patches_sha256=$(cat engine-patches.sha256 2>/dev/null || echo missing)"
echo "gameserver_tree=$(git rev-parse HEAD:server/lean)"
echo "node=$(node --version)"
echo "npm=$(npm --version)"
echo "lean=$(lean --version)"
echo "lake=$(lake --version)"
echo "elan=$(elan --version | head -1)"
cd /workspaces/lean-number-theory-game
echo "toolchain=$(cat lean-toolchain)"
python3 - <<PY
import json
m=json.load(open("lake-manifest.json"))
for p in m["packages"]:
    if p["type"]=="git": print("dep_" + p["name"] + "=" + p["rev"])
    else: print("dep_" + p["name"] + "=path:" + p["dir"])
PY
echo "mathlib_oleans=$(find .lake/packages/mathlib/.lake/build/lib/lean/Mathlib -name "*.olean" | wc -l)"
echo "gameserver_dir_sha256=$(cd ../leangame/server/lean && find . -path ./.lake -prune -o -type f -name "*.lean" -print0 | sort -z | xargs -0 sha256sum | sha256sum | cut -d" " -f1)"
echo "levels=$(ls .lake/gamedata 2>/dev/null | grep -c "^level__" || true)"
'
}
out="$(probe)"
echo "$out"
grep -q "^leangame_sha=$want_leangame$" <<<"$out" || { echo "FAIL: leangame SHA"; exit 1; }
grep -q "^leangame_tag=v4.36.0$" <<<"$out" || { echo "FAIL: leangame tag"; exit 1; }
grep -q "^dep_mathlib=$want_mathlib$" <<<"$out" || { echo "FAIL: mathlib rev"; exit 1; }
grep -q "^toolchain=$want_toolchain$" <<<"$out" || { echo "FAIL: toolchain"; exit 1; }
grep -q "^lean=Lean (version 4.36.0" <<<"$out" || { echo "FAIL: lean --version"; exit 1; }
grep -q "^dep_GameServer=path:../leangame/server/lean$" <<<"$out" || { echo "FAIL: GameServer must be the engine checkout"; exit 1; }
grep -q "^gameserver_tree=$want_gameserver_tree$" <<<"$out" || { echo "FAIL: server/lean tree is not the approved GameServer tree"; exit 1; }
image_id="$(docker image inspect "$IMAGE" --format '{{.Id}}')"
if [ "$MODE" = "--write" ]; then
  { echo "# Resolved pin tuple of $IMAGE, written by scripts/check-pins.sh on $(date -u +%FT%TZ)"
    echo "base_image=mcr.microsoft.com/devcontainers/javascript-node:26-bookworm@$base_digest"
    echo "image_id=$image_id"
    echo "gameserver_commit=$want_gameserver (hhu-adam/GameServer tag v4.36.0; same tree as host server/lean)"
    echo "$out"; } > "$LOCK"
  echo "wrote $LOCK"
else
  test -f "$LOCK" || { echo "FAIL: $LOCK missing (run with --write after a build)"; exit 1; }
  for k in leangame_sha leangame_tag gameserver_tree engine_patches_sha256 node lean toolchain dep_mathlib dep_GameServer gameserver_dir_sha256; do
    want="$(grep "^$k=" "$LOCK" | head -1)"; have="$(grep "^$k=" <<<"$out" | head -1)"
    [ "$want" = "$have" ] || { echo "FAIL: $k differs: lock '$want' vs image '$have'"; exit 1; }
  done
  echo "PINS OK ($IMAGE)"
fi
