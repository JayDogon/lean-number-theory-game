#!/usr/bin/env bash
# Author/dev loop (not needed to play): a long-lived container from the `deps` image with
# the sources synced in, so `lake build` is incremental. Throttled like every heavy job here
# (nice 19, cpuset, few jobs). Usage:
#   scripts/dev.sh up            build ntgame:deps if missing and start the dev container
#   scripts/dev.sh sync          copy the working tree into the container (no .lake)
#   scripts/dev.sh build [args]  sync + lake build (LEAN_NUM_THREADS=$NTGAME_CPUS, cpuset by docker)
#   scripts/dev.sh lean <file>   sync + lake env lean <file>
#   scripts/dev.sh sh [cmd...]   shell / command in the game dir
#   scripts/dev.sh serve         start the host inside the dev container (port 127.0.0.1:3001; the player release uses 3000)
#   scripts/dev.sh stop-serve    stop the host
#   scripts/dev.sh down          remove the dev container
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
NAME="${NTGAME_DEV_CONTAINER:-ntgame-dev}"
IMAGE="${NTGAME_DEPS_IMAGE:-ntgame:deps}"
CPUSET="${NTGAME_CPUSET:-6-19}"
CPUS="${NTGAME_CPUS:-4}"
PORT="${NTGAME_DEV_PORT:-3001}"
GAME=/workspaces/lean-number-theory-game
run_in() { docker exec -w "$GAME" -e LEAN_NUM_THREADS="$CPUS" "$NAME" nice -n 19 "$@"; }
sync_src() {
  # rsync in the container: the working tree is bind-mounted read-only at /src
  docker exec "$NAME" rsync -a --delete --exclude '.lake' --exclude '.git' --exclude 'build' \
    --exclude 'tests/browser/node_modules' --exclude 'tests/browser/.cache' /src/ "$GAME"/
}
cmd="${1:-}"; shift || true
case "$cmd" in
  up)
    docker image inspect "$IMAGE" >/dev/null 2>&1 || DOCKER_BUILDKIT=1 nice -n 19 docker build --target deps -t "$IMAGE" \
      --build-arg CPUSET="$CPUSET" --build-arg JOBS="$CPUS" -f "$ROOT/docker/Dockerfile" "$ROOT"
    if ! docker ps --filter "name=^${NAME}$" --format '{{.ID}}' | grep -q .; then
      docker rm -f "$NAME" >/dev/null 2>&1 || true
      docker run -d --name "$NAME" --label ntgame.launcher=dev \
        --cpuset-cpus "$CPUSET" --cpus "$CPUS" --memory "${NTGAME_MEMORY:-16g}" \
        -v "$ROOT":/src:ro -p "127.0.0.1:${PORT}:3000" \
        -e HOST=127.0.0.1 -e PORT=8000 -e CLIENT_PORT=3000 -e NODE_OPTIONS=--dns-result-order=ipv4first \
        -e LEAN_IDLE_MINUTES=60 -e NTGAME_CPUSET="$CPUSET" -e NTGAME_JOBS="$CPUS" \
        "$IMAGE" sleep infinity >/dev/null
    fi
    sync_src; echo "dev container $NAME up" ;;
  sync) sync_src ;;
  build) sync_src; run_in lake build "$@" ;;
  lean) sync_src; f="${1:?file}"; shift; run_in lake env lean "$f" "$@" ;;
  sh) if [ $# -eq 0 ]; then docker exec -it -w "$GAME" "$NAME" bash; else docker exec -w "$GAME" "$NAME" "$@"; fi ;;
  serve)
    docker exec -d -w /workspaces/leangame "$NAME" bash -c 'nice -n 19 npm start > /tmp/serve.log 2>&1'
    for i in $(seq 1 90); do curl -sf -m 2 "http://127.0.0.1:${PORT}/api/data/local/lean-number-theory-game/game" -o /dev/null && { echo "serving http://127.0.0.1:${PORT}/g/local/lean-number-theory-game"; exit 0; }; sleep 1; done
    docker exec "$NAME" tail -40 /tmp/serve.log; echo "host did not come up"; exit 1 ;;
  stop-serve) # bracketed patterns so that pkill does not match (and kill) its own shell
    docker exec "$NAME" bash -c 'pkill -f "[c]oncurrently" ; pkill -f "[t]sx watch" ; pkill -f "[v]ite" ; pkill -f "[l]ake serve" ; pkill -x lean ; true' || true ;;
  down) docker rm -f "$NAME" >/dev/null 2>&1 || true; echo "removed $NAME" ;;
  *) sed -n '2,13p' "$0"; exit 1 ;;
esac
