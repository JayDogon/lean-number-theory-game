#!/usr/bin/env bash
# ./play.sh — run The prime atlas locally from the current release image.
#
#   ./play.sh              start (or resume) the game, wait until the proof server answers,
#                          print the URL (and open it unless --headless / NTGAME_NO_OPEN=1)
#   ./play.sh --headless   same, but only print the URL
#   ./play.sh --status     show whether the game is running and which release it is
#   ./play.sh --stop       stop the running game (progress stays in your browser)
#   ./play.sh --upgrade    switch to the release named in release/CURRENT if it is newer than
#                          the running one (explicit opt-in; shows what changes first)
#
# The image is the immutable release recorded in release/CURRENT (built by
# scripts/release.sh); this script never builds from the working tree. The game is
# published on http://127.0.0.1:3000 only. Progress lives in your browser under that origin
# (localStorage key `game_progress`); see README.md to export or reset it.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"
NAME="${NTGAME_CONTAINER:-ntgame-play}"
PORT="${NTGAME_PORT:-3000}"
URL="http://127.0.0.1:${PORT}/g/local/lean-number-theory-game"
CPUSET="${NTGAME_CPUSET:-6-19}"
CPUS="${NTGAME_CPUS:-4}"
MEM="${NTGAME_MEMORY:-12g}"
CURRENT="$ROOT/release/CURRENT"

log() { printf '[play] %s\n' "$*" >&2; }
die() { log "ERROR: $*"; exit 1; }

release_field() { grep "^$1=" "$CURRENT" | head -1 | cut -d= -f2-; }
TAG="${NTGAME_IMAGE:-}"
if [ -z "$TAG" ]; then
  [ -f "$CURRENT" ] || die "no release recorded in release/CURRENT (run scripts/release.sh <label> first)"
  TAG="$(release_field tag)"; IMAGE_ID="$(release_field image_id)"
else
  IMAGE_ID="$(docker image inspect "$TAG" --format '{{.Id}}' 2>/dev/null || true)"
fi

owned_container() { docker ps -a --filter "name=^${NAME}$" --filter "label=ntgame.launcher=play" --format '{{.ID}}' 2>/dev/null; }
running_container() { docker ps --filter "name=^${NAME}$" --format '{{.ID}}' 2>/dev/null; }
container_image() { docker inspect "$NAME" --format '{{.Image}}' 2>/dev/null || true; }
container_tag() { docker inspect "$NAME" --format '{{index .Config.Labels "ntgame.release"}}' 2>/dev/null || true; }

stop_game() {
  local id; id="$(owned_container)"
  if [ -n "$id" ]; then log "stopping $NAME ($(container_tag))"; docker stop "$id" >/dev/null; else log "no game container to stop"; fi
}

status_game() {
  local id; id="$(running_container)"
  if [ -n "$id" ]; then echo "running: $(container_tag) ($id) — $URL"; else
    if [ -n "$(owned_container)" ]; then echo "stopped: $(container_tag) (./play.sh resumes it)"; else echo "not running"; fi; fi
  echo "current release: $TAG"
}

port_in_use() { (exec 3<>"/dev/tcp/127.0.0.1/$PORT") 2>/dev/null; }

wait_ready() {
  local i
  for i in $(seq 1 120); do
    if curl -sf -m 3 "http://127.0.0.1:${PORT}/api/data/local/lean-number-theory-game/game" -o /dev/null; then return 0; fi
    if [ -z "$(running_container)" ]; then docker logs "$NAME" 2>&1 | tail -30 >&2; die "the game container exited during startup"; fi
    sleep 1
  done
  return 1
}

# A real proof check on a fresh Lean instance: the empty proof of World 1, level 1 must
# answer with a goal and `completed: false`. Then the probe instance is stopped.
probe_proof_server() {
  local api="http://127.0.0.1:${PORT}/api/lean" id res
  id="$(curl -sf -m 10 -X POST "$api/start/local/lean-number-theory-game" | python3 -c 'import sys,json;print(json.load(sys.stdin)["id"])')" || return 1
  res="$(curl -sf -m 600 -X POST "$api/instances/$id/check" -H 'Content-Type: application/json' \
    -d '{"world":"FirstSteps","level":1,"difficulty":2,"inventory":[],"tactics":[]}')" || { curl -sf -m 5 -X POST "$api/instances/$id/stop" >/dev/null || true; return 1; }
  curl -sf -m 5 -X POST "$api/instances/$id/stop" >/dev/null || true
  python3 -c 'import sys,json; r=json.loads(sys.argv[1]); assert r["completed"] is False and len(r["steps"])==1 and len(r["steps"][0]["goals"])==1, r; print("[play] proof server answered: initial goal", repr(r["steps"][0]["goals"][0]["type"]))' "$res" >&2
}

start_container() {
  docker image inspect "$TAG" >/dev/null 2>&1 || die "release image $TAG is not on this machine (scripts/release.sh builds it)"
  if [ -n "$IMAGE_ID" ] && [ "$(docker image inspect "$TAG" --format '{{.Id}}')" != "$IMAGE_ID" ]; then
    die "image $TAG does not have the recorded ID $IMAGE_ID (releases are immutable; refusing)"; fi
  log "starting $NAME from $TAG (cpuset $CPUSET, $CPUS cpus, $MEM memory), published on 127.0.0.1:$PORT only"
  docker run -d --name "$NAME" --label ntgame.launcher=play --label "ntgame.release=$TAG" \
    --cap-drop=ALL --security-opt=no-new-privileges:true \
    --cpuset-cpus "$CPUSET" --cpus "$CPUS" --memory "$MEM" --pids-limit 512 \
    -p "127.0.0.1:${PORT}:3000" "$TAG" >/dev/null
}

bring_up() {
  local headless="$1"
  if [ -n "$(running_container)" ]; then
    log "already running: $(container_tag) at $URL"; [ "$headless" = 1 ] || xdg-open "$URL" >/dev/null 2>&1 || true; exit 0
  fi
  if port_in_use; then die "port $PORT is in use by another process (not this game); not touching it. Set NTGAME_PORT only if you accept a new origin (progress is per origin)"; fi
  trap 'log "interrupted, stopping $NAME"; docker stop "$NAME" >/dev/null 2>&1 || true; exit 130' INT TERM
  if [ -n "$(owned_container)" ]; then
    log "resuming the existing game container ($(container_tag))"; docker start "$NAME" >/dev/null
  else
    start_container
  fi
  log "phase: starting the host (Vite + Node)…"
  wait_ready || { docker logs "$NAME" 2>&1 | tail -40 >&2; die "the host did not answer within 2 minutes (container left as is: ./play.sh --stop)"; }
  log "phase: probing the proof server with an empty proof (loads Mathlib once; up to a few minutes on a cold start)…"
  probe_proof_server || { docker logs "$NAME" 2>&1 | tail -40 >&2; die "the proof server did not answer a check"; }
  trap - INT TERM
  log "ready: $URL ($(container_tag))"
  echo "$URL"
  if [ "$headless" = 0 ]; then xdg-open "$URL" >/dev/null 2>&1 || log "open $URL in your browser"; fi
  log "stop with: ./play.sh --stop"
}

upgrade_game() {
  local have; have="$(container_tag)"
  if [ -z "$(owned_container)" ]; then log "nothing to upgrade; starting $TAG"; return 0; fi
  if [ "$have" = "$TAG" ]; then log "already on $TAG"; return 0; fi
  log "upgrade: $have -> $TAG"; log "release/CURRENT says: $(tr '\n' ' ' < "$CURRENT")"
  log "the game container is replaced; your browser keeps the saved progress (same origin and level IDs)"
  if [ -t 0 ]; then read -r -p "[play] proceed? [y/N] " ans; [ "$ans" = y ] || [ "$ans" = Y ] || die "upgrade cancelled"; fi
  docker rm -f "$NAME" >/dev/null
}

main() {
  local headless=0 upgrade=0
  for arg in "$@"; do
    case "$arg" in
      --headless) headless=1 ;;
      --stop) stop_game; exit 0 ;;
      --status) status_game; exit 0 ;;
      --upgrade) upgrade=1 ;;
      --build) die "play.sh no longer builds; use scripts/release.sh <label> and then ./play.sh --upgrade" ;;
      -h|--help) sed -n '2,15p' "$0"; exit 0 ;;
      *) die "unknown option $arg" ;;
    esac
  done
  [ "${NTGAME_NO_OPEN:-0}" = 1 ] && headless=1
  docker info >/dev/null 2>&1 || die "docker is not available (is the daemon running and are you in the docker group?)"
  if [ "$upgrade" = 1 ]; then upgrade_game; fi
  if [ -n "$(owned_container)" ] && [ "$(container_tag)" != "$TAG" ] && [ "$upgrade" = 0 ]; then
    log "note: the existing game is $(container_tag); release/CURRENT names $TAG. Resuming the existing one; run ./play.sh --upgrade to switch."
  fi
  bring_up "$headless"
}
main "$@"
