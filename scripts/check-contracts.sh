#!/usr/bin/env bash
# Gate 2: the exported statement types (Test/Contracts.lean) and edge cases elaborate against
# the built tree: inside the candidate image when NTGAME_IMAGE is set, else the dev container.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; cd "$ROOT"
NAME="${NTGAME_DEV_CONTAINER:-ntgame-dev}"; GAME=/workspaces/lean-number-theory-game
mkdir -p build
run_lean() {
  if [ -n "${NTGAME_IMAGE:-}" ]; then
    docker run --rm -i --entrypoint bash --cpuset-cpus "${NTGAME_CPUSET:-6-19}" --cpus 2 -e LEAN_NUM_THREADS=2 -w "$GAME" "$NTGAME_IMAGE" \
      -c 'cat > /tmp/in.lean; nice -n 19 lake env lean /tmp/in.lean' < "$1"
  else
    docker exec "$NAME" rsync -a --exclude '.lake' --exclude '.git' --exclude 'tests/browser/node_modules' --exclude 'tests/browser/out' /src/ "$GAME"/
    docker exec -i -w "$GAME" -e LEAN_NUM_THREADS=2 "$NAME" bash -c 'cat > /tmp/in.lean; nice -n 19 lake env lean /tmp/in.lean' < "$1"
  fi
}
rc=0
present=""
if [ -n "${NTGAME_IMAGE:-}" ]; then
  present="$(docker run --rm --entrypoint python3 "$NTGAME_IMAGE" -c 'import json;print(" ".join(json.load(open("/workspaces/lean-number-theory-game/.lake/gamedata/game.json"))["worldSize"]))')"
fi
for f in Test/*.lean; do
  echo "== $f"
  if [ -n "$present" ]; then
    missing=""
    for w in $(grep -oE '^import Game\.Levels\.[A-Za-z]+' "$f" | sed 's/^import Game.Levels.//'); do
      case " $present " in *" $w "*) ;; *) missing="$missing $w" ;; esac
    done
    if [ -n "$missing" ]; then echo "   SKIP (imports worlds not in this image:$missing)"; continue; fi
  fi
  if run_lean "$f" > "build/$(basename "$f" .lean).log" 2>&1 && ! grep -qiE 'error|sorry|warning' "build/$(basename "$f" .lean).log"; then echo "   PASS"
  else echo "   FAIL"; tail -20 "build/$(basename "$f" .lean).log"; rc=1; fi
done
[ "$rc" = 0 ] && echo "CONTRACTS OK: $(ls Test/*.lean | wc -l) test modules elaborate with no error, warning or sorry"
exit $rc
