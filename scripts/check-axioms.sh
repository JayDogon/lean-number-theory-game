#!/usr/bin/env bash
# Gate 2: declaration-level axiom audit. For every level statement of every world the game
# imports, and every theorem of the built Lib/Rewards modules, list the transitive axioms and
# fail unless they are within {propext, Classical.choice, Quot.sound}. Runs inside the candidate
# image (NTGAME_IMAGE set: the image's own tree and build) or the dev container.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; cd "$ROOT"
NAME="${NTGAME_DEV_CONTAINER:-ntgame-dev}"; GAME=/workspaces/lean-number-theory-game
mkdir -p build
if [ -n "${NTGAME_IMAGE:-}" ]; then
  docker run --rm -i --entrypoint bash --cpuset-cpus "${NTGAME_CPUSET:-6-19}" --cpus 2 -e LEAN_NUM_THREADS=2 -w "$GAME" "$NTGAME_IMAGE" \
    -c 'cat > /tmp/axioms.sh; bash /tmp/axioms.sh "$0"' "$GAME" < scripts/in-image/axioms.sh > build/axioms.txt 2>&1 || { echo "axiom audit did not run:"; tail -20 build/axioms.txt; exit 1; }
else
  docker exec "$NAME" rsync -a --exclude '.lake' --exclude '.git' --exclude 'tests/browser/node_modules' --exclude 'tests/browser/out' /src/ "$GAME"/
  docker exec -w "$GAME" -e LEAN_NUM_THREADS=2 "$NAME" bash scripts/in-image/axioms.sh "$GAME" > build/axioms.txt 2>&1 || { echo "axiom audit did not run:"; tail -20 build/axioms.txt; exit 1; }
fi
head -1 build/axioms.txt
n_total=$(grep -c "AXIOMS " build/axioms.txt || true)
n_want=$(head -1 build/axioms.txt | awk '{print $3 + $5}')
echo "audited declarations: $n_total (expected $n_want)"
[ "$n_total" -eq "$n_want" ] && [ "$n_total" -gt 0 ] || { echo "FAIL: not every declaration was audited"; grep -i "missing\|error" build/axioms.txt | head; exit 1; }
bad=$(grep "AXIOMS " build/axioms.txt | grep -vE 'AXIOMS \S+: \[((propext|Classical\.choice|Quot\.sound)(, )?)*\]$' || true)
if [ -n "$bad" ]; then echo "FAIL: disallowed axioms:"; echo "$bad"; exit 1; fi
grep -q "sorryAx" build/axioms.txt && { echo "FAIL: sorryAx present"; exit 1; }
echo "AXIOMS OK: $n_total declarations use only propext/Classical.choice/Quot.sound (build/axioms.txt)"
