#!/usr/bin/env bash
# ./verify.sh — the one-command release gate, run against an immutable candidate image.
#   ./verify.sh <tag>              verify an existing candidate (built by scripts/release.sh build)
#   ./verify.sh --build <label>    build the candidate from git HEAD first, then verify it
# Gates (design §acceptance): pins, axioms, contracts/edge cases, live API + strict fixture
# replay + fresh-profile browser packet + restart (scripts/ea-test.sh, isolated instance on
# 127.0.0.1:3003), content/DAG against policy/levels.json. Writes build/verify-report.md and
# exits 0 only when every gate passed. Promotion (release/CURRENT) stays a separate step.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"; cd "$ROOT"
OUT="$ROOT/build"; mkdir -p "$OUT"; REPORT="$OUT/verify-report.md"
failed=0; declare -a lines
gate() { local name="$1"; shift; local log="$OUT/gate-${name}.log"
  printf '== gate %s: %s\n' "$name" "$*" >&2
  if "$@" >"$log" 2>&1; then lines+=("| $name | PASS | $(basename "$log") |"); echo "   PASS" >&2
  else failed=1; lines+=("| $name | FAIL | $(basename "$log") |"); echo "   FAIL (see $log)" >&2; tail -15 "$log" >&2; fi; }
if [ "${1:-}" = "--build" ]; then
  label="${2:?label}"; gate build scripts/release.sh build "$label"
  TAG="ntgame:ea-$(date -u +%F)-$label"
else
  TAG="${1:-$(grep '^tag=' release/CURRENT 2>/dev/null | cut -d= -f2-)}"
fi
[ -n "$TAG" ] || { echo "usage: ./verify.sh <tag> | --build <label>"; exit 2; }
DIR="build/release/${TAG#ntgame:}"
export NTGAME_IMAGE="$TAG"
gate pins        env NTGAME_LOCK_OUT="$DIR/versions.lock" scripts/check-pins.sh
gate axioms      scripts/check-axioms.sh
gate contracts   scripts/check-contracts.sh
gate ea-test     scripts/ea-test.sh "$TAG"
gate content     scripts/release.sh verify "$TAG"
{
  echo "# verify.sh report — $(date -u +%FT%TZ)"; echo
  echo "image: $TAG ($(docker image inspect "$TAG" --format '{{.Id}}' 2>/dev/null || echo missing))  git: $(git rev-parse --short HEAD)$(git diff --quiet 2>/dev/null || echo ' (dirty)')"; echo
  echo "| gate | result | log |"; echo "|---|---|---|"; printf '%s\n' "${lines[@]}"; echo
  if [ "$failed" = 0 ]; then echo "**ALL GATES PASSED** (promote with: scripts/release.sh promote $TAG)"; else echo "**SOME GATES FAILED**"; fi
} > "$REPORT"
cat "$REPORT"; exit "$failed"
