#!/usr/bin/env bash
# Immutable early-access releases (see release/README.md).
#   scripts/release.sh build <label>     build ntgame:ea-<date>-<label> from `git archive HEAD`
#                                        (never from the working tree; untracked files cannot ship)
#   scripts/release.sh record <tag>      (re)write build/release/<tag>/{versions.lock,levels.json} and
#                                        release/<tag>.lock from an existing candidate image (idempotent)
#   scripts/release.sh verify <tag>      check the image against policy/levels.json and the test
#                                        evidence written by scripts/ea-test.sh under build/release/<tag>/
#   scripts/release.sh promote <tag>     verify, then point release/CURRENT at <tag>
#                                        (players pick it up only with ./play.sh --upgrade)
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; cd "$ROOT"
cmd="${1:-}"; shift || true
rel_dir() { echo "build/release/${1#ntgame:}"; }
lock_of() { echo "release/${1#ntgame:}.lock"; }
field() { grep "^$2=" "$1" | head -1 | cut -d= -f2-; }

do_build() {
  local label="${1:?revision label, e.g. r1}"
  [ -z "$(git status --porcelain)" ] || { echo "tree is not clean (tracked or untracked changes); commit or remove them first: the release is built from git HEAD only"; git status --short; exit 1; }
  local sha date tag dir ctx image_id
  sha="$(git rev-parse HEAD)"; date="$(date -u +%F)"; tag="ntgame:ea-${date}-${label}"
  docker image inspect "$tag" >/dev/null 2>&1 && { echo "$tag already exists; releases are immutable, pick a new label"; exit 1; }
  dir="$(rel_dir "$tag")"; ctx="$dir/context"
  mkdir -p "$dir" release; rm -rf "$ctx"; mkdir -p "$ctx"
  git archive --format=tar "$sha" | tar -x -C "$ctx"
  echo "== building $tag from git $sha (context: git archive, $(find "$ctx" -type f | wc -l) files)"
  DOCKER_BUILDKIT=1 nice -n 19 docker build --progress=plain --target play -t "$tag" \
    --label "ntgame.git=$sha" --label "ntgame.release=$tag" \
    --build-arg CPUSET="${NTGAME_CPUSET:-6-19}" --build-arg JOBS="${NTGAME_CPUS:-4}" \
    -f "$ctx/docker/Dockerfile" "$ctx" > "$dir/build.log" 2>&1 || { tail -40 "$dir/build.log"; exit 1; }
  rm -rf "$ctx"
  do_record "$tag"
}

do_record() {
  local tag="${1:?tag}" dir image_id sha
  dir="$(rel_dir "$tag")"; mkdir -p "$dir" release
  image_id="$(docker image inspect "$tag" --format '{{.Id}}')"
  sha="$(docker image inspect "$tag" --format '{{index .Config.Labels "ntgame.git"}}')"
  echo "== pins"
  NTGAME_IMAGE="$tag" NTGAME_LOCK_OUT="$dir/versions.lock" scripts/check-pins.sh --write >/dev/null
  echo "== levels"
  docker run --rm -i --entrypoint python3 "$tag" - > "$dir/levels.json" <<'PY'
import json
G = "/workspaces/lean-number-theory-game/.lake/gamedata"
g = json.load(open(f"{G}/game.json"))
levels = []
for w, n in g["worldSize"].items():
    for i in range(1, n + 1):
        d = json.load(open(f"{G}/level__{w}__{i}.json"))
        levels.append({"world": w, "level": i, "id": d["statementName"], "title": d["title"]})
print(json.dumps({"title": g["title"], "worldSize": g["worldSize"], "edges": g["worlds"]["edges"], "levels": levels}, indent=1))
PY
  local n_levels worlds
  n_levels="$(python3 -I -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["levels"]))' "$dir/levels.json")"
  worlds="$(python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1]))["worldSize"]; print(",".join(f"{k}:{v}" for k,v in d.items()))' "$dir/levels.json")"
  { cat "$dir/versions.lock"; echo; echo "# release"; echo "tag=$tag"; echo "image_id=$image_id"; echo "git=$sha"
    echo "built=$(date -u +%FT%TZ)"; echo "levels=$n_levels"; echo "worlds=$worlds"; } > "$(lock_of "$tag")"
  echo "== candidate $tag ($image_id) built: $n_levels levels ($worlds); lock $(lock_of "$tag")"
  echo "   next: scripts/ea-test.sh $tag   then   scripts/release.sh promote $tag"
}

do_verify() {
  local tag="${1:?tag}" dir lock image_id
  dir="$(rel_dir "$tag")"; lock="$(lock_of "$tag")"
  [ -f "$lock" ] || { echo "FAIL: $lock missing (not built by scripts/release.sh build)"; exit 1; }
  image_id="$(docker image inspect "$tag" --format '{{.Id}}' 2>/dev/null || true)"
  [ -n "$image_id" ] || { echo "FAIL: image $tag not present"; exit 1; }
  [ "$image_id" = "$(field "$lock" image_id)" ] || { echo "FAIL: image ID changed since the lock was written ($image_id vs $(field "$lock" image_id))"; exit 1; }
  [ "$(docker image inspect "$tag" --format '{{index .Config.Labels "ntgame.git"}}')" = "$(field "$lock" git)" ] || { echo "FAIL: image git label differs from the lock"; exit 1; }
  python3 -I - "$dir/levels.json" policy/levels.json "$dir/replay-report.json" "$image_id" "$dir" <<'PY'
import json, sys, os
levels_f, policy_f, replay_f, image_id, d = sys.argv[1:]
img = json.load(open(levels_f)); pol = json.load(open(policy_f))
bad = []
pol_worlds = {w["id"]: w for w in pol["worlds"]}
pol_order = [w["id"] for w in pol["worlds"]]
img_worlds = set(img["worldSize"].keys())          # worldSize is a JSON object: compare as sets, never by key order
for w in sorted(img_worlds - set(pol_worlds)): bad.append(f"world {w} is not in policy/levels.json")
# releases are append-only: every released world must be in the policy and every parent of a
# released world (policy edges) must be released too; the first release must contain FirstSteps
for w in sorted(img_worlds):
    for e in pol["edges"]:
        if e[1] == w and e[0] not in img_worlds: bad.append(f"world {w} released without its parent {e[0]}")
if pol_order[0] not in img_worlds: bad.append(f"{pol_order[0]} missing")
for w in pol_order:
    if w not in img_worlds: continue
    got = [l["id"] for l in img["levels"] if l["world"] == w]
    want = pol_worlds[w]["levels"]
    if got != want: bad.append(f"{w}: level IDs {got} != policy {want}")
    if img["worldSize"][w] != len(want): bad.append(f"{w}: worldSize {img['worldSize'][w]} != {len(want)}")
want_n = sum(len(pol_worlds[w]["levels"]) for w in img_worlds if w in pol_worlds)
if len(img["levels"]) != want_n: bad.append(f"{len(img['levels'])} statement IDs, policy requires exactly {want_n} for these worlds")
if len({l["id"] for l in img["levels"]}) != len(img["levels"]): bad.append("duplicate statement IDs")
for l in img["levels"]:
    for f in pol.get("forbidden", []):
        if f in l["id"] or f in l["title"]: bad.append(f"forbidden name {f!r} in {l}")
want_edges = {tuple(e) for e in pol["edges"] if e[0] in img_worlds and e[1] in img_worlds}
if {tuple(e) for e in img["edges"]} != want_edges: bad.append(f"edges {img['edges']} != policy {sorted(want_edges)}")
if img["title"] != pol["title"]: bad.append(f"title {img['title']!r} != {pol['title']!r}")
n = len(img["levels"])
# test evidence from scripts/ea-test.sh against this exact image
if not os.path.exists(replay_f): bad.append("no replay report (run scripts/ea-test.sh)")
else:
    r = json.load(open(replay_f)); s = r["summary"]
    if r.get("image_id") != image_id: bad.append(f"replay report was made against {r.get('image_id')}, not {image_id}")
    if s["failures"] or s["levels_clean"] != n or s["levels"] != n:
        bad.append(f"replay not clean: {s['levels_clean']}/{s['levels']} of {n} levels, failures {s['failures'][:3]}")
for ev in ("smoke.ok", "browser.ok"):
    p = os.path.join(d, ev)
    if not os.path.exists(p): bad.append(f"missing {ev} (run scripts/ea-test.sh)")
    elif open(p).read().strip() != image_id: bad.append(f"{ev} belongs to another image")
if bad:
    print("VERIFY FAIL:"); [print(" -", b) for b in bad]; sys.exit(1)
print(f"VERIFY OK: {n} levels in {len(img_worlds)} worlds match policy/levels.json; replay, smoke and browser evidence are for {image_id}")
PY
}

do_promote() {
  local tag="${1:?tag}" lock
  do_verify "$tag"
  lock="$(lock_of "$tag")"
  { for k in tag image_id git built levels worlds; do echo "$k=$(field "$lock" "$k")"; done; } > release/CURRENT
  echo "== release/CURRENT now:"; cat release/CURRENT
  echo "== players: ./play.sh (new) or ./play.sh --upgrade (running an older release); URL http://127.0.0.1:3000/g/local/lean-number-theory-game"
}

case "$cmd" in
  build) do_build "$@" ;;
  record) do_record "$@" ;;
  verify) do_verify "$@" ;;
  promote) do_promote "$@" ;;
  *) sed -n 2,11p "$0"; exit 2 ;;
esac
