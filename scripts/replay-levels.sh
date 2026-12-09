#!/usr/bin/env bash
# Gate 3/4: replay every fixture through the real proof server.
#   scripts/replay-levels.sh [base-url] [World[/NN] ...]
# Every script is checked at difficulty 2 with `inventory: []`: the engine then allows exactly
# the items unlocked along the legal path to this level (its own NewTactic/NewTheorem plus
# what earlier levels of this world and of the worlds it depends on introduced; see
# GameServer/Runner.lean), i.e. the minimal *earned* inventory. Positives must complete with
# no error or warning; negatives must not complete (and must error when `expect` is "error");
# spoilers must be refused by name at difficulty 2 AND must complete at difficulty 0 (the
# unrestricted test-only mode), otherwise they are not meaningful spoilers and count as failures.
# `barriers` are scripts that must fail at BOTH difficulties because their tactic or lemma is
# not imported in this world (the design's "missing import is a valid barrier"); if one ever
# completes at difficulty 0 the import leaked and the entry must become a named spoiler.
# Writes $NTGAME_REPLAY_OUT (default build/replay-report.json) and prints per-level counts.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASE="${1:-http://127.0.0.1:3001}"; shift || true
OUT="${NTGAME_REPLAY_OUT:-$ROOT/build/replay-report.json}"
mkdir -p "$(dirname "$OUT")"
python3 -I - "$BASE" "$ROOT" "$OUT" "${NTGAME_IMAGE_ID:-}" "${NTGAME_REQUIRE_ADAPTER:-1}" "$@" <<'PY'
import json, sys, glob, urllib.request
base, root, out, image_id, require_adapter, *sel = sys.argv[1:]
require_adapter = require_adapter != "0"   # the strict-check adapter ships since r2: adapter spoilers count unless NTGAME_REQUIRE_ADAPTER=0
G = f"{base}/api/data/local/lean-number-theory-game"; L = f"{base}/api/lean"
def req(url, data=None):
    r = urllib.request.Request(url, data=json.dumps(data).encode() if data is not None else None,
                               headers={"Content-Type": "application/json"}, method="POST" if data is not None else "GET")
    with urllib.request.urlopen(r, timeout=900) as resp: return json.loads(resp.read())
files = sorted(glob.glob(f"{root}/tests/fixtures/*/[0-9][0-9].json"))
if sel:
    files = [f for f in files if any(s == f.split("/")[-2] or s == f"{f.split('/')[-2]}/{f.split('/')[-1][:2]}" for s in sel)]
game = req(f"{G}/game")
present = set(game["worldSize"].keys())
skipped = sorted({f.split("/")[-2] for f in files if f.split("/")[-2] not in present})
for w in skipped: print(f"SKIP {w}: world not in this game ({sorted(present)})")
files = [f for f in files if f.split("/")[-2] in present]
inst = json.loads(urllib.request.urlopen(urllib.request.Request(f"{L}/start/local/lean-number-theory-game", data=b"", method="POST"), timeout=120).read())
iid = inst["id"]
report = {"base": base, "image_id": image_id or None, "worlds": sorted(present), "skipped_worlds": skipped, "mode": "difficulty 2, inventory [] (minimal earned); spoilers re-run at difficulty 0", "levels": [], "summary": {}}
tot = {"positive": 0, "negative": 0, "spoilers": 0, "adapter": 0, "barriers": 0}; ok = {"positive": 0, "negative": 0, "spoilers": 0, "adapter": 0, "barriers": 0}; failures = []; gaps = []
def check(world, level, steps, difficulty=2):
    return req(f"{L}/instances/{iid}/check", {"world": world, "level": level, "difficulty": difficulty, "inventory": [], "tactics": steps})
def diags(r, sev):
    return [d["message"] for st in r["steps"] for d in st["diagnostics"] if d["severity"] <= sev]
try:
    for f in files:
        fx = json.load(open(f)); w, n = fx["world"], fx["level"]
        lvl = req(f"{G}/level/{w}/{n}")
        entry = {"world": w, "level": n, "statement": fx["statement"], "positive": [], "negative": [], "spoilers": [], "adapter": [], "barriers": []}
        if lvl["statementName"] != fx["statement"]:
            failures.append(f"{w}/{n}: statement {lvl['statementName']} != {fx['statement']}")
        for p in fx.get("positive", []):
            tot["positive"] += 1; r = check(w, n, p["steps"])
            good = r["completed"] is True and not diags(r, 2)
            ok["positive"] += good; entry["positive"].append({"name": p["name"], "ok": good})
            if not good: failures.append(f"{w}/{n} positive '{p['name']}': completed={r['completed']} diags={diags(r,2)[:2]}")
        for p in fx.get("negative", []):
            tot["negative"] += 1; r = check(w, n, p["steps"])
            good = r["completed"] is False and (p["expect"] != "error" or bool(diags(r, 1)))
            ok["negative"] += good; entry["negative"].append({"name": p["name"], "ok": good})
            if not good: failures.append(f"{w}/{n} negative '{p['name']}': completed={r['completed']} errors={diags(r,1)[:2]}")
        for p in fx.get("spoilers", []):
            tot["spoilers"] += 1; r = check(w, n, p["steps"]); errs = diags(r, 1)
            refused = r["completed"] is False and any(p["rejects"] in e for e in errs)
            r0 = check(w, n, p["steps"], difficulty=0)
            real = r0["completed"] is True and not diags(r0, 1)
            good = refused and real
            kind = "adapter" if p.get("engine") == "adapter" else "spoilers"
            if kind == "adapter": tot["spoilers"] -= 1; tot["adapter"] += 1
            ok[kind] += good; entry[kind].append({"name": p["name"], "ok": good, "refused": refused, "real_unrestricted": real, "errors": errs[:2]})
            msg = f"{w}/{n} {kind} spoiler '{p['name']}': refused={refused} real_unrestricted={real} errors={errs[:2] or diags(r0,1)[:2]}"
            if not good: (failures if (kind == "spoilers" or require_adapter) else gaps).append(msg)
        for p in fx.get("barriers", []):
            tot["barriers"] += 1; r = check(w, n, p["steps"]); r0 = check(w, n, p["steps"], difficulty=0)
            good = r["completed"] is False and r0["completed"] is False
            ok["barriers"] += good; entry["barriers"].append({"name": p["name"], "ok": good, "errors": (diags(r, 1) or diags(r0, 1))[:2]})
            if not good: failures.append(f"{w}/{n} barrier '{p['name']}' no longer holds: completed d2={r['completed']} d0={r0['completed']} (make it a named spoiler)")
        print(f"{w}/{n:02d} {fx['statement']}: " + ", ".join(f"{k} {sum(e['ok'] for e in entry[k])}/{len(entry[k])}" for k in ("positive", "negative", "spoilers", "adapter", "barriers") if entry[k] or k in ("positive", "negative", "spoilers")))
        report["levels"].append(entry)
finally:
    try: urllib.request.urlopen(urllib.request.Request(f"{L}/instances/{iid}/stop", data=b"", method="POST"), timeout=60)
    except Exception: pass
strict_kinds = ("positive", "negative", "spoilers", "barriers") + (("adapter",) if require_adapter else ())
levels_clean = sum(1 for e in report["levels"] if all(x["ok"] for k in strict_kinds for x in e[k]) and e["positive"])
report["summary"] = {"levels": len(report["levels"]), "levels_clean": levels_clean, **{k: [ok[k], tot[k]] for k in tot}, "require_adapter": require_adapter, "failures": failures, "known_gaps": gaps}
json.dump(report, open(out, "w"), indent=1)
print(f"REPLAY: {levels_clean}/{len(report['levels'])} levels clean; positives {ok['positive']}/{tot['positive']}, negatives {ok['negative']}/{tot['negative']}, spoilers {ok['spoilers']}/{tot['spoilers']} (each refused at difficulty 2 and real at difficulty 0), import barriers {ok['barriers']}/{tot['barriers']}")
print(f"ADAPTER-ONLY spoilers (dot-projection shortcuts the stock Runner cannot see): {ok['adapter']}/{tot['adapter']} refused" + ("" if require_adapter else " — not counted (NTGAME_REQUIRE_ADAPTER=0)"))
for x in gaps: print("KNOWN GAP:", x)
for x in failures: print("FAIL:", x)
sys.exit(0 if not failures and report["levels"] else 1)
PY
