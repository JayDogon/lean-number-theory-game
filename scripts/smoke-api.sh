#!/usr/bin/env bash
# Gate 4: the real proof server through the pinned HTTP API (no regex matcher, no mock).
# Usage: scripts/smoke-api.sh [base-url]   (default http://127.0.0.1:3001, the dev/test port)
set -euo pipefail
BASE="${1:-http://127.0.0.1:3001}"
G="$BASE/api/data/local/lean-number-theory-game"
L="$BASE/api/lean"
py() { python3 -I -c "$@"; }
fail() { echo "FAIL: $*" >&2; exit 1; }
pass() { echo "ok: $*"; }

code=$(curl -s -o /tmp/ntgame-game.json -w '%{http_code}' "$G/game"); [ "$code" = 200 ] || fail "GET game -> $code"
py 'import json,sys; d=json.load(open("/tmp/ntgame-game.json")); assert d["title"]=="The prime atlas"; assert "FirstSteps" in d["worlds"]["nodes"]; print("ok: game.json title, worlds:", sorted(d["worlds"]["nodes"]), "edges:", d["worlds"]["edges"], "worldSize:", d["worldSize"])'
code=$(curl -s -o /tmp/ntgame-inv.json -w '%{http_code}' "$G/inventory"); [ "$code" = 200 ] || fail "GET inventory -> $code"
py 'import json; d=json.load(open("/tmp/ntgame-inv.json")); print("ok: inventory tactics", [t["name"] for t in d["tactics"]], "theorems", [t["name"] for t in d["theorems"]])'
code=$(curl -s -o /tmp/ntgame-l1.json -w '%{http_code}' "$G/level/FirstSteps/1"); [ "$code" = 200 ] || fail "GET level 1 -> $code"
py 'import json; d=json.load(open("/tmp/ntgame-l1.json")); assert d["statementName"]=="NTGame.firstReflection", d["statementName"]; print("ok: level 1 statement", d["statementName"], "| tactics:", [(t["name"],t["locked"],t["disabled"]) for t in d["tactics"]])'
code=$(curl -s -o /tmp/ntgame-l2.json -w '%{http_code}' "$G/level/FirstSteps/2"); [ "$code" = 200 ] || fail "GET level 2 -> $code"
py 'import json; d=json.load(open("/tmp/ntgame-l2.json")); assert [(t["name"],t["locked"]) for t in d["theorems"] if t["name"]=="NTGame.firstReflection"]==[("NTGame.firstReflection",False)]; print("ok: level 2 theorems:", [(t["name"],t["locked"],t["proven"]) for t in d["theorems"]])'
code=$(curl -s -o /dev/null -w '%{http_code}' "$G/level/FirstSteps/999"); [ "$code" = 404 ] || fail "missing level should be 404, got $code"; pass "missing level -> 404"

# instance lifecycle
res=$(curl -s -w '\n%{http_code}' -X POST "$L/start/local/lean-number-theory-game"); code=$(tail -1 <<<"$res"); body=$(head -1 <<<"$res")
[ "$code" = 201 ] || fail "start -> $code $body"
ID=$(py 'import json,sys; print(json.loads(sys.argv[1])["id"])' "$body"); pass "started instance $ID"
trap 'curl -s -X POST "$L/instances/$ID/stop" >/dev/null || true' EXIT
check() { curl -s -m 600 -X POST "$L/instances/$ID/check" -H 'Content-Type: application/json' -d "$1"; }

r=$(check '{"world":"FirstSteps","level":1,"difficulty":2,"inventory":[],"tactics":[]}')
py 'import json,sys; r=json.loads(sys.argv[1]); s=r["steps"]; assert r["completed"] is False and len(s)==1 and s[0]["tactic"]=="" and len(s[0]["goals"])==1 and s[0]["goals"][0]["type"]=="n = n", r; assert [h["names"] for h in s[0]["goals"][0]["hyps"]]==[["n"]], s[0]["goals"][0]["hyps"]; assert s[0]["goals"][0]["hints"], "no hint at start"; print("ok: blank input -> goal", repr(s[0]["goals"][0]["type"]), "hyps", [(h["names"],h["type"]) for h in s[0]["goals"][0]["hyps"]], "completed", r["completed"], "hint:", s[0]["goals"][0]["hints"][0]["text"][:60])' "$r"

r=$(check '{"world":"FirstSteps","level":1,"difficulty":2,"inventory":[],"tactics":["rfl"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); s=r["steps"]; assert r["completed"] is True and r["completedWithWarnings"] is True and len(s)==2 and s[1]["goals"]==[] and not any(d["severity"]<=2 for st in s for d in st["diagnostics"]), r; print("ok: rfl -> completed, final goals empty, no warnings")' "$r"

# blocked tactic: `exact` is not unlocked in level 1 (introduced in level 2)
r=$(check '{"world":"FirstSteps","level":1,"difficulty":2,"inventory":[],"tactics":["exact rfl"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); s=r["steps"]; errs=[d["message"] for st in s for d in st["diagnostics"] if d["severity"]==1]; assert r["completed"] is False and errs, r; print("ok: blocked tactic ->", errs[0][:80])' "$r"

# tactic never in the game
r=$(check '{"world":"FirstSteps","level":1,"difficulty":2,"inventory":[],"tactics":["simp"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); s=r["steps"]; errs=[d["message"] for st in s for d in st["diagnostics"] if d["severity"]==1]; assert r["completed"] is False and errs, r; print("ok: simp ->", errs[0][:80])' "$r"

# level 2: wrong name, then the valid retry
r=$(check '{"world":"FirstSteps","level":2,"difficulty":2,"inventory":[],"tactics":["exact n"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); s=r["steps"]; errs=[d["message"] for st in s for d in st["diagnostics"] if d["severity"]==1]; assert r["completed"] is False and errs and "nknown identifier" in errs[0], r; print("ok: wrong name ->", errs[0][:60], "| goals still shown at step 0:", s[0]["goals"][0]["type"])' "$r"
r=$(check '{"world":"FirstSteps","level":2,"difficulty":2,"inventory":[],"tactics":["exact h"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); assert r["completed"] is True and r["steps"][-1]["goals"]==[], r; print("ok: valid retry exact h -> completed")' "$r"

# level 3: `intro h` changes the display (hypothesis appears, goal shrinks) before solving;
# the level's own statement is rejected; an unfinished hole does not complete
r=$(check '{"world":"FirstSteps","level":3,"difficulty":2,"inventory":[],"tactics":["intro h"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); s=r["steps"]; g0=s[0]["goals"][0]; g1=s[1]["goals"][0]; assert r["completed"] is False and g0["type"]=="P → P" and g1["type"]=="P" and any(h["names"]==["h"] and h["type"]=="P" for h in g1["hyps"]), r; print("ok: level 3 intro h -> goal", repr(g0["type"]), "->", repr(g1["type"]), "with new hyp h : P")' "$r"
r=$(check '{"world":"FirstSteps","level":3,"difficulty":2,"inventory":[],"tactics":["intro h","exact h"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); assert r["completed"] is True and r["steps"][-1]["goals"]==[], r; print("ok: level 3 intro h; exact h -> completed")' "$r"
r=$(check '{"world":"FirstSteps","level":3,"difficulty":2,"inventory":[],"tactics":["exact openArrow P"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); errs=[d["message"] for st in r["steps"] for d in st["diagnostics"] if d["severity"]==1]; assert r["completed"] is False and errs, r; print("ok: own statement rejected ->", errs[0][:70])' "$r"
r=$(check '{"world":"FirstSteps","level":3,"difficulty":2,"inventory":[],"tactics":["exact ?_"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); assert r["completed"] is False, r; print("ok: hole does not complete")' "$r"
# level 6 (boss): witness pair, and `use` works; a locked later-world theorem card is refused
r=$(check '{"world":"FirstSteps","level":6,"difficulty":2,"inventory":[],"tactics":["exact ⟨k, h⟩"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); assert r["completed"] is True, r; print("ok: level 6 exact ⟨k, h⟩ -> completed")' "$r"
r=$(check '{"world":"FirstSteps","level":6,"difficulty":2,"inventory":[],"tactics":["use k"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); assert r["completed"] is True, r; print("ok: level 6 use k -> completed")' "$r"
r=$(check '{"world":"FirstSteps","level":6,"difficulty":2,"inventory":[],"tactics":["rw [h]","exact Nat.dvd_mul_right a k"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); errs=[d["message"] for st in r["steps"] for d in st["diagnostics"] if d["severity"]==1]; assert r["completed"] is False and any("Nat.dvd_mul_right" in e for e in errs), r; print("ok: library shortcut Nat.dvd_mul_right refused by name ->", [e for e in errs if "dvd_mul_right" in e][0][:80])' "$r"
r=$(check '{"world":"FirstSteps","level":6,"difficulty":0,"inventory":[],"tactics":["rw [h]","exact Nat.dvd_mul_right a k"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); errs=[d["message"] for st in r["steps"] for d in st["diagnostics"] if d["severity"]==1]; assert r["completed"] is True and not errs, r; print("ok: the same shortcut proves the level at difficulty 0 (so the refusal above is the inventory check, not an unknown name)")' "$r"

# stop, then the id is gone for keepalive
curl -s -X POST "$L/instances/$ID/stop" >/dev/null
for i in $(seq 1 30); do st=$(curl -s "$L/instances/$ID" | py 'import json,sys; print(json.load(sys.stdin)["status"])'); [ "$st" = exited ] && break; sleep 0.5; done
[ "$st" = exited ] || fail "instance did not exit"; pass "instance stopped (status exited)"
code=$(curl -s -o /dev/null -w '%{http_code}' -X POST "$L/instances/$ID/keepalive"); [ "$code" = 404 ] || fail "keepalive after stop -> $code"; pass "keepalive after stop -> 404"
# restart: a fresh instance checks again
res=$(curl -s -w '\n%{http_code}' -X POST "$L/start/local/lean-number-theory-game"); ID=$(head -1 <<<"$res" | py 'import json,sys; print(json.loads(sys.argv[1])["id"])' "$(head -1 <<<"$res")")
r=$(check '{"world":"FirstSteps","level":1,"difficulty":2,"inventory":[],"tactics":["rfl"]}')
py 'import json,sys; r=json.loads(sys.argv[1]); assert r["completed"] is True, r; print("ok: restarted instance completes rfl again")' "$r"
echo "SMOKE API: all checks passed"
