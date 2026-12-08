#!/usr/bin/env bash
# Full check of SVaiterLib: build, forbidden tokens, assumed-results registry, axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
fail() { echo "FAIL: $*"; exit 1; }

echo "== build =="
lake build 2>&1 | grep -E "error|Build completed" || true
lake build >/dev/null 2>&1 || fail "build"

echo "== forbidden tokens =="
pat='\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*(private\s+|protected\s+)?(axiom|unsafe)\b|set_option\s+debug\.'
skip='`[^`]*(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)|^[^:]+:[0-9]+:\s*(--|/-|\*)'
if grep -rnE "$pat" SVaiterLib SVaiterLib.lean | grep -vE "$skip" | grep -q .; then
  grep -rnE "$pat" SVaiterLib SVaiterLib.lean | grep -vE "$skip"; fail "forbidden token"
fi
echo "none"

echo "== registry assumed.yaml <-> Lean =="
list="$(lake exe assumed --list --import SVaiterLib)"
python3 - "$list" <<'PY'
import json, re, sys
lean = json.loads(sys.argv[1])
text = open("assumed.yaml").read()
entries = re.split(r"\n  - ", "\n" + text.split("\nassumed:", 1)[1])[1:]
reg = {}
for e in entries:
    get = lambda k: (re.search(rf"^\s*{k}:\s*(\S+)", e, re.M) or [None, None])[1]
    reg[get("class")] = {"status": get("status"), "proof_module": get("proof_module"), "module": get("module")}
errs = []
for c in sorted(set(lean) - set(reg)): errs.append(f"class {c} missing from assumed.yaml")
for c in sorted(set(reg) - set(lean)): errs.append(f"registry entry {c} has no Lean class")
for c in sorted(set(lean) & set(reg)):
    r, l = reg[c], lean[c]
    if r["module"] != l["module"]: errs.append(f"{c}: module {r['module']} != {l['module']}")
    if not l["doc"].startswith("**ASSUMED RESULT — a hypothesis, not a theorem.**"):
        errs.append(f"{c}: docstring must start with the ASSUMED RESULT marker")
    inst = [i["name"] for i in l["instances"]]
    for i in l["instances"]:
        if not i["module"].startswith("SVaiterLib.Assumed.Proofs."):
            errs.append(f"{c}: instance {i['name']} declared in {i['module']}, outside SVaiterLib.Assumed.Proofs")
    if r["status"] == "proved" and not inst: errs.append(f"{c}: status proved but no instance")
    if r["status"] == "open" and inst: errs.append(f"{c}: status open but instance {inst}")
print("\n".join(errs) or f"ok: {len(lean)} assumed results, registry consistent")
sys.exit(1 if errs else 0)
PY

echo "== axioms of the proofs of assumed results =="
insts="$(python3 -c 'import json,sys; print(" ".join(i["name"] for v in json.loads(sys.argv[1]).values() for i in v["instances"]))' "$list")"
lake exe assumed --import SVaiterLib $insts | python3 -c '
import json, sys
ok = {"propext", "Classical.choice", "Quot.sound"}
bad = {d: r["axioms"] for d, r in json.load(sys.stdin).items() if not set(r["axioms"]) <= ok}
print("\n".join(f"{d}: {a}" for d, a in bad.items()) or "ok: propext, Classical.choice, Quot.sound only")
sys.exit(1 if bad else 0)'
echo "OK"
