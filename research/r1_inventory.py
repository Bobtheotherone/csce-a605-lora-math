"""R1: list every entry of sections 11-14 of theorem_verification.json with status, Lean names and limitations.
Run from lab/: python research/r1_inventory.py -> research/r1_inventory.json (and a compact print)."""
import json, os, re
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
d = json.load(open(os.path.join(root, "theorem_verification.json"), encoding="utf-8"))
rows = []
for e in d["entries"]:
    m = re.match(r"bp:[A-Z]+(\d+)\.", e["id"])
    if not m or int(m.group(1)) not in (11, 12, 13, 14):
        continue
    vm = e.get("verification_method", {})
    rows.append({"id": e["id"][3:], "kind": e["kind"], "status": e["status"], "lean": vm.get("lean", []),
                 "scripts": vm.get("scripts", []), "limits": e.get("remaining_limitations", "")})
json.dump(rows, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r1_inventory.json"), "w", encoding="utf-8"), indent=1)
for r in rows:
    print(f'{r["id"]:7s} {r["kind"][:5]:5s} {r["status"]:10s} lean={len(r["lean"])} | {r["limits"][:150]}')
