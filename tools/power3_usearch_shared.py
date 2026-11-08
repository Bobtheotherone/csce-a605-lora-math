"""Power analysis on FREE data (U-search): the most targeted possible single laws.  For every R3-violator pair
(H, Q) of U-search with H an identity, the pointwise law H -> Q (Q identity) or H -> consequent(Q) (Q implication);
certify (ii)-(iv) in the class; compute the single-law T9.3 utility with the minimum cost D = 2 at alpha = 0.05 and
at alpha / m.  Upper envelope for criterion (v); analysis only, never training data."""
import collections
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path.cwd()))
from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3 import rules3 as R  # noqa: E402
from protected.phase3.run3 import checker  # noqa: E402
from protected.phase3.tasks3 import load_held3, pool_keys  # noqa: E402

t0 = time.time()
U = load_held3("U-search")
ck = checker()
pk = pool_keys()
cands = collections.defaultdict(set)
for t in U:
    _, Q, menu, imp = R._prep(t)
    tgt = Q[1] if Q[0] == "EQ" else Q[2]
    for j, H in enumerate(menu):
        if imp[j] and H[0] == "EQ":
            law = L.canonical(("IMP", H[1], tgt))
            if law is not None and L.show(law) not in pk:
                cands[t["class"]].add(L.show(law))
out = {}
for c, laws in cands.items():
    st = collections.Counter()
    cert = []
    for s in sorted(laws):
        r = ck.certify(L.parse_canonical(s), c)
        st[r["status"]] += 1
        if r["status"] == "certified":
            cert.append(s)
    tasks = [t for t in U if t["class"] == c]
    m = max(1, len(cert))
    useful05, usefulm, changed = 0, 0, []
    for s in cert:
        u05 = R.utility(tasks, {c: [L.parse_canonical(s)]}, alpha=0.05, cost=2.0)
        um = R.utility(tasks, {c: [L.parse_canonical(s)]}, alpha=0.05 / m, cost=2.0)
        useful05 += u05["value_lcb"] > 0
        usefulm += um["value_lcb"] > 0
        changed.append(u05["tasks_changed"])
    rs = R.utility(tasks, {c: [L.parse_canonical(s) for s in cert]}, alpha=0.05) if cert else None
    out[c] = {"candidates": len(laws), "status": dict(st), "certified": len(cert), "useful_alpha05_D2": int(useful05),
              "useful_bonferroni_D2": int(usefulm), "max_tasks_changed": max(changed) if changed else 0,
              "ruleset_gain_all_certified": None if rs is None else round(rs["gain"], 4),
              "ruleset_lcb": None if rs is None else round(rs["lcb"], 4), "n_tasks": len(tasks)}
    print(c, json.dumps(out[c]), flush=True)
Path("runs3/analysis").mkdir(parents=True, exist_ok=True)
Path("runs3/analysis/power_single_usearch.json").write_text(json.dumps(out, indent=1))
print("seconds", round(time.time() - t0, 1))
