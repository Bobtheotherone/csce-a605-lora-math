"""Power analysis on FREE data (U-search), all variable correspondences: for every R3-violator pair (H, Q) with H an
identity, every pointwise law H -> Q' where Q' is the target equation (Q, or consequent(Q) for an implication Q)
with its variables mapped injectively into (variables of H) U (fresh variables), at most 4 variables in total.
Certify (ii)-(iv) in the class; for certified laws compute the single-law T9.3 utility (minimum cost D = 2) at
alpha = 0.05 and at alpha / m, and the rule-set gain of all certified laws.  Analysis only, never training data."""
import collections
import itertools
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path.cwd()))
from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3 import rules3 as R  # noqa: E402
from protected.phase3.run3 import checker  # noqa: E402
from protected.phase3.tasks3 import load_held3, pool_keys  # noqa: E402


def vars_of(t):
    return {t[1]} if t[0] == "v" else vars_of(t[1]) | vars_of(t[2])


def ren(t, m):
    return ("v", m[t[1]]) if t[0] == "v" else ("*", ren(t[1], m), ren(t[2], m))


t0 = time.time()
U = load_held3("U-search")
ck = checker()
pk = pool_keys()
cands = collections.defaultdict(set)
for t in U:
    _, Q, menu, imp = R._prep(t)
    tgt = Q[1] if Q[0] == "EQ" else Q[2]
    qv = sorted(vars_of(tgt[0]) | vars_of(tgt[1]))
    for j, H in enumerate(menu):
        if not (imp[j] and H[0] == "EQ"):
            continue
        hv = sorted(vars_of(H[1][0]) | vars_of(H[1][1]))
        pool_ = hv + [10 + i for i in range(len(qv))]
        for img in itertools.permutations(pool_, len(qv)):
            m = dict(zip(qv, img))
            law = L.canonical(L._rename_law(("IMP", H[1], (ren(tgt[0], m), ren(tgt[1], m))))) \
                if hasattr(L, "_rename_law") else None
            if law is None:
                raw = ("IMP", H[1], (ren(tgt[0], m), ren(tgt[1], m)))
                vs = sorted(set().union(*(vars_of(x) for e in raw[1:] for x in e)))
                if len(vs) > 4:
                    continue
                mm = {v: i for i, v in enumerate(vs)}
                law = L.canonical(("IMP", (ren(raw[1][0], mm), ren(raw[1][1], mm)), (ren(raw[2][0], mm), ren(raw[2][1], mm))))
            if law is not None and L.show(law) not in pk:
                cands[t["class"]].add(L.show(law))
out = {}
for c, laws in sorted(cands.items()):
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
              "ruleset_lcb": None if rs is None else round(rs["lcb"], 4), "n_tasks": len(tasks),
              "examples": cert[:8]}
    print(c, json.dumps(out[c]), flush=True)
Path("runs3/analysis").mkdir(parents=True, exist_ok=True)
Path("runs3/analysis/power_single_allmaps_usearch.json").write_text(json.dumps(out, indent=1))
print("seconds", round(time.time() - t0, 1))
