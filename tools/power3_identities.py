"""Power analysis, identity channel (FREE U-search; analysis only): for every R3-violator pair (H, Q) with both sides
equations (Q's consequent when Q is an implication, H's consequent/antecedent when H is one), every alignment of the
two equations (orientations x variable renamings of Q onto H's variables) in which they differ at exactly ONE
subterm position p, the bridging identity  H|p = Q|p  (the most specific EQ rule that rewrites H into Q there).
Certify (ii)-(iv) in the class and measure single-law utility (minimum cost D = 2, alpha 0.05) and the rule-set gain
of all certified bridges.  Writes runs3/analysis/power_identities_usearch.json."""
from __future__ import annotations

import collections
import itertools
import json
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3 import rules3 as R  # noqa: E402
from protected.phase3.run3 import checker  # noqa: E402
from protected.phase3.tasks3 import load_held3, pool_keys  # noqa: E402


def vars_of(t):
    return {t[1]} if t[0] == "v" else vars_of(t[1]) | vars_of(t[2])


def ren(t, m):
    return ("v", m[t[1]]) if t[0] == "v" else ("*", ren(t[1], m), ren(t[2], m))


def diffs(a, b, path=()):
    """positions where trees a and b differ, minimal (stop descending at the first difference)."""
    if a == b:
        return []
    if a[0] == "*" and b[0] == "*":
        return diffs(a[1], b[1], path + (1,)) + diffs(a[2], b[2], path + (2,))
    return [(path, a, b)]


def bridges(h, q):
    """identities s = t bridging equation h into equation q by one rewrite (all alignments)."""
    out = set()
    hv = sorted(vars_of(h[0]) | vars_of(h[1]))
    qv = sorted(vars_of(q[0]) | vars_of(q[1]))
    pool_ = hv + [10 + i for i in range(len(qv))]
    for img in itertools.permutations(pool_, len(qv)):
        m = dict(zip(qv, img))
        q2 = (ren(q[0], m), ren(q[1], m))
        for hh in (h, (h[1], h[0])):
            d = diffs(hh[0], q2[0]) + [((9,) + p, x, y) for p, x, y in diffs(hh[1], q2[1])]
            if len(d) == 1:
                _, x, y = d[0]
                law = ("EQ", (x, y))
                vs = sorted(vars_of(x) | vars_of(y))
                if len(vs) > 4:
                    continue
                mm = {v: i for i, v in enumerate(vs)}
                c = L.canonical(("EQ", (ren(x, mm), ren(y, mm))))
                if c is not None:
                    out.add(L.show(c))
    return out


def main():
    t0 = time.time()
    U = load_held3("U-search")
    ck = checker()
    pk = pool_keys()
    cands = collections.defaultdict(set)
    for t in U:
        _, Q, menu, imp = R._prep(t)
        qe = [Q[1]] if Q[0] == "EQ" else [Q[2]]
        for j, H in enumerate(menu):
            if not imp[j]:
                continue
            he = [H[1]] if H[0] == "EQ" else [H[1], H[2]]
            for h in he:
                for q in qe:
                    cands[t["class"]] |= bridges(h, q)
    out = {}
    for c, laws in sorted(cands.items()):
        st = collections.Counter()
        cert = []
        for s in sorted(laws):
            if s in pk:
                st["in_pool"] += 1
                continue
            r = ck.certify(L.parse_canonical(s), c)
            st[r["status"]] += 1
            if r["status"] == "certified":
                cert.append(s)
        tasks = [t for t in U if t["class"] == c]
        ch, use = [], 0
        for s in cert:
            u = R.utility(tasks, {c: [L.parse_canonical(s)]}, alpha=0.05, cost=2.0)
            ch.append(u["tasks_changed"])
            use += u["value_lcb"] > 0
        rs = R.utility(tasks, {c: [L.parse_canonical(s) for s in cert]}, alpha=0.05) if cert else None
        out[c] = {"bridges": len(laws), "status": dict(st), "certified": len(cert), "useful_alpha05_D2": int(use),
                  "max_tasks_changed": max(ch) if ch else 0,
                  "ruleset_gain": None if rs is None else round(rs["gain"], 5), "examples": cert[:8]}
        print(c, json.dumps(out[c]), flush=True)
    p = LAB / "runs3" / "analysis" / "power_identities_usearch.json"
    p.write_text(json.dumps(out, indent=1))
    print("seconds", round(time.time() - t0, 1))


if __name__ == "__main__":
    main()
