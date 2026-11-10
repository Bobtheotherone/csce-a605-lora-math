"""Phase 7 validation, pre-freeze: COUNTS ONLY of the free pools (no prompts printed, no model, no outcomes).
Run from lab/:  python research/v7_counts.py  -> research/v7_counts.json"""
import collections, json, os
import numpy as np
from protected import data
from protected.data2 import load_repair2


def summ(ts):
    by = collections.defaultdict(list)
    for t in ts:
        by[(t["family"], t["fold"])].append(t)
    out = {}
    for (fam, fold), v in sorted(by.items()):
        K = [len(t["candidates"]) for t in v]
        nv = [len(t["valid"]) for t in v]
        out[f"{fam}|{fold}"] = {"tasks": len(v), "clusters": len({t["cluster"] for t in v}), "K_min": min(K), "K_max": max(K),
                               "K_med": float(np.median(K)), "V_med": float(np.median(nv)), "V_max": max(nv)}
    return out


out = {"p1_search": summ(data.load_repair("search")), "p1_t_search": summ(data.load_repair("t-search")),
       "p2_search": summ(load_repair2("search")), "p2_t_search": summ(load_repair2("t-search"))}
fd = data.load_fde("search")
c = collections.Counter((r["kind"], r["fold"]) for r in fd)
out["fde_search"] = {f"{k}|{f}": n for (k, f), n in sorted(c.items())}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "v7_counts.json"), "w"), indent=1)
for k, v in out.items():
    print(k)
    for kk, vv in v.items():
        print("  ", kk, vv)
