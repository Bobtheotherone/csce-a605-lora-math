"""Phase 5 (post hoc, after K1): base rate of the serendipity channel on KNOWN laws.

Every certified hint structure recorded in runs5/{harvest,ladder,explore}/*.json is recomputed and checked against the
44 order-5 laws whose answer is public (ETP Table 20.1, the ALPS pair, Trace-Tree Table 7).  This touches no O-entry
and reads nothing from the sealed ledger; it estimates how often a structure built for one law happens to settle a
listed law -- the denominator for interpreting the O-ledger.
"""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law
from protected.phase5.rewrite5 import complete, Rewriter, ORDERS, RewriteLimit
from protected.phase5.accept5 import LIMITS


def known():
    d = {f"E{k}": parse_law(s) for k, s in record5.KNOWN_AUSTIN_10.items()}
    for k in record5.CALIBRATION_32 + record5.ALPS_RESOLVED:
        d[f"E{k}"] = parse_law(record5.CANDIDATE_96[k])
    return d


KNOWN = known()


def job(item):
    src, law_text, hint_text, order = item
    law = parse_law(law_text)
    eqs = [law] + ([parse_law(hint_text)] if hint_text else [])
    res = complete(eqs, order, **LIMITS)
    if res.status != "CONVERGENT":
        return src, law_text, hint_text, None
    rw = Rewriter(res.rules, res.eqs, ORDERS[order])
    hits = []
    for name, kl in KNOWN.items():
        try:
            if rw.nf(kl[0]) == rw.nf(kl[1]):
                hits.append(name)
        except (RewriteLimit, RecursionError):
            pass
    return src, law_text, hint_text, hits


def main():
    texts = {}
    items = []
    for p in Path("runs5/pools").glob("*.json"):
        for r in json.loads(p.read_text())["laws"]:
            texts[r["key"]] = r["law"]
            if r.get("status") == "MODEL" and r.get("info", {}).get("order"):
                items.append((f"pools/{p.stem}:base", r["law"], None, r["info"]["order"]))
    for folder in ("harvest", "ladder", "explore"):
        for f in sorted(Path(f"runs5/{folder}").glob("*.json")):
            if f.name == "k1.json":
                continue
            d = json.loads(f.read_text())
            for r in d["laws"]:
                for m in r["models"]:
                    items.append((f"{folder}/{f.stem}", texts.get(r["key"], r["key"]), m["hint"], m["order"]))
    with Pool(14) as p:
        out = p.map(job, items, chunksize=1)
    n_struct = sum(1 for o in out if o[3] is not None)
    hits = [o for o in out if o[3]]
    summary = {"structures": n_struct, "with_known_hit": len(hits),
               "hits": [{"src": s, "law": l, "hint": h, "known": k} for s, l, h, k in hits]}
    Path("runs5/analysis").mkdir(parents=True, exist_ok=True)
    Path("runs5/analysis/known5.json").write_text(json.dumps(summary, indent=1))
    print(json.dumps({k: v for k, v in summary.items() if k != "hits"}))
    for h in summary["hits"][:30]:
        print(h)


if __name__ == "__main__":
    main()
