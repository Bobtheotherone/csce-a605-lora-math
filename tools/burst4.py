"""One phase-4 burst on the FREE search split: a system spec on W-search work tasks (all clusters of the classes given,
first N clusters of the others in hash order) with the T-search target pools; (i)-(iv) + (v4) by the frozen
protected.phase4 pipeline; record appended to state.json["phase4"]["bursts"]; one-screen summary.

    python -m tools.burst4 <spec.json> --direction "<idea family>" --hypothesis "<one line>"
        [--clusters LOOP=0,QND=0,AFF=10]   (0 = all clusters of that class)   [--shadow]

Search-split metrics are descriptive, never acceptance (acceptance: gate4 -> confirm4).  --shadow additionally
certifies and evaluates the NON-reserved parsed laws (descriptive only: never discoveries; it measures the system's
rate of useful laws without the reserved-half coin flip)."""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3.pipeline3 import certify_all  # noqa: E402
from protected.phase3.run3 import checker  # noqa: E402
from protected.phase3.tasks3 import load_held3  # noqa: E402
from protected.phase4 import run4  # noqa: E402
from protected.phase4.pipeline4 import evaluate_v4  # noqa: E402
from protected.phase4.targets4 import CLASSES4, load_targets, reserved  # noqa: E402

DEFAULT_CLUSTERS = "LOOP=0,QND=0,AFF=10"


def pick(tasks, spec_str):
    lim = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in spec_str.split(",") if kv}
    keep = set()
    for c in sorted({t["class"] for t in tasks}):
        cl = sorted({t["cluster"] for t in tasks if t["class"] == c}, key=lambda s: hashlib.sha256(s.encode()).hexdigest())
        n = lim.get(c, 0)
        keep |= set(cl if n == 0 else cl[:n])
    return [t for t in tasks if t["cluster"] in keep]


def shadow(out_dir, spec_id, work, targets, k):
    """descriptive: non-reserved parsed laws through (ii)-(iv) and (v4) (separate m)."""
    hv = [json.loads(l) for l in (out_dir / f"provenance_{spec_id}.jsonl").read_text(encoding="utf-8").splitlines()]
    from protected.phase3 import laws3 as L
    cls = {t["id"]: t["class"] for t in work}
    clu = {t["id"]: t["cluster"] for t in work}
    recs = []
    for p in hv:
        law = L.parse_canonical(p.get("text", ""))
        key = None if law is None else L.show(law)
        if key is not None and not reserved(key):
            recs.append({**p, "class": cls[p["task_id"]], "cluster": clu[p["task_id"]], "key": key})
    ck = checker()
    cert = certify_all(recs, ck)
    slots = collections.Counter()
    for t in work:
        slots[t["class"]] += k
    cert = evaluate_v4(cert, targets, dict(slots), ck, "T-search")
    useful = sorted(((c, key, r["useful4"]["explained"], round(r["useful4"]["lcb"], 4))
                     for (c, key), r in cert.items() if r.get("useful4", {}).get("useful")), key=lambda x: -x[2])
    return {"certified": sum(1 for r in cert.values() if r["status"] == "certified"), "useful": useful}


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("spec")
    ap.add_argument("--direction", required=True)
    ap.add_argument("--hypothesis", required=True)
    ap.add_argument("--clusters", default=DEFAULT_CLUSTERS)
    ap.add_argument("--shadow", action="store_true")
    a = ap.parse_args(argv)
    spec = json.loads(Path(a.spec).read_text(encoding="utf-8-sig"))
    work = pick(load_held3("W-search"), a.clusters)
    targets = {c: load_targets(c, "T-search") for c in CLASSES4}
    start = time.strftime("%Y-%m-%d %H:%M")
    out = LAB / "runs4" / spec["id"] / f"burst-{time.strftime('%H%M')}"
    out.mkdir(parents=True, exist_ok=True)
    (out / "spec.json").write_text(json.dumps(spec, indent=1))
    t0 = time.time()
    res = run4.run_system4(spec, work, targets, out, "T-search")
    secs = round(time.time() - t0, 1)
    s, cert = res["summary"], res["certified"]
    by = collections.Counter(c for (c, _), r in cert.items() if r["status"] == "certified")
    disc = sorted(((c, key, r["useful4"]["explained"], round(r["useful4"]["lcb"], 4), len(r["finders"]),
                    len({t["cluster"] for t in work if t["id"] in set(r["finders"])}))
                   for (c, key), r in cert.items() if r.get("useful4", {}).get("useful")), key=lambda x: -x[2])
    rec = {"time": start, "spec": spec["id"], "direction": a.direction, "hypothesis": a.hypothesis,
           "clusters": a.clusters, "work_tasks": len(work),
           "work_by_class": dict(collections.Counter(t["class"] for t in work)), "proposals": s["proposals"],
           "parse_rate": round(s["parsed"] / max(1, s["proposals"]), 3),
           "reserved_parsed": s["reserved_parsed"], "Y": s["yield"], "Y_iv": s["certified_i_iv"],
           "Y_iv_by_class": dict(by), "status_counts": s["status_counts"],
           "discoveries": [{"class": c, "law": k, "explained": e, "lcb": l, "finders": f, "finder_clusters": fc}
                           for c, k, e, l, f, fc in disc],
           "best": s["best"][:5], "seconds": secs, "out": str(out.relative_to(LAB))}
    if a.shadow:
        t1 = time.time()
        rec["shadow"] = shadow(out, spec["id"], work, targets, run4.K_SLOTS4)
        rec["shadow"]["seconds"] = round(time.time() - t1, 1)
    st = json.loads((LAB / "state.json").read_text(encoding="utf-8"))
    rec["burst"] = len(st["phase4"]["bursts"]) + 1
    st["phase4"]["bursts"].append(rec)
    (LAB / "state.json").write_text(json.dumps(st, indent=4), encoding="utf-8")
    print(json.dumps(rec, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
