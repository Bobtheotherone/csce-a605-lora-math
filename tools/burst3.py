"""One phase-3 burst on the FREE search split: evaluate a system spec on the fixed burst subset (first 10 clusters of
each held-out class in hash order: AFF 10, QND 10, LOOP 8 -> 224 work tasks x k slots; utility on all of U-search),
append a record to state.json["phase3"]["bursts"] and print a one-screen summary.

    python -m tools.burst3 <spec.json> --direction "<idea family>" --hypothesis "<one line>" [--max-clusters 10]

Search-split metrics (descriptive, never acceptance): Y = (i)-(v) yield, Y_iv = number of (i)-(iv) records (by class),
rule-set gain (nats, P3 metric on U-search), parse rate, seconds.  Acceptance is only gate3 -> confirm3."""
from __future__ import annotations

import argparse
import collections
import json
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import run3  # noqa: E402
from protected.phase3.tasks3 import load_held3  # noqa: E402
from tools.run_search3 import subset  # noqa: E402


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("spec")
    ap.add_argument("--direction", required=True)
    ap.add_argument("--hypothesis", required=True)
    ap.add_argument("--max-clusters", type=int, default=10)
    a = ap.parse_args(argv)
    spec = json.loads(Path(a.spec).read_text(encoding="utf-8-sig"))
    work = subset(load_held3("W-search"), a.max_clusters)
    util = load_held3("U-search")
    start = time.strftime("%Y-%m-%d %H:%M")
    out = LAB / "runs3" / spec["id"] / f"burst-{time.strftime('%H%M')}"
    out.mkdir(parents=True, exist_ok=True)
    (out / "spec.json").write_text(json.dumps(spec, indent=1))
    t0 = time.time()
    res = run3.run_system(spec, work, util, out)
    secs = round(time.time() - t0, 1)
    s, cert = res["summary"], res["certified"]
    by = collections.Counter(c for (c, _), r in cert.items() if r["status"] == "certified")
    found_by = collections.Counter(c for (c, _), r in cert.items() if r["status"] == "certified"
                                   and not r.get("cross_domain"))
    ru = s.get("ruleset_utility") or {}
    rec = {"time": start, "spec": spec["id"], "direction": a.direction, "hypothesis": a.hypothesis,
           "work_tasks": len(work), "proposals": s["proposals"], "parse_rate": round(s["parsed"] / max(1, s["proposals"]), 3),
           "Y": s["yield"], "Y_iv": s["certified_i_iv"], "Y_iv_by_class": dict(by), "Y_iv_found_by_class": dict(found_by),
           "status_counts": s["status_counts"], "ruleset_gain": ru.get("gain"), "ruleset_tasks_changed": ru.get("tasks_changed"),
           "seconds": secs, "out": str(out.relative_to(LAB))}
    st = json.loads((LAB / "state.json").read_text(encoding="utf-8"))
    rec["burst"] = len(st["phase3"]["bursts"]) + 1
    st["phase3"]["bursts"].append(rec)
    (LAB / "state.json").write_text(json.dumps(st, indent=4), encoding="utf-8")
    print(json.dumps(rec, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
