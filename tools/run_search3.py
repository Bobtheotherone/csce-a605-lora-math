"""Evaluate a phase-3 discovery system on the FREE search split (work: W-search, utility: U-search).

    python -m tools.run_search3 <spec.json> [--max-clusters N] [--k 16] [--tag name]

--max-clusters N keeps the first N clusters of each class in a fixed hash order (quick bursts); the utility set is
always the full U-search.  Writes runs3/<spec id>/search[-tag]/ (summary, certified records, provenance) and prints
the summary with timings.  Nothing here touches gated, fresh or sealed data."""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import run3  # noqa: E402
from protected.phase3.tasks3 import load_held3  # noqa: E402


def subset(tasks, max_clusters):
    if not max_clusters:
        return tasks
    keep = {}
    for c in sorted({t["class"] for t in tasks}):
        cl = sorted({t["cluster"] for t in tasks if t["class"] == c}, key=lambda s: hashlib.sha256(s.encode()).hexdigest())
        keep.update({x: True for x in cl[:max_clusters]})
    return [t for t in tasks if t["cluster"] in keep]


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("spec")
    ap.add_argument("--max-clusters", type=int, default=0)
    ap.add_argument("--k", type=int, default=run3.K_SLOTS)
    ap.add_argument("--tag", default="")
    a = ap.parse_args(argv)
    spec = json.loads(Path(a.spec).read_text(encoding="utf-8-sig"))
    work = subset(load_held3("W-search"), a.max_clusters)
    util = load_held3("U-search")
    out = LAB / "runs3" / spec["id"] / ("search" + (f"-{a.tag}" if a.tag else ""))
    out.mkdir(parents=True, exist_ok=True)
    (out / "spec.json").write_text(json.dumps(spec, indent=1))
    t0 = time.time()
    res = run3.run_system(spec, work, util, out, k=a.k)
    s = res["summary"]
    s["seconds"] = round(time.time() - t0, 1)
    s["n_work_tasks"] = len(work)
    s["n_work_clusters"] = len({t["cluster"] for t in work})
    (out / f"summary_{spec['id']}.json").write_text(json.dumps(s, indent=1))
    print(json.dumps({k: v for k, v in s.items() if k != "discoveries"}, indent=1))
    print("discoveries:", s["discoveries"][:20])
    return 0


if __name__ == "__main__":
    sys.exit(main())
