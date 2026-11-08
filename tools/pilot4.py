"""Phase-4 attainability pilot (PHASE4_PLAN §6, declared before running; FREE data only): criterion (v4) of every
certified phase-3 search-split law (the 73 records lifted to Lean in runs3/analysis/lean_ext_all_search.json) on the
free T-search target pool of its class, with the frozen engine; plus engine timing.  The pilot sets no threshold.

    python -m tools.pilot4            -> runs4/analysis/pilot4.json
"""
from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3.tasks3 import load_held3  # noqa: E402
from protected.phase4.targets4 import CLASSES4, load_targets  # noqa: E402
from protected.phase4.utility4 import ALPHA, lemma_utility  # noqa: E402
from protected.phase4.engine4 import derives  # noqa: E402

K4 = 64


def _base_chunk(args):
    kb, chunk = args
    return [derives(kb, L.parse_canonical(t)) for t in chunk]


def _util(args):
    key, kb, targets, base, alpha, cost = args
    t0 = time.time()
    u = lemma_utility(L.parse_canonical(key), kb, targets, base, alpha, cost)
    u["seconds"] = round(time.time() - t0, 2)
    return key, u


def main():
    from protected.phase3.run3 import checker
    ck = checker()
    src = json.loads((LAB / "runs3" / "analysis" / "lean_ext_all_search.json").read_text())
    recs = sorted(k for k in src if k != "_meta")
    by_class = {}
    for r in recs:
        c, key = r.split("||")
        by_class.setdefault(c, []).append(key)
    m = len(recs)
    work = load_held3("W-search")
    out = {"m": m, "alpha_each": ALPHA / m, "classes": {}, "records_by_class": {c: len(v) for c, v in by_class.items()}}
    for c in CLASSES4:
        keys = by_class.get(c, [])
        kb = list(ck.kb(c)[0])
        targets = load_targets(c, "T-search")
        t0 = time.time()
        chunks = [targets[i::16] for i in range(16)]
        with ProcessPoolExecutor(max_workers=12) as ex:
            parts = list(ex.map(_base_chunk, [(kb, ch) for ch in chunks]))
        base = [None] * len(targets)
        for i, part in enumerate(parts):
            for j, b in enumerate(part):
                base[i + 16 * j] = b
        tb = time.time() - t0
        nw = sum(1 for t in work if t["class"] == c)
        cost = K4 * nw / max(1, len(keys)) + 2.0
        t1 = time.time()
        with ProcessPoolExecutor(max_workers=12) as ex:
            res = dict(ex.map(_util, [(k, kb, targets, base, ALPHA / m, cost) for k in keys]))
        out["classes"][c] = {"n_targets": len(targets), "kb_size": len(kb), "baseline_derived": sum(base),
                             "baseline_seconds": round(tb, 1), "eval_seconds": round(time.time() - t1, 1),
                             "n_laws": len(keys), "cost_D": cost, "n_useful": sum(u["useful"] for u in res.values()),
                             "laws": res}
        print(f"{c}: N={len(targets)} KB={len(kb)} base-derived={sum(base)} ({tb:.1f}s); laws={len(keys)}; "
              f"useful={out['classes'][c]['n_useful']}; eval {time.time() - t1:.1f}s", flush=True)
        for k, u in sorted(res.items(), key=lambda x: -x[1]["explained"]):
            print(f"   {u['explained']:4d}/{u['n_targets']}  lcb={u['lcb']:.4f}  useful={u['useful']}  "
                  f"{u['seconds']:6.1f}s  {k}", flush=True)
    d = LAB / "runs4" / "analysis"
    d.mkdir(parents=True, exist_ok=True)
    (d / "pilot4.json").write_text(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
