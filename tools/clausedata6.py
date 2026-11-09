"""Phase 6: certified clause programs for NON-open laws (training data for the clause-program LoRA).
Sources: the dev pools' train split (generated laws, never open or calibration) and the 10 Table-20.1 laws.
For each law: masks with at most 3 premises of the law and of its dual are checked (max_branches 800, premise depth 1:
cheaper and still sound); every certified program is kept.  One fresh process per law, 60 s wall-clock cap
(10:25: the first run's pooled workers stalled in the long tail).
python -m tools.clausedata6 --out runs6/sft/clause_rows.json
"""
import argparse
import json
import multiprocessing as mp
import queue
import time
from itertools import combinations
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, dual, show_law, class_key
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D


def job(item, q):
    src, law_text = item
    L0 = parse_law(law_text)
    rows = []
    for name, L in (("law", L0), ("dual", dual(L0))):
        if not D.x_ok(L):
            continue
        n = len(C.internal_nodes(L[1])) - 1
        for size in range(0, min(3, n) + 1):
            for m in combinations(range(n), size):
                c = C.mask_clause(L, set(m))
                ok, _ = C.check_law(L, [c], max_branches=800, depth=1)
                if ok:
                    rows.append({"src": src, "law": show_law(L), "program": D.show_program([c], D.nvars(L)),
                                 "orientation": name})
    q.put((law_text, rows))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--procs", type=int, default=12)
    ap.add_argument("--timeout", type=float, default=60)
    a = ap.parse_args()
    items = []
    for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json"):
        for r in json.loads(Path(p).read_text())["laws"]:
            if r["split"] == "train" and r["status"] in ("HARD", "MODEL"):
                items.append((f"{Path(p).stem}:train", r["law"]))
    items += [("table20.1", s) for s in record5.KNOWN_AUSTIN_10.values()]
    bad = {class_key(parse_law(s)) for k, s in record5.all_order5_listed().items()
           if k not in record5.KNOWN_AUSTIN_10}
    items = [it for it in items if class_key(parse_law(it[1])) not in bad]
    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    pending, running, rows, done, timeouts = list(items), {}, [], 0, 0
    t0 = time.time()
    while pending or running:
        while pending and len(running) < a.procs:
            it = pending.pop(0)
            pr = ctx.Process(target=job, args=(it, q), daemon=True)
            pr.start()
            running[it[1]] = (pr, time.time())
        try:
            while True:
                law_text, rs = q.get(timeout=0.5)
                rows += rs
                done += 1
                if law_text in running:
                    running[law_text][0].join(timeout=5)
                    del running[law_text]
        except queue.Empty:
            pass
        now = time.time()
        for k, (pr, ts) in list(running.items()):
            if now - ts > a.timeout:
                pr.terminate()
                pr.join(timeout=5)
                del running[k]
                timeouts += 1
            elif not pr.is_alive():
                pr.join(timeout=1)
                del running[k]
    laws = {r["law"] for r in rows}
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps(rows, indent=1))
    print(json.dumps({"laws_tried": len(items), "laws_done": done, "timeouts": timeouts, "laws_certified": len(laws),
                      "rows": len(rows), "secs": round(time.time() - t0, 1)}))


if __name__ == "__main__":
    main()
