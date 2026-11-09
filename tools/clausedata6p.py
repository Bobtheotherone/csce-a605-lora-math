"""Phase 6: certified MULTI-CLAUSE programs (greedy patching) for non-open dev laws that no single mask certifies --
extra training rows for the clause-program LoRA (non-open laws only; firewall re-asserted at training).
python -m tools.clausedata6p --masks runs6/sft/clause_rows.json --out runs6/sft/clause_rows_patch.json
"""
import argparse
import json
import multiprocessing as mp
import queue
import time
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, dual, show_law, class_key
from protected.phase6 import clausedsl6 as D


def job(item, q):
    src, law_text = item
    L0 = parse_law(law_text)
    rows = []
    for name, L in (("law", L0), ("dual", dual(L0))):
        if not D.x_ok(L):
            continue
        for wp in (True, False):
            for c in D.masks(L):
                prog, _ = D.patch_program(L, [c], max_extra=2, with_premises=wp)
                if prog:
                    rows.append({"src": src, "law": show_law(L), "program": D.show_program(prog, D.nvars(L)),
                                 "orientation": name, "kind": "patch"})
                    if len(rows) >= 3:
                        q.put((law_text, rows))
                        return
    q.put((law_text, rows))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--masks", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--timeout", type=float, default=120)
    a = ap.parse_args()
    certified = {r["law"] for r in json.loads(Path(a.masks).read_text())}
    items = []
    for p in ("runs5/pools/dev_o6.json", "runs5/pools/dev_o7.json"):
        for r in json.loads(Path(p).read_text())["laws"]:
            if r["split"] == "train" and r["status"] in ("HARD", "MODEL"):
                L = parse_law(r["law"])
                if show_law(L) not in certified and show_law(dual(L)) not in certified:
                    items.append((f"{Path(p).stem}:train", r["law"]))
    bad = {class_key(parse_law(s)) for k, s in record5.all_order5_listed().items() if k not in record5.KNOWN_AUSTIN_10}
    items = [it for it in items if class_key(parse_law(it[1])) not in bad]
    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    pending, running, rows = list(items), {}, []
    t0 = time.time()
    while pending or running:
        while pending and len(running) < 12:
            it = pending.pop(0)
            p = ctx.Process(target=job, args=(it, q), daemon=True)
            p.start()
            running[it[1]] = (p, time.time())
        try:
            while True:
                lt, rs = q.get(timeout=0.5)
                rows += rs
                if lt in running:
                    running[lt][0].join(timeout=5)
                    del running[lt]
        except queue.Empty:
            pass
        for k, (p, ts) in list(running.items()):
            if time.time() - ts > a.timeout:
                p.terminate()
                p.join(timeout=5)
                del running[k]
            elif not p.is_alive():
                p.join(timeout=1)
                del running[k]
    Path(a.out).write_text(json.dumps(rows, indent=1))
    print(json.dumps({"laws_tried": len(items), "laws_certified": len({r['law'] for r in rows}), "rows": len(rows),
                      "secs": round(time.time() - t0, 1)}))


if __name__ == "__main__":
    main()
