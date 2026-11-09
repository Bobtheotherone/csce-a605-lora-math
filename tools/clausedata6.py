"""Phase 6: certified clause programs for NON-open laws (training data for the clause-program LoRA).
Sources: the dev pools' train split (generated laws, never open or calibration) and the 10 Table-20.1 laws.
For each law: every mask of the law and of its dual is checked; every certified program is kept (one row per program).
python -m tools.clausedata6 --out runs6/sft/clause_rows.json
"""
import argparse
import json
import time
from multiprocessing import Pool
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, dual, show_law, class_key
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D


def job(item):
    src, law_text = item
    L0 = parse_law(law_text)
    rows = []
    for name, L in (("law", L0), ("dual", dual(L0))):
        if not D.x_ok(L):
            continue
        for c in D.masks(L):
            ok, _ = C.check_law(L, [c], max_branches=3000)
            if ok:
                rows.append({"src": src, "law": show_law(L), "program": D.show_program([c], D.nvars(L)),
                             "orientation": name})
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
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
    t0 = time.time()
    with Pool(12) as p:
        out = p.map(job, items, chunksize=4)
    rows = [r for rs in out for r in rs]
    laws = {r["law"] for r in rows}
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps(rows, indent=1))
    print(json.dumps({"laws_tried": len(items), "laws_certified": len(laws), "rows": len(rows),
                      "secs": round(time.time() - t0, 1)}))


if __name__ == "__main__":
    main()
