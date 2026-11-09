"""Phase 6 SYMBOLIC baseline S-mask: Trace-Tree-style single-clause mask search (all masks, law and its dual) with our
checker on the 84 open laws.  Any certification here is credited to the symbolic engine, not to the LoRA.
python -m tools.maskbase6 --out runs6/maskbase6.json
"""
import argparse
import json
import time
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, dual, show_law
from protected.phase6 import clause6 as C


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    items = list(record5.open_96().items()) + [(k, v) for k, v in record5.UNKNOWN_FINITE_24.items()
                                               if k not in record5.TT_INFINITE_KNOWN]
    res = []
    t0 = time.time()
    for k, s in items:
        L = parse_law(s)
        out = {"etp": k, "law": show_law(L), "certified": None}
        for name, LL in (("law", L), ("dual", dual(L))):
            r = C.mask_search(LL, max_mask=4, max_branches=20000)
            if r:
                out["certified"] = {"orientation": name, "mask": r["mask"], "clause": C.show_clause(r["clause"])}
                print("CERTIFIED", k, out["certified"], flush=True)
                break
        res.append(out)
    Path(a.out).write_text(json.dumps({"secs": round(time.time() - t0, 1), "results": res}, indent=1))
    print(sum(1 for r in res if r["certified"]), "of", len(res), f"certified ({time.time() - t0:.0f}s)")


if __name__ == "__main__":
    main()
