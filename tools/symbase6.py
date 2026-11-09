"""Phase 6 SYMBOLIC controls beyond single masks, on the open laws S-mask did not certify:
  S-gen   : masks of generalisations of the law and of its dual (up to 40 each; L is an instance of L')
  S-patch : greedy patching (up to 2 extra clauses, with/without premises) from every mask of the law and its dual
Anything certified here is credited to the symbolic engine.
python -m tools.symbase6 --skip runs6/maskbase6_v2.json --out runs6/symbase6.json
"""
import argparse
import json
import multiprocessing as mp
import queue
import time
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, dual, show_law
from protected.phase6 import record6
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D


def job(item, q):
    k, s = item
    L0 = parse_law(s)
    out = {"etp": k, "law": show_law(L0), "certified": None, "calls": 0}
    for name, L in (("law", L0), ("dual", dual(L0))):
        for G in D.generalizations(L, 40):
            for c in D.masks(G):
                out["calls"] += 1
                if C.check_law(G, [c], max_branches=3000)[0]:
                    out["certified"] = {"arm": "S-gen", "orientation": name, "law_variant": show_law(G),
                                        "program": D.show_program([c], D.nvars(G))}
                    q.put(out)
                    return
    for name, L in (("law", L0), ("dual", dual(L0))):
        for wp in (True, False):
            for c in D.masks(L):
                prog, calls = D.patch_program(L, [c], max_extra=2, with_premises=wp)
                out["calls"] += calls
                if prog:
                    out["certified"] = {"arm": "S-patch", "orientation": name, "law_variant": show_law(L),
                                        "program": D.show_program(prog, D.nvars(L))}
                    q.put(out)
                    return
    q.put(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip", default=None)
    ap.add_argument("--out", required=True)
    ap.add_argument("--timeout", type=float, default=300)
    a = ap.parse_args()
    done_keys = set()
    if a.skip:
        for r in json.loads(Path(a.skip).read_text())["results"]:
            if r["certified"]:
                done_keys.add(r["etp"])
    items = [(k, v) for k, v in list(record5.open_96().items()) + list(record5.UNKNOWN_FINITE_24.items())
             if k not in record5.TT_INFINITE_KNOWN and k not in record6.RESOLVED_TRIVIAL_TWEE and k not in done_keys]
    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    pending, running, res = list(items), {}, []
    t0 = time.time()
    while pending or running:
        while pending and len(running) < 12:
            it = pending.pop(0)
            p = ctx.Process(target=job, args=(it, q), daemon=True)
            p.start()
            running[it[0]] = (p, time.time())
        try:
            while True:
                out = q.get(timeout=0.5)
                res.append(out)
                if out["certified"]:
                    print("CERTIFIED", out["etp"], json.dumps(out["certified"]), flush=True)
                if out["etp"] in running:
                    running[out["etp"]][0].join(timeout=5)
                    del running[out["etp"]]
        except queue.Empty:
            pass
        for k, (p, ts) in list(running.items()):
            if time.time() - ts > a.timeout:
                p.terminate()
                p.join(timeout=5)
                del running[k]
                res.append({"etp": k, "certified": None, "timeout": True})
            elif not p.is_alive():
                p.join(timeout=1)
                del running[k]
    Path(a.out).write_text(json.dumps({"secs": round(time.time() - t0, 1), "results": res}, indent=1))
    print(sum(1 for r in res if r.get("certified")), "of", len(res), f"certified ({time.time() - t0:.0f}s)")


if __name__ == "__main__":
    main()
