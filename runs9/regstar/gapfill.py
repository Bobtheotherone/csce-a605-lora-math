"""gapfill.py (05:2x): the one-orbit regular-automorphism family (p9.regstar) for the groups its family list MISSED
(found 05:1x): for each m, the nonabelian groups of p9.smallgroups.groups(m) not isomorphic to any group of
p9.regstar.groups_of_order(m); cases l = conjugacy-class representatives of order >= 5 (as in p9.regstar sweep).
Usage: python runs9/regstar/gapfill.py SECS W OUT m1 m2 ...  (run from lab/)"""
import json
import sys
import time
from multiprocessing import get_context

from p9 import regstar as R1
from p9 import regstar2 as R2
from p9 import smallgroups as SG


def task(t):
    name, mul, inv, l, secs = t
    try:
        r = R1.solve_case(name, mul, inv, l, "star", secs)
    except MemoryError:
        r = {"group": name, "m": len(mul), "n": len(mul) + 1, "l": l, "status": "MEMOUT"}
    return r


def main():
    secs, W, out = float(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    ms = [int(a) for a in sys.argv[4:]]
    tasks = []
    for m in ms:
        old = R1.groups_of_order(m)
        new = []
        for name, mul, inv in SG.groups(m):
            if all(mul[a][b] == mul[b][a] for a in range(m) for b in range(m)):
                continue
            if any(SG.inv_key(mul) == SG.inv_key(om) and R2.isomorphic(mul, om) for _, om, _ in old):
                continue
            new.append((name, mul, inv))
        ncase = 0
        for k, (name, mul, inv) in enumerate(new):
            for l in R1.l_classes(mul, inv):
                tasks.append((f"m{m}_new{k}:{name}", mul, inv, l, secs))
                ncase += 1
        print(f"m={m}: {len(SG.groups(m))} groups, {len(old)} nonabelian built by p9.regstar, {len(new)} missing "
              f"nonabelian groups, {ncase} cases", flush=True)
    print(f"gapfill: {len(tasks)} cases, {W} workers, {secs} s each", flush=True)
    t0 = time.time()
    cnt = {}
    with get_context("fork").Pool(W, initializer=R2._pdeath, initargs=(4.0,)) as pool, open(out, "a") as fo:
        for r in pool.imap_unordered(task, tasks, chunksize=1):
            T = r.pop("table", None)
            fo.write(json.dumps(r) + "\n")
            fo.flush()
            cnt[(r["m"], r["status"])] = cnt.get((r["m"], r["status"]), 0) + 1
            print(json.dumps(r), flush=True)
            if r["status"] == "SAT":
                print("CANDIDATE", json.dumps(r), flush=True)
                with open("runs9/regstar/FOUND.jsonl", "a") as ff:
                    ff.write(json.dumps(dict(r, table=T)) + "\n")
    print("done", {f"{k[0]}:{k[1]}": v for k, v in sorted(cnt.items())}, f"{time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__":
    main()
