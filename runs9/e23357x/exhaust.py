"""runs9/e23357x/exhaust.py (2026-12-03): EXHAUSTIVE checks of a candidate E23357 model over all normal terms with
<= L leaves over NG generators: L1 on all pairs, and the law on all triples up to LT leaves.  Root-cause fix after
the 09:5x counterexample, which random sampling had missed.  Evidence only.
  python runs9/e23357x/exhaust.py MODULE NG L LT"""
import collections, importlib, json, sys, time, threading
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e23357x")

def main():
    mod, NG, L, LT = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    M = importlib.import_module(mod).Model(verify=False)
    gens = [M.gen() for _ in range(NG)]
    by = {1: list(gens)}
    t0 = time.time()
    nonnormal = 0
    for n in range(2, L + 1):
        out = []
        for i in range(1, n):
            for a in by[i]:
                for b in by[n - i]:
                    if M.red(a, b) is None:
                        out.append(M.mk(a, b))
                    else:
                        nonnormal += 1
        by[n] = out
    allt = [t for n in sorted(by) for t in by[n]]
    leaves = {t: n for n in by for t in by[n]}
    l1 = collections.Counter(); ex = []
    for x in allt:
        for y in allt:
            a = M.mul(y, x); b = M.mul(a, y)
            if b != M.mk(a, y):
                l1["L1 fail"] += 1
                if len(ex) < 6:
                    ex.append(("L1", M.show(x), M.show(y), "y*x=" + M.show(a), "(y*x)*y=" + M.show(b)))
            else:
                l1["L1 ok"] += 1
    law = collections.Counter()
    small = [t for t in allt if leaves[t] <= LT]
    for x in small:
        for y in small:
            for z in small:
                ok = M.law(x, y, z)
                law["ok" if ok else "FAIL"] += 1
                if not ok and len(ex) < 12:
                    ex.append(("law", M.show(x), M.show(y), M.show(z)))
    print(json.dumps({"module": mod, "gens": NG, "L": L, "terms": len(allt), "nonnormal_skipped": nonnormal,
                      "L1": dict(l1), "LT": LT, "law_triples": dict(law), "examples": ex,
                      "secs": round(time.time() - t0, 1), "stats": dict(M.stats)}), flush=True)

sys.setrecursionlimit(1000000)
threading.stack_size(1 << 29)
th = threading.Thread(target=main); th.start(); th.join()
