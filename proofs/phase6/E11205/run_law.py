"""Exhaustive test of E11205 on all triples of a tree universe, using the recursive
procedure (R).  Counts how often each of the five products is exceptional."""
import sys, time
from multiprocessing import Pool
import tt

_U = None


def _init(N, k):
    global _U
    _U = tt.trees_upto(N, k)


def work(yi):
    U = _U
    y = U[yi]
    op = tt.op
    n = len(U)
    W = [op(x, y) for x in U]
    exw = [tt.is_exc(x, y, w) for x, w in zip(U, W)]
    P = [op(y, w) for w in W]
    exp = [tt.is_exc(y, w, p) for w, p in zip(W, P)]
    Uz = [op(z, y) for z in U]
    exu = [tt.is_exc(z, y, u) for z, u in zip(U, Uz)]
    nxe, nze = sum(exw), sum(exu)
    st = dict(triples=n * n, xy=nxe * n, zy=nze * n, both=nxe * nze, mid1=sum(exp) * n,
              mid2=0, outer=0, fail=0)
    cex = []
    mid2 = outer = fail = 0
    for i in range(n):
        x = U[i]
        p = P[i]
        for j in range(n):
            uz = Uz[j]
            s = op(p, uz)
            if not (type(s) is tuple and s[0] is p and s[1] is uz):
                mid2 += 1
            r = op(y, s)
            if not (type(r) is tuple and r[0] is y and r[1] is s):
                outer += 1
            if r is not x and r != x:
                fail += 1
                if len(cex) < 3:
                    cex.append((tt.show(x), tt.show(y), tt.show(U[j]), tt.show(r)))
    st['mid2'], st['outer'], st['fail'] = mid2, outer, fail
    tt.clear_caches()
    return st, cex


def run(N, k, procs=14, limit=None):
    U = tt.trees_upto(N, k)
    idx = list(range(len(U)))[:limit] if limit else list(range(len(U)))
    t0 = time.time()
    tot = dict(triples=0, xy=0, zy=0, both=0, mid1=0, mid2=0, outer=0, fail=0)
    cexs = []
    with Pool(procs, initializer=_init, initargs=(N, k)) as pool:
        for st, cex in pool.imap_unordered(work, idx, chunksize=1):
            for key in tot:
                tot[key] += st[key]
            cexs.extend(cex)
    dt = time.time() - t0
    print(f"EXHAUSTIVE k={k} atoms, <= {N} pairings, |U|={len(U)}, y's={len(idx)}: {tot}  ({dt:.0f}s)")
    for c in cexs[:5]:
        print("   COUNTEREXAMPLE x,y,z,result:", c)
    sys.stdout.flush()
    return tot


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "time":
        _init(4, 2)
        t0 = time.time()
        st, cex = work(len(_U) - 1)
        print("one y (550^2 triples):", st, f"{time.time() - t0:.2f}s")
    else:
        suites = [(int(a.split(",")[0]), int(a.split(",")[1])) for a in args] or [(4, 2)]
        for (N, k) in suites:
            run(N, k)
