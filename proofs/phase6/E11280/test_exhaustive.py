"""Exhaustive check of x = y*((y*(z*y))*(x*y)) on all triples of U (all trees with <= maxp pairings).
Usage: test_exhaustive.py natoms maxp nproc"""
import sys, time
from multiprocessing import Pool
from collections import Counter
HERE = r"C:\Users\dimen\AppData\Local\Temp\claude\19cd19359377df48\f5ce81ed-2ce6-42cd-abe2-11f701434e24\scratchpad\verify_E11280"
sys.path.insert(0, HERE)
import e11280 as M


def work(args):
    natoms, maxp, wid, nproc = args
    M.init_store(natoms)
    U = M.build_U(natoms, maxp)
    n = len(U)
    L, R = M.L, M.R
    cands, cands_split, pair = M.cands, M.cands_split, M.pair
    tab = []
    for a in U:
        row = []
        for b in U:
            c = cands(a, b)
            if len(c) > 1:
                raise M.FunctionalityViolation((a, b))
            row.append((c[0], True) if c else (pair(a, b), False))
        tab.append(row)
    st = Counter(); fails = []
    for j in range(wid, n, nproc):
        y = U[j]
        Ux = [tab[i][j] for i in range(n)]
        c2 = sum(1 for (u, e) in Ux if e)                    # #x with x.y exceptional
        c1 = 0
        for k in range(n):
            w, e1 = tab[k][j]
            c1 += e1
            pc = cands(y, w)
            if len(pc) > 1:
                st["func_viol"] += 1
            if pc:
                st["e3_y.(z.y)_exc"] += n
                p = pc[0]
            else:
                p = pair(y, w)
            for i in range(n):
                x = U[i]
                u = Ux[i][0]
                qc = cands(p, u)
                if qc:
                    st["e4_q_exc"] += 1
                    if len(qc) > 1:
                        st["func_viol"] += 1
                    rc = cands(y, qc[0])
                    qv = (qc[0], None)
                else:
                    rc = cands_split(y, p, u)
                    qv = (p, u)
                if rc:
                    if len(rc) > 1:
                        st["func_viol"] += 1
                    if rc[0] != x:
                        st["FAIL"] += 1
                        if len(fails) < 5:
                            fails.append((M.show(x), M.show(y), M.show(U[k])))
                else:
                    st["outer_free"] += 1
                    # r = <y,q>; equality with x only if x has exactly that shape
                    ok = L[x] == y and ((qv[1] is None and R[x] == qv[0]) or
                                        (qv[1] is not None and L[R[x]] == qv[0] and R[R[x]] == qv[1]))
                    if not ok:
                        st["FAIL"] += 1
                        if len(fails) < 5:
                            fails.append((M.show(x), M.show(y), M.show(U[k])))
                st["triples"] += 1
        st["zy_exc_triples"] += c1 * n
        st["xy_exc_triples"] += c2 * n
        st["both_exc_triples"] += c1 * c2
        st["any_inner_exc_triples"] += c1 * n + c2 * n - c1 * c2
    return st, fails


if __name__ == "__main__":
    natoms, maxp, nproc = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    t0 = time.time()
    with Pool(nproc) as pool:
        res = pool.map(work, [(natoms, maxp, w, nproc) for w in range(nproc)])
    tot = Counter(); fails = []
    for st, f in res:
        tot.update(st); fails += f
    print(f"atoms={natoms} maxp={maxp}: {dict(tot)}  time {time.time()-t0:.1f}s")
    print("fails:", fails[:5])
