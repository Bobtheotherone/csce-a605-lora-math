"""Exhaustive E36514 test with separate size bounds for x, y, z (2 atoms).
Usage: python law_mixed.py PX PY PZ [NPROC]   (max pairings of x, y, z)"""
import sys, time
import multiprocessing as mp


def worker(args):
    px, py, pz, yidx = args
    import model as M
    by_n = M.all_trees(2, max(px, py, pz))
    BX = [t for lev in by_n[:px + 1] for t in lev]
    BY = [t for lev in by_n[:py + 1] for t in lev]
    BZ = [t for lev in by_n[:pz + 1] for t in lev]
    L, R = M.L, M.R
    prod, prod_core, mk, NONE = M.prod, M.prod_core, M.mk, M.NONE
    UZ = {}
    for x in BX:
        UZ[x] = [((pu if pu != NONE else mk(x, z)), pu != NONE) for z in BZ for pu in (prod(x, z),)]
    c = dict(total=0, e_yx=0, e_xz=0, e_both=0, e_wy=0, e_vu=0, e_ty=0, fail=0)
    fails = []
    for yi in yidx:
        y = BY[yi]
        for x in BX:
            pw = prod(y, x); e1 = pw != NONE; w = pw if e1 else mk(y, x)
            pv = prod(w, y); e3 = pv != NONE; v = pv if e3 else mk(w, y)
            Lv, Rv = L[v], R[v]
            n = n2 = n4 = n5 = nf = 0
            for (u, e2) in UZ[x]:
                n += 1
                n2 += e2
                pt = prod_core(Lv, Rv, u) if Lv >= 0 else NONE
                if pt != NONE:
                    n4 += 1
                    pr = prod(pt, y)
                    ok = (pr if pr != NONE else mk(pt, y)) == x
                else:
                    pr = prod_core(v, u, y)
                    if pr != NONE:
                        ok = pr == x
                    else:
                        lx = L[x]
                        ok = lx >= 0 and L[lx] == v and R[lx] == u and R[x] == y
                n5 += pr != NONE
                if not ok:
                    nf += 1
                    if len(fails) < 5:
                        fails.append((M.show(x), M.show(y)))
            c["total"] += n; c["e_xz"] += n2; c["e_vu"] += n4; c["e_ty"] += n5; c["fail"] += nf
            if e1:
                c["e_yx"] += n; c["e_both"] += n2
            if e3:
                c["e_wy"] += n
    return c, fails


if __name__ == "__main__":
    px, py, pz = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    nproc = int(sys.argv[4]) if len(sys.argv) > 4 else 16
    import model as M
    by_n = M.all_trees(2, max(px, py, pz))
    nY = sum(len(l) for l in by_n[:py + 1])
    chunks = [list(range(i, nY, nproc * 4)) for i in range(nproc * 4)]
    t0 = time.time()
    tot = {}; allf = []
    with mp.Pool(nproc) as pool:
        for c, f in pool.imap_unordered(worker, [(px, py, pz, ch) for ch in chunks]):
            for k, v in c.items():
                tot[k] = tot.get(k, 0) + v
            allf += f
    print(f"2 atoms; x<= {px}, y<= {py}, z<= {pz} pairings; triples={tot['total']}")
    print("counts:", tot)
    print("failures sample:", allf[:5])
    print(f"time {time.time()-t0:.1f}s")
