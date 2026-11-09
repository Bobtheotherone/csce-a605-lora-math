"""Exhaustive test of E36514  x = (((y*x)*y)*(x*z))*y  on all triples of small trees.
Usage: python law_exhaustive.py N_ATOMS MAX_PAIRS [NPROC]
Generic evaluation (no shortcut from the proof): every product goes through prod();
the two outermost products are evaluated without materialising the fresh pairs."""
import sys, time
import multiprocessing as mp


def worker(args):
    n_atoms, max_pairs, yidx = args
    import model as M
    by_n = M.all_trees(n_atoms, max_pairs)
    B = [t for lev in by_n for t in lev]
    L, R = M.L, M.R
    prod, prod_core, mk, NONE = M.prod, M.prod_core, M.mk, M.NONE
    UZ = {}
    for x in B:
        row = []
        for z in B:
            pu = prod(x, z)
            row.append((pu if pu != NONE else mk(x, z), pu != NONE))
        UZ[x] = row
    c = dict(total=0, e_yx=0, e_xz=0, e_both=0, e_wy=0, e_vu=0, e_ty=0, fail=0)
    fails = []
    for yi in yidx:
        y = B[yi]
        for x in B:
            pw = prod(y, x)
            e1 = pw != NONE
            w = pw if e1 else mk(y, x)
            pv = prod(w, y)
            e3 = pv != NONE
            v = pv if e3 else mk(w, y)
            Lv, Rv = L[v], R[v]
            n = 0; n2 = 0; n4 = 0; n5 = 0; nf = 0
            for (u, e2) in UZ[x]:
                n += 1
                if e2:
                    n2 += 1
                pt = prod_core(Lv, Rv, u) if Lv >= 0 else NONE
                if pt != NONE:
                    n4 += 1
                    pr = prod(pt, y)
                    r = pr if pr != NONE else mk(pt, y)
                    ok = (r == x)
                else:
                    pr = prod_core(v, u, y)          # product <v,u> . y
                    if pr != NONE:
                        ok = (pr == x)
                    else:                            # r = <<v,u>,y>; equal to x only if x has that shape
                        lx = L[x]
                        ok = lx >= 0 and L[lx] == v and R[lx] == u and R[x] == y
                        pr = NONE
                if pr != NONE:
                    n5 += 1
                if not ok:
                    nf += 1
                    if len(fails) < 5:
                        fails.append((M.show(x), M.show(y)))
            c["total"] += n
            c["e_xz"] += n2
            c["e_vu"] += n4
            c["e_ty"] += n5
            c["fail"] += nf
            if e1:
                c["e_yx"] += n
                c["e_both"] += n2
            if e3:
                c["e_wy"] += n
    return c, fails


if __name__ == "__main__":
    n_atoms = int(sys.argv[1]); max_pairs = int(sys.argv[2])
    nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    import model as M
    by_n = M.all_trees(n_atoms, max_pairs)
    nB = sum(len(l) for l in by_n)
    chunks = [list(range(i, nB, nproc * 4)) for i in range(nproc * 4)]
    t0 = time.time()
    tot = {}
    allf = []
    with mp.Pool(nproc) as pool:
        for c, f in pool.imap_unordered(worker, [(n_atoms, max_pairs, ch) for ch in chunks]):
            for k, v in c.items():
                tot[k] = tot.get(k, 0) + v
            allf += f
    print(f"atoms={n_atoms} max_pairs={max_pairs} |B|={nB} triples={tot['total']} "
          f"(expected {nB**3})")
    print("counts:", tot)
    print("failures sample:", allf[:5])
    print(f"time {time.time()-t0:.1f}s")
