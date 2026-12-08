"""p9.smallgroups (2026-12-03 05:2x): ALL groups of a small order m, as Cayley tables (identity 0), for closing the
group-coverage gap of p9.regstar (its family list misses groups: 05:1x NOTEBOOK).

Candidates:
  - abelian groups (invariant factors), and p9.regstar.groups_of_order(m) (metacyclic, products, named extras);
  - every semidirect product N x|_theta H with |N| |H| = m, N and H from the complete lists of smaller orders, and
    theta ranging over ALL homomorphisms H -> Aut(N) (generator images in Aut(N), checked on the generators).
Deduplicated by the exact isomorphism test of p9.regstar2 (with a cheap invariant pre-filter), and the number of
classes is compared with the known number of groups of order m (KNOWN).  A non-split group that is not metacyclic
and not built elsewhere would be missed; the count check reports any such shortfall instead of hiding it.
Human-written machinery (rule A1): Claude, lab agent."""
import sys
import time

from p9 import regstar as R1
from p9 import regstar2 as R2

KNOWN = {1: 1, 2: 1, 3: 1, 4: 2, 5: 1, 6: 2, 7: 1, 8: 5, 9: 2, 10: 2, 11: 1, 12: 5, 13: 1, 14: 2, 15: 1, 16: 14,
         17: 1, 18: 5, 19: 1, 20: 5, 21: 2, 22: 2, 23: 1, 24: 15, 25: 2, 26: 2, 27: 5, 28: 4, 29: 1, 30: 4, 31: 1,
         32: 51, 33: 1, 34: 2, 35: 1, 36: 14, 37: 1, 38: 2, 39: 2, 40: 14, 41: 1, 42: 6, 43: 1, 44: 4, 45: 2, 46: 2,
         47: 1, 48: 52, 49: 2, 50: 5, 51: 1, 52: 5, 53: 1, 54: 15, 55: 2, 56: 13, 57: 2, 58: 2, 59: 1, 60: 13, 61: 1,
         62: 2, 63: 4}

_CACHE = {}


def cyclic(m):
    return [[(a + b) % m for b in range(m)] for a in range(m)]


def abelian(m):
    out = []

    def parts(k, lo):
        if k == 1:
            yield []
            return
        for d in range(lo, k + 1):
            if k % d == 0:
                for rest in parts(k // d, d):
                    if not rest or rest[0] % d == 0:
                        yield [d] + rest
    for fac in parts(m, 2):
        tab = cyclic(fac[0])
        for d in fac[1:]:
            tab = R1.direct(tab, cyclic(d))
        out.append(("Z" + "x".join(map(str, fac)), tab))
    if m == 1:
        out.append(("Z1", [[0]]))
    return out


def inv_key(mul):
    """isomorphism invariant: per element (order, centraliser size, number of square roots, in centre, in derived
    subgroup) as a sorted histogram; plus centre and derived-subgroup sizes"""
    m = len(mul)
    ords = [R2.order(mul, g) for g in range(m)]
    inv = [next(b for b in range(m) if mul[a][b] == 0) for a in range(m)]
    cz = [sum(1 for h in range(m) if mul[g][h] == mul[h][g]) for g in range(m)]
    roots = [0] * m
    for g in range(m):
        roots[mul[g][g]] += 1
    comm = {mul[mul[a][b]][mul[inv[a]][inv[b]]] for a in range(m) for b in range(m)}
    der = R2._closure(mul, list(comm))
    hist = sorted((ords[g], cz[g], roots[g], g in der) for g in range(m))
    return (tuple(hist), sum(1 for g in range(m) if cz[g] == m), len(der))


def cyclic_extensions(nmul, p):
    """all groups G with a normal subgroup N (given) of prime index p: G = N <t>, t x t^-1 = sigma(x), t^p = c,
    for sigma in Aut(N), c in N with sigma(c) = c and sigma^p = conjugation by c.  Element a t^k has index k|N| + a."""
    nN = len(nmul)
    inv = [next(b for b in range(nN) if nmul[a][b] == 0) for a in range(nN)]
    auts = R2.automorphisms(nmul)
    out = []
    for sg in auts:
        pw = [list(range(nN))]
        for _ in range(p):
            pw.append([sg[x] for x in pw[-1]])            # pw[i] = sigma^i
        for c in range(nN):
            if sg[c] != c:
                continue
            if any(pw[p][x] != nmul[nmul[c][x]][inv[c]] for x in range(nN)):
                continue
            tab = [[0] * (nN * p) for _ in range(nN * p)]
            for i in range(p):
                si = pw[i]
                for a in range(nN):
                    row = tab[i * nN + a]
                    for j in range(p):
                        k = i + j
                        for b in range(nN):
                            v = nmul[a][si[b]]
                            if k >= p:
                                row[j * nN + b] = (k - p) * nN + nmul[v][c]
                            else:
                                row[j * nN + b] = k * nN + v
            out.append(tab)
    return out


def semidirects(nmul, hmul):
    """all N x|_theta H (tables) for homomorphisms theta: H -> Aut(N); element (a, h) has index h*|N| + a"""
    import itertools
    nN, nH = len(nmul), len(hmul)
    auts = R2.automorphisms(nmul)
    aut_ix = {tuple(p): i for i, p in enumerate(auts)}
    ident = tuple(range(nN))

    def comp(p, q):                     # (p o q)(x) = p[q[x]]
        return tuple(p[q[x]] for x in range(nN))
    a_ord = []
    for p in auts:
        k, x = 1, tuple(p)
        while x != ident:
            x = comp(tuple(p), x)
            k += 1
        a_ord.append(k)
    ho = [R2.order(hmul, g) for g in range(nH)]
    gens, S = [], {0}
    for g in sorted(range(nH), key=lambda g: (-ho[g], g)):
        if g not in S:
            gens.append(g)
            S = R2._closure(hmul, gens)
            if len(S) == nH:
                break
    par, q = {0: None}, [0]
    for x in q:
        for j, g in enumerate(gens):
            y = hmul[x][g]
            if y not in par:
                par[y] = (x, j)
                q.append(y)
    cands = [[i for i in range(len(auts)) if ho[g] % a_ord[i] == 0] for g in gens]
    out = []
    for imgs in itertools.product(*cands):
        th = [None] * nH
        th[0] = ident
        for x in q[1:]:
            pp, j = par[x]
            th[x] = comp(th[pp], tuple(auts[imgs[j]]))
        if not all(th[hmul[x][g]] == comp(th[x], tuple(auts[imgs[j]])) for x in range(nH)
                   for j, g in enumerate(gens)):
            continue
        tab = [[0] * (nN * nH) for _ in range(nN * nH)]
        for h1 in range(nH):
            t1 = th[h1]
            for a1 in range(nN):
                row = tab[h1 * nN + a1]
                for h2 in range(nH):
                    h = hmul[h1][h2]
                    for a2 in range(nN):
                        row[h2 * nN + a2] = h * nN + nmul[a1][t1[a2]]
        out.append(tab)
    return out


def quotient(mul, S):
    """table of K/S for a normal subgroup S (list of elements, contains 0); coset of 0 gets index 0"""
    k = len(mul)
    rep, cos = {}, []
    for g in range(k):
        if g in rep:
            continue
        c = sorted({mul[g][s_] for s_ in S})
        for h in c:
            rep[h] = len(cos)
        cos.append(c[0])
    return [[rep[mul[a][b]] for b in cos] for a in cos]


def central_products(m):
    """(G x H)/<(z, z')> for |G||H| = 2m, z, z' central of order 2: central products and other central quotients"""
    out = []
    for dg in range(2, 2 * m):
        if (2 * m) % dg:
            continue
        dh = 2 * m // dg
        if dg < 4 or dh < dg or dh >= m:            # both factors proper and smaller than m (no recursion into m)
            continue
        for gn, gmul, _ in groups(dg):
            zg = [g for g in range(dg) if g and R2.order(gmul, g) == 2
                  and all(gmul[g][h] == gmul[h][g] for h in range(dg))]
            for hn, hmul, _ in groups(dh):
                zh = [h for h in range(dh) if h and R2.order(hmul, h) == 2
                      and all(hmul[h][x] == hmul[x][h] for x in range(dh))]
                if not zg or not zh:
                    continue
                K = R1.direct(gmul, hmul)
                for a in zg:
                    for b in zh:
                        z = a * dh + b                      # R1.direct index convention
                        out.append((f"({gn})o({hn})", quotient(K, [0, z])))
    return out


def groups(m, verbose=False):
    """complete list [(name, mul, inv)] of the groups of order m (as far as the candidates reach; see the count)"""
    if m in _CACHE:
        return _CACHE[m]
    cand = [(nm, tab) for nm, tab in abelian(m)]
    for nm, mu, iv in R1.groups_of_order(m):
        cand.append((nm, mu))
    for dn in range(2, m):
        if m % dn:
            continue
        dh = m // dn
        if dh < 2:
            continue
        for nn, nmul, _ in groups(dn):
            for hn, hmul, _ in groups(dh):
                for k, tab in enumerate(semidirects(nmul, hmul)):
                    cand.append((f"({nn})x|({hn})#{k}", tab))
    if m in (32,):
        cand += central_products(m)
        for nn, nmul, _ in groups(16):
            for k, tab in enumerate(cyclic_extensions(nmul, 2)):
                cand.append((f"({nn}).Z2#{k}", tab))
    out, keys = _dedup(cand)
    if m != 32 and m in KNOWN and len(out) < KNOWN[m]:
        # short: add the cyclic extensions by Z_p (p = 2, 3 dividing m) of every group of order m/p
        for p_ in (2, 3):
            if m % p_ == 0 and m // p_ >= 2:
                for nn, nmul, _ in groups(m // p_):
                    for k, tab in enumerate(cyclic_extensions(nmul, p_)):
                        cand.append((f"({nn}).Z{p_}#{k}", tab))
        out, keys = _dedup(cand)
    if verbose:
        print(f"order {m}: {len(cand)} candidates, {len(out)} classes, known {KNOWN.get(m)}", flush=True)
    _CACHE[m] = out
    return out


def _dedup(cand):
    out, keys = [], []
    for nm, tab in cand:
        mu, iv = R1.from_table(tab)
        key = inv_key(mu)
        dup = False
        for (onm, omu, oiv), okey in zip(out, keys):
            if okey == key and R2.isomorphic(mu, omu):
                dup = True
                break
        if not dup:
            out.append((nm, mu, iv))
            keys.append(key)
    return out, keys


if __name__ == "__main__":
    for m in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        if m == 32 and (len(sys.argv) < 4 or sys.argv[3] != "with32"):
            print("order 32 skipped", flush=True)
            continue
        t0 = time.time()
        gs = groups(m, verbose=True)
        ok = len(gs) == KNOWN.get(m)
        print(f"  m={m} {'OK' if ok else 'SHORT'} {len(gs)}/{KNOWN.get(m)} ({time.time() - t0:.0f} s)", flush=True)
