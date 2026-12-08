"""p9.regstar2 (2026-12-03 04:0x): finite ★★-loops (= finite E20911 models) with a group A of automorphisms acting
SEMIREGULARLY with TWO orbits on the non-identity elements (n = 2|A| + 1), by SAT on TWO rows.  Extends p9.regstar
(one orbit, nonabelian A only, since no abelian group acts regularly); here abelian A is NOT excluded and is included.

Setting.  P = {∞} ∪ A×{0,1}, ∞ = e; automorphisms α_g(h, i) = (gh, i).  f_i := L_(1,i).  Invariance gives
  (h,i)·y = α_h f_i α_h⁻¹ (y),   ∞·y = y.
λ commutes with every α_g: λ(h, i) = (h l_i, s_i) with s a permutation of {0,1} (s = id: λ keeps the orbits; s = swap).
WLOG (relabelling P by maps that commute with all α_g):
  s = id:   l_0, l_1 class representatives of A independently (conjugation by a on all of P conjugates both; right
            multiplication of orbit 1 by c conjugates l_1 alone), l_0 <= l_1 in class index (orbit swap);
            ord(l_i) >= 5 (λ-cycles of length ord(l_i); λ has no cycle of length <= 4).
  s = swap: l_0 = 1 (right multiplication of orbit 1 by c = l_0⁻¹), l_1 = t a class representative with
            λ-cycles of length 2 ord(t) >= 5, i.e. ord(t) >= 3.
Constraints (all for the full table, reduced by invariance to z, y in the representatives (1,0), (1,1)):
  rows: f_i bijective, f_i(∞) = (1,i);  columns: R_y bijective for y = (1,j) (R_y(∞) = y);
  ★★ (mode star): R_{λz}(f_i(f_i(x))) = x for z = (1,i), all x;  λz·z = e: f_{s_i}((l_i⁻¹, i)) = ∞;
  forced ★★ cells: u·u = λ²u, u·λu = ρu at u = (1,i).
CONTROL mode "mu": ★★ replaced by R_{μz} f_i² = id with μ given by (l, s) and NO ★★-only cells: the groups (Z_p, +)
with A ≤ Z_p^* of index 2 and μz = -2z satisfy it (z + z + x - 2z = x): Z_5 (A = {±1}, swap), Z_7 (A = cubes...
order 3, swap), Z_11 (A = squares, s = id, l = 9).  These must be SAT, and the decoded tables must pass the check.
A SAT answer in mode star is decoded to the full table and re-checked (Latin, identity, ★★ for all z, x, and E20911
on the magma via p9.loopsat2.check_model): a CANDIDATE only (rules A2/A7).
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import sys
import time

from p9 import regstar as R1


def cyclic(m):
    return [[(a + b) % m for b in range(m)] for a in range(m)]


def all_groups(m):
    """abelian groups of order m (as direct products of cyclic groups, by invariant factors) + R1's nonabelian ones."""
    out = []
    # invariant factor decompositions d1 | d2 | ... with product m
    def parts(m, lo):
        if m == 1:
            yield []
            return
        for d in range(lo, m + 1):
            if m % d == 0:
                for rest in parts(m // d, d):
                    if not rest or rest[0] % d == 0:
                        yield [d] + rest
    for fac in parts(m, 2):
        tab = cyclic(fac[0])
        for d in fac[1:]:
            tab = R1.direct(tab, cyclic(d))
        mul, inv = R1.from_table(tab)
        out.append(("Z" + "x".join(map(str, fac)), mul, inv))
    for name, mul, inv in R1.groups_of_order(m):
        out.append((name, mul, inv))
    return out


def isomorphic(m1, m2):
    """exact isomorphism test of two groups given by Cayley tables (identity 0): generator images by element order,
    extension along a BFS tree, homomorphism checked on generators, bijectivity checked."""
    import itertools
    m = len(m1)
    if m != len(m2):
        return False
    o1 = [order(m1, g) for g in range(m)]
    o2 = [order(m2, g) for g in range(m)]
    if sorted(o1) != sorted(o2):
        return False
    gens, S = [], {0}
    for g in sorted(range(m), key=lambda g: (-o1[g], g)):
        if g not in S:
            gens.append(g)
            S = _closure(m1, gens)
            if len(S) == m:
                break
    par, q = {0: None}, [0]
    for x in q:
        for j, g in enumerate(gens):
            y = m1[x][g]
            if y not in par:
                par[y] = (x, j)
                q.append(y)
    cands = [[h for h in range(m) if o2[h] == o1[g]] for g in gens]
    for imgs in itertools.product(*cands):
        phi = [0] * m
        for x in q[1:]:
            pp, j = par[x]
            phi[x] = m2[phi[pp]][imgs[j]]
        if len(set(phi)) != m:
            continue
        if all(phi[m1[x][g]] == m2[phi[x]][imgs[j]] for x in range(m) for j, g in enumerate(gens)):
            return True
    return False


def semidirect_c2(nmul, sigma):
    """N x| C2 with the involutive automorphism sigma of N: (n1, k1)(n2, k2) = (n1 sigma^k1(n2), k1 + k2)"""
    N = len(nmul)
    els = [(a, k) for k in range(2) for a in range(N)]
    ix = {e: i for i, e in enumerate(els)}
    def f(p, q):
        a1, k1 = p
        a2, k2 = q
        b = sigma[a2] if k1 else a2
        return (nmul[a1][b], (k1 + k2) % 2)
    return [[ix[f(p, q)] for q in els] for p in els]


def _extra_nonabelian(m):
    """groups that p9.regstar's family+invariant list misses for m <= 18 (found 05:1x): order 16: SmallGroup(16,3)
    = (Z4xZ2) x| Z2 (c: a -> ab), (16,12) = Q8 x Z2, (16,13) = Pauli = (Z4xZ2) x| Z2 (c: x -> i^2 x);
    order 18: (18,4) = (Z3xZ3) x| Z2 (inversion)."""
    out = []
    if m == 16:
        z4z2 = R1.direct(cyclic(4), cyclic(2))      # element index = i*2 + j for a^i b^j (R1.direct order)
        def idx(i, j):
            return (i % 4) * 2 + (j % 2)
        sig3 = [idx(i, j + i) for i in range(4) for j in range(2)]          # a^i b^j -> a^i b^(i+j)
        sig13 = [idx(i + 2 * j, j) for i in range(4) for j in range(2)]     # i^k x^j -> i^(k+2j) x^j
        out.append(("SG16_3", semidirect_c2(z4z2, sig3)))
        out.append(("SG16_13", semidirect_c2(z4z2, sig13)))
        out.append(("Q8xC2", R1.direct(R1.metacyclic(4, 2, 3, 2), cyclic(2))))
    if m == 18:
        z3z3 = R1.direct(cyclic(3), cyclic(3))
        inv3 = [((-i) % 3) * 3 + ((-j) % 3) for i in range(3) for j in range(3)]
        out.append(("Dih(Z3xZ3)", semidirect_c2(z3z3, inv3)))
    return out


NGROUPS = {10: 2, 11: 1, 12: 5, 13: 1, 14: 2, 15: 1, 16: 14, 17: 1, 18: 5, 19: 1, 20: 5, 21: 2, 22: 2, 23: 1}


def all_groups_iso(m):
    """all_groups(m) plus _extra_nonabelian(m), deduplicated by the exact isomorphism test; the count is checked
    against the known number of groups of order m (NGROUPS) and an AssertionError is raised on a mismatch."""
    cand = [(n, mu, iv) for n, mu, iv in all_groups(m)]
    for name, tab in _extra_nonabelian(m):
        mu, iv = R1.from_table(tab)
        cand.append((name, mu, iv))
    out = []
    for name, mu, iv in cand:
        if not any(isomorphic(mu, o[1]) for o in out):
            out.append((name, mu, iv))
    if m in NGROUPS:
        assert len(out) == NGROUPS[m], (m, len(out), [o[0] for o in out])
    return out


def order(mul, g):
    k, x = 1, g
    while x != 0:
        x = mul[x][g]
        k += 1
    return k


def class_reps(mul, inv):
    m = len(mul)
    seen, reps = set(), []
    for g in range(m):
        if g in seen:
            continue
        seen |= {mul[mul[h][g]][inv[h]] for h in range(m)}
        reps.append(g)
    return reps


def cases(mul, inv):
    reps = class_reps(mul, inv)
    out = []
    big = [g for g in reps if order(mul, g) >= 5]
    for i, a in enumerate(big):
        for b in big[i:]:
            out.append(("id", a, b))
    for t in reps:
        if order(mul, t) >= 3:
            out.append(("swap", 0, t))
    return out


# ------------------------------------------------------------------------- Aut(A) reduction of the cases (05:0x)
# Lemma.  For φ in Aut(A) let Φ(∞) = ∞, Φ(h, i) = (φ(h), i).  Φ α_g Φ⁻¹ = α_φ(g), so the transported ★★-loop is again
# invariant under all α_g (g in A), its base points (1, i) are fixed (φ(1) = 1), and its λ is
# Φ λ Φ⁻¹ (h, i) = (h φ(l_i), s_i).  So case (s, l0, l1) has a model iff case (s, φ(l0), φ(l1)) has one; with the old
# WLOG (class representatives, orbit swap for s = id) the cases fall into orbits of Aut(A) x swap, and one member
# per orbit suffices.  (The old enumeration used only maps that COMMUTE with every α_g; Aut(A) NORMALISES them.)

def _closure(mul, gens):
    S, fr = {0}, [0]
    while fr:
        x = fr.pop()
        for g in gens:
            y = mul[x][g]
            if y not in S:
                S.add(y)
                fr.append(y)
    return S


def automorphisms(mul):
    """all automorphisms of the group (mul: Cayley table, identity 0), as lists phi[g]"""
    import itertools
    m = len(mul)
    ords = [order(mul, g) for g in range(m)]
    gens, S = [], {0}
    for g in sorted(range(m), key=lambda g: (-ords[g], g)):
        if g not in S:
            gens.append(g)
            S = _closure(mul, gens)
            if len(S) == m:
                break
    par, q = {0: None}, [0]
    for x in q:
        for j, g in enumerate(gens):
            y = mul[x][g]
            if y not in par:
                par[y] = (x, j)
                q.append(y)
    cands = [[h for h in range(m) if ords[h] == ords[g]] for g in gens]
    auts = []
    for imgs in itertools.product(*cands):
        phi = [0] * m
        for x in q[1:]:
            pp, j = par[x]
            phi[x] = mul[phi[pp]][imgs[j]]
        if len(set(phi)) != m:
            continue
        if all(phi[mul[x][g]] == mul[phi[x]][imgs[j]] for x in range(m) for j, g in enumerate(gens)):
            auts.append(phi)
    return auts


def cases_f(mul, inv, min_id=5, min_swap=3):
    """the old case list with the order filters as parameters (cases() = cases_f(.., 5, 3))"""
    reps = class_reps(mul, inv)
    out = []
    big = [g for g in reps if order(mul, g) >= min_id]
    for i, a in enumerate(big):
        for b in big[i:]:
            out.append(("id", a, b))
    for t in reps:
        if order(mul, t) >= min_swap:
            out.append(("swap", 0, t))
    return out


def case_orbits(mul, inv, min_id=5, min_swap=3, auts=None):
    """partition of cases_f(...) into Aut(A) x swap orbits (each orbit a sorted list of case tuples)"""
    m = len(mul)
    reps = class_reps(mul, inv)
    rep_of = {}
    for r in reps:
        for h in range(m):
            rep_of[mul[mul[h][r]][inv[h]]] = r
    pos = {r: k for k, r in enumerate(reps)}
    if auts is None:
        auts = automorphisms(mul)
    allc = cases_f(mul, inv, min_id, min_swap)
    alls = set(allc)
    seen, orbits = set(), []
    for c in allc:
        if c in seen:
            continue
        s, a, b = c
        orb = set()
        for phi in auts:
            if s == "id":
                x, y = rep_of[phi[a]], rep_of[phi[b]]
                if pos[x] > pos[y]:
                    x, y = y, x
                orb.add(("id", x, y))
            else:
                orb.add(("swap", 0, rep_of[phi[b]]))
        assert orb <= alls, (c, orb - alls)
        seen |= orb
        orbits.append(sorted(orb, key=lambda t: (t[0], pos[t[1]], pos[t[2]])))
    assert seen == alls
    return orbits


def selftest_aut():
    """(1) automorphism counts of known groups; (2) in the control mode "mu" (which HAS models), SAT/UNSAT must be
    constant on every orbit, over ALL cases (no order filters) of the four control groups."""
    from p9 import regstar as R1
    ok = True
    known = {"Z17": 16, "Z18": 6, "Z16": 8, "Z2x8": 16, "Z4x4": 96, "Z2x2x4": 192, "Z2x2x2x2": 20160, "Z3x6": 48,
             "Z15": 8, "Z12": 4, "Z2x6": 12}
    for m in (12, 15, 16, 17, 18):
        for name, mul, inv in all_groups(m):
            k = len(automorphisms(mul))
            if name in known and known[name] != k:
                ok = False
                print("BAD aut count", name, k, "expected", known[name], flush=True)
            else:
                print("aut", name, k, flush=True)
    nsat = 0
    for p, go in ((5, 2), (7, 3), (11, 5), (13, 6)):
        g = next(a for a in range(2, p) if all(pow(a, (p - 1) // q, p) != 1 for q in range(2, p)
                                                  if (p - 1) % q == 0 and all(q % r for r in range(2, q))))
        A = [pow(g, 2 * k, p) for k in range(go)]
        idx = {a: k for k, a in enumerate(A)}
        mul = [[idx[(A[a] * A[b]) % p] for b in range(go)] for a in range(go)]
        inv = [next(b for b in range(go) if mul[a][b] == 0) for a in range(go)]
        for orb in case_orbits(mul, inv, 1, 1):
            st = []
            for s_, a, b in orb:
                r, T = solve(f"Z{p}/A{go}", mul, inv, s_, a, b, mode="mu", secs=60)
                st.append(r["status"])
            nsat += st.count("SAT")
            if len(set(st)) != 1:
                ok = False
                print("BAD orbit", p, go, orb, st, flush=True)
            else:
                print("orbit", p, go, len(orb), st[0], flush=True)
    print(f"SELFTEST-AUT {'PASS' if ok and nsat > 0 else 'FAIL'} (SAT cases seen: {nsat})", flush=True)
    return ok and nsat > 0


class Lay:
    """points: ∞ = 0, (h, i) = 1 + i*m + h"""
    def __init__(self, mul, inv):
        self.mul, self.inv, self.m = mul, inv, len(mul)
        self.n = 2 * self.m + 1

    def pt(self, h, i):
        return 1 + i * self.m + h

    def hi(self, p):
        return divmod(p - 1, self.m)[::-1]           # (h, i)

    def act(self, g, p):                              # α_g
        if p == 0:
            return 0
        h, i = self.hi(p)
        return self.pt(self.mul[g][h], i)


TRI = True     # 04:0x: the triangle closure clauses; measured on m = 16 and 20 before adoption


def build(mul, inv, s, l0, l1, mode="star"):
    Ly = Lay(mul, inv)
    m, n = Ly.m, Ly.n
    F = lambda i, w, v: 1 + (i * n + w) * n + v
    cl = []
    lam_l = (l0, l1)
    sw = (0, 1) if s == "id" else (1, 0)

    def lam(p):
        if p == 0:
            return 0
        h, i = Ly.hi(p)
        return Ly.pt(mul[h][lam_l[i]], sw[i])
    lamt = [lam(p) for p in range(n)]
    assert sorted(lamt) == list(range(n)), "λ not a bijection"
    rho = [0] * n
    for p in range(n):
        rho[lamt[p]] = p
    # rows: f_i bijective
    for i in range(2):
        for w in range(n):
            cl.append([F(i, w, v) for v in range(n)])
            for v1 in range(n):
                for v2 in range(v1 + 1, n):
                    cl.append([-F(i, w, v1), -F(i, w, v2)])
        for v in range(n):
            cl.append([F(i, w, v) for w in range(n)])
            for w1 in range(n):
                for w2 in range(w1 + 1, n):
                    cl.append([-F(i, w1, v), -F(i, w2, v)])
    unit = []
    for i in range(2):
        unit.append((i, 0, Ly.pt(0, i)))                  # f_i(∞) = (1, i)

    def lit_prod(x, y, v):
        """literal (or True/False) for x·y = v"""
        if x == 0:
            return y == v
        h, i = Ly.hi(x)
        hinv = inv[h]
        return F(i, Ly.act(hinv, y), Ly.act(hinv, v))
    # columns: R_y bijective for y = (1, j)
    for j in range(2):
        y = Ly.pt(0, j)
        for v in range(n):
            lits = []
            const = False
            for x in range(n):
                L = lit_prod(x, y, v)
                if L is True:
                    const = True
                elif L is not False:
                    lits.append(L)
            if not const:
                cl.append(lits)
            for a in range(len(lits)):
                for b in range(a + 1, len(lits)):
                    cl.append([-lits[a], -lits[b]])
            if const:
                for L in lits:
                    cl.append([-L])
    if mode == "star":
        for i in range(2):
            u = Ly.pt(0, i)
            unit.append((i, Ly.act(0, lamt[u]) if False else lamt[u], rho[u]))   # u·λu = ρu
            unit.append((i, u, lamt[lamt[u]]))                                   # u·u = λ²u
        for i in range(2):
            u = Ly.pt(0, i)
            # λu·u = e : λu = (l_i, s_i), so f_{s_i}(α_{l_i}⁻¹ u) = ∞
            h, k = Ly.hi(lamt[u])
            unit.append((k, Ly.act(inv[h], u), 0))
    # unit clauses, with a conflict check
    fixed = {}
    for i, w, v in unit:
        if fixed.get((i, w), v) != v:
            return None, F, Ly                                                   # forced cells conflict: UNSAT
        fixed[(i, w)] = v
        cl.append([F(i, w, v)])
    # the identity: R_{μz}(f_i(f_i(x))) = x for z = (1, i); μ = λ (star) or the given μ (control)
    for i in range(2):
        z = Ly.pt(0, i)
        mz = lamt[z]
        for x in range(n):
            for v in range(n):
                for w in range(n):
                    a, b = F(i, x, v), F(i, v, w)
                    L = lit_prod(w, mz, x)
                    if L is True:
                        if TRI:
                            cl.append([-a, b])                  # x -> v and w·μz = x give v -> w
                            cl.append([-b, a])
                        continue
                    if L is False:
                        cl.append([-a, -b])
                    else:
                        cl.append([-a, -b, L])
                        if TRI:                                 # "two edges give the third" (implied; propagation)
                            cl.append([-a, -L, b])
                            cl.append([-b, -L, a])
    return cl, F, Ly


def decode(model, F, Ly):
    n = Ly.n
    f = [[next(v for v in range(n) if F(i, w, v) in model) for w in range(n)] for i in range(2)]
    T = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            if x == 0:
                T[x][y] = y
            else:
                h, i = Ly.hi(x)
                T[x][y] = Ly.act(h, f[i][Ly.act(Ly.inv[h], y)])
    return T


def check(T, mode, mu=None):
    n = len(T)
    latin = all(sorted(r) == list(range(n)) for r in T) and all(sorted(T[a][b] for a in range(n)) == list(range(n)) for b in range(n))
    ident = all(T[0][y] == y and T[y][0] == y for y in range(n))
    lam = [next(v for v in range(n) if T[v][u] == 0) for u in range(n)]
    m_ = lam if mode == "star" else mu
    ok = all(T[T[z][T[z][x]]][m_[z]] == x for z in range(n) for x in range(n))
    return {"latin": latin, "identity": ident, "identity_law": ok}


def solve(name, mul, inv, s, l0, l1, mode="star", secs=120):
    from pysat.solvers import Solver
    t0 = time.time()
    cl, F, Ly = build(mul, inv, s, l0, l1, mode)
    out = {"group": name, "m": len(mul), "n": 2 * len(mul) + 1, "s": s, "l0": l0, "l1": l1, "mode": mode}
    if cl is None:
        out.update(status="UNSAT", why="forced cells conflict", secs=round(time.time() - t0, 2), clauses=0)
        return out, None
    out["clauses"] = len(cl)
    S = Solver(name="cadical195", bootstrap_with=cl)
    r = None
    while True:
        S.conf_budget(20000)
        r = S.solve_limited()
        if r is not None or time.time() - t0 > secs:
            break
    out["status"] = {True: "SAT", False: "UNSAT", None: "OPEN"}[r]
    out["secs"] = round(time.time() - t0, 2)
    T = None
    if r:
        model = set(v for v in S.get_model() if v > 0)
        T = decode(model, F, Ly)
        if mode == "star":
            out.update(check(T, "star"))
            from p9 import loopsat2 as L2
            out["check_model"] = L2.check_model(T, "P")
    S.delete()
    return out, T


def controls():
    res = []
    for p, gen_order, s_expect in ((5, 2, "swap"), (7, 3, "swap"), (11, 5, "id"), (13, 6, None)):
        # A = the subgroup of Z_p^* of order gen_order (index 2), acting by multiplication
        g = next(a for a in range(2, p) if all(pow(a, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and all(q % r for r in range(2, q))))
        A = [pow(g, 2 * k, p) for k in range(gen_order)]          # squares = index-2 subgroup
        idx = {a: k for k, a in enumerate(A)}
        mul = [[idx[(A[a] * A[b]) % p] for b in range(gen_order)] for a in range(gen_order)]
        inv = [next(b for b in range(gen_order) if mul[a][b] == 0) for a in range(gen_order)]
        r1 = g % p                                                # a non-square: orbit-1 representative
        # point (h, i) <-> A[h] * (1 if i == 0 else r1) in Z_p
        def zp(h, i):
            return (A[h] * (1 if i == 0 else r1)) % p
        def from_zp(v):
            for i in range(2):
                for h in range(gen_order):
                    if zp(h, i) == v:
                        return h, i
        # μz = -2z at z = (1, i)
        mu_img = [from_zp((-2 * zp(0, i)) % p) for i in range(2)]
        s = "id" if mu_img[0][1] == 0 else "swap"
        l0, l1 = mu_img[0][0], mu_img[1][0]
        # the build's λ map is μ here: λ(h, i) = (h l_i, s_i)
        out, T = solve(f"Z{p}/A{gen_order}", mul, inv, s, l0, l1, mode="mu", secs=60)
        if T is not None:
            Ly = Lay(mul, inv)
            sw = (0, 1) if s == "id" else (1, 0)
            lt = (l0, l1)
            mu = [0] + [Ly.pt(mul[h][lt[i]], sw[i]) for i in range(2) for h in range(gen_order)]
            mu_full = [0] * Ly.n
            for i in range(2):
                for h in range(gen_order):
                    mu_full[Ly.pt(h, i)] = Ly.pt(mul[h][lt[i]], sw[i])
            out.update(check(T, "mu", mu_full))
        out["expected_s"] = s_expect
        res.append(out)
        print(json.dumps(out), flush=True)
    return res


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "control":
        controls()
    elif cmd == "count":
        for m in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
            gs = all_groups(m)
            print(m, 2 * m + 1, len(gs), sum(len(cases(mu, iv)) for _, mu, iv in gs), flush=True)
    elif cmd == "sweep":
        lo, hi, secs, out = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
        with open(out, "a") as fo:
            for m in range(lo, hi + 1):
                for name, mul, inv in all_groups(m):
                    for s, l0, l1 in cases(mul, inv):
                        r, T = solve(name, mul, inv, s, l0, l1, "star", secs)
                        fo.write(json.dumps(r) + "\n")
                        fo.flush()
                        print(json.dumps(r), flush=True)
                        if r["status"] == "SAT":
                            with open("runs9/regstar/FOUND.jsonl", "a") as ff:
                                ff.write(json.dumps(dict(r, table=T)) + "\n")


# ---------------------------------------------------------------------------------------------- parallel sweep
def _pdeath(memgb):
    import ctypes, resource, signal
    try:
        ctypes.CDLL("libc.so.6").prctl(1, signal.SIGKILL)          # PR_SET_PDEATHSIG: die with the driver
    except Exception:
        pass
    lim = int(memgb * 2 ** 30)
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY:
        lim = min(lim, hard)
    resource.setrlimit(resource.RLIMIT_AS, (lim, hard))


def _task(t):
    name, mul, inv, s, a, b, secs = t
    try:
        r, T = solve(name, mul, inv, s, a, b, "star", secs)
    except MemoryError:
        r, T = {"group": name, "m": len(mul), "n": 2 * len(mul) + 1, "s": s, "l0": a, "l1": b, "mode": "star",
                "status": "MEMOUT"}, None
    return r, T


def psweep(lo, hi, secs, W, out, memgb=3.0):
    import os
    from multiprocessing import get_context
    done = set()
    if os.path.exists(out):
        for line in open(out):
            try:
                d = json.loads(line)
                if d.get("status") in ("UNSAT", "SAT"):
                    done.add((d["group"], d["s"], d["l0"], d["l1"]))
            except Exception:
                pass
    tasks = []
    for m in range(lo, hi + 1):
        for name, mul, inv in all_groups(m):
            for s, a, b in cases(mul, inv):
                if (name, s, a, b) not in done:
                    tasks.append((name, mul, inv, s, a, b, secs))
    print(f"psweep m={lo}..{hi}: {len(tasks)} cases to do ({len(done)} done earlier), {W} workers", flush=True)
    cnt = {}
    t0 = time.time()
    with get_context("fork").Pool(W, initializer=_pdeath, initargs=(memgb,)) as pool, open(out, "a") as fo:
        for r, T in pool.imap(_task, tasks, chunksize=1):
            fo.write(json.dumps(r) + "\n")
            fo.flush()
            cnt[(r["m"], r["status"])] = cnt.get((r["m"], r["status"]), 0) + 1
            if r["status"] == "SAT":
                print("CANDIDATE", json.dumps(r), flush=True)
                with open("runs9/regstar/FOUND.jsonl", "a") as ff:
                    ff.write(json.dumps(dict(r, table=T)) + "\n")
            if r["status"] in ("OPEN", "MEMOUT"):
                print(json.dumps(r), flush=True)
    print("done", {f"{k[0]}:{k[1]}": v for k, v in sorted(cnt.items())}, f"{time.time() - t0:.0f} s", flush=True)


def psweep2(lo, hi, secs, W, out, memgb=3.0):
    """psweep over ONE representative per Aut(A) x swap orbit; an orbit with a decided member (UNSAT/SAT, in `out`)
    is skipped.  Prints the orbit count per m."""
    import os
    from multiprocessing import get_context
    done = {}
    if os.path.exists(out):
        for line in open(out):
            try:
                d = json.loads(line)
                if d.get("status") in ("UNSAT", "SAT"):
                    done[(d["group"], d["s"], d["l0"], d["l1"])] = d["status"]
            except Exception:
                pass
    tasks = []
    for m in range(lo, hi + 1):
        n_orb = n_case = n_done = 0
        for name, mul, inv in all_groups_iso(m):
            for orb in case_orbits(mul, inv):
                n_orb += 1
                n_case += len(orb)
                if any((name,) + c in done for c in orb):
                    n_done += 1
                    continue
                s_, a, b = orb[0]
                tasks.append((name, mul, inv, s_, a, b, secs))
        print(f"m={m}: {n_case} cases in {n_orb} orbits, {n_done} orbits decided earlier", flush=True)
    print(f"psweep2 m={lo}..{hi}: {len(tasks)} orbit representatives to do, {W} workers", flush=True)
    cnt = {}
    t0 = time.time()
    with get_context("fork").Pool(W, initializer=_pdeath, initargs=(memgb,)) as pool, open(out, "a") as fo:
        for r, T in pool.imap_unordered(_task, tasks, chunksize=1):
            fo.write(json.dumps(r) + "\n")
            fo.flush()
            cnt[(r["m"], r["status"])] = cnt.get((r["m"], r["status"]), 0) + 1
            if r["status"] == "SAT":
                print("CANDIDATE", json.dumps(r), flush=True)
                with open("runs9/regstar/FOUND.jsonl", "a") as ff:
                    ff.write(json.dumps(dict(r, table=T)) + "\n")
            print(json.dumps({k: r[k] for k in ("group", "m", "s", "l0", "l1", "status", "secs") if k in r}),
                  flush=True)
    print("done", {f"{k[0]}:{k[1]}": v for k, v in sorted(cnt.items())}, f"{time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__" and sys.argv[1] == "psweep":
    psweep(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), sys.argv[6])
if __name__ == "__main__" and sys.argv[1] == "psweep2":
    psweep2(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), sys.argv[6])
if __name__ == "__main__" and sys.argv[1] == "selftest_aut":
    selftest_aut()
if __name__ == "__main__" and sys.argv[1] == "orbits":
    for m in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
        for name, mul, inv in all_groups_iso(m):
            ob = case_orbits(mul, inv)
            print(m, name, "cases", sum(map(len, ob)), "orbits", len(ob), flush=True)
