"""runs9/cayley/cayley_v6.py (2026-12-03 11:5x; v5 + a NODE BUDGET on the symmetry chain): finite CAYLEY-TYPE (left-translation-invariant) models  a*b = a.f(a^-1 b)
on an ARBITRARY finite group G (f: G -> G any function), for a law  x = A*B.  Agent-derived (rule A1).

Why: p9.timod covered abelian groups of order <= 8, p9.tisat/tisat2 and p9.semireg cyclic groups only.  Models whose
automorphism group contains a regular NONABELIAN (or non-cyclic) subgroup were never searched for E23337/E23357.

Encoding (projected, O(n^3) clauses instead of p9.tisat's O(n^4)):
  * F[h][v] one-hot: f(h) = v.  T(a, c) = w  <=>  F[a^-1 c][a^-1 w].
  * By left invariance the law needs only x = e.  Variables shared by A and B are enumerated; a variable private to
    one side that occurs ONCE there is a free leaf (its image is everything); one that occurs more than once in its
    side is enumerated inside the side and the side's image is the union.
  * Each subterm becomes a constant, an exact value vector, or an IMAGE vector.  Vectors are forward-implied
    ("these operand values give this value") and used only NEGATIVELY (as antecedents), so every model of the law
    satisfies the CNF; conversely the F part of any satisfying assignment is a model (the true values are forced
    true and then constrained).  So SAT <=> a model exists, and every SAT answer is re-checked on the full table.
  * Root, at x = e:  for a in val(A), c in val(B):  F[a^-1 c][a^-1].
  * Optional lemma unit clauses (validated in p9.tisat2 for E23337/E23357): f(t) != e, f(t) != t.
Self-test: `python cayley.py selftest` compares SAT model sets with brute force over all f for small groups.
"""
import itertools
import json
import os
import sys
import threading
import time

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")

LAWS = {"E23337": "x = ((y*x)*x)*(z*(x*z))", "E23357": "x = ((y*x)*y)*(x*(y*z))",
        "E17260": "x = (y*x)*(z*(x*(z*z)))", "E20911": "x = (y*y)*(((z*x)*x)*z)",
        "E9663": "x = y*((z*y)*(x*(x*y)))"}
LEMMA_LAWS = ("E23337", "E23357")


def parse(s):
    s = s.replace(" ", "")
    pos = [0]

    def atom():
        if s[pos[0]] == "(":
            pos[0] += 1
            t = expr()
            pos[0] += 1
            return t
        c = s[pos[0]]
        pos[0] += 1
        return c

    def expr():
        t = atom()
        while pos[0] < len(s) and s[pos[0]] == "*":
            pos[0] += 1
            t = (t, atom())
        return t
    t = expr()
    return t


def tvars(t):
    if isinstance(t, str):
        return [t]
    return tvars(t[0]) + tvars(t[1])


class Enc:
    def __init__(self):
        self.nv = 0
        self.cl = []

    def new(self):
        self.nv += 1
        return self.nv

    def vec(self, n):
        return [self.new() for _ in range(n)]


def aut_orbit_reps(MUL):
    """representatives (minimal index) of the Aut(G)-orbits on G, via p9.regstar2.automorphisms"""
    from p9.regstar2 import automorphisms
    auts = automorphisms(MUL)
    n = len(MUL)
    rep = list(range(n))
    for g in range(n):
        rep[g] = min(phi[g] for phi in auts)
    return sorted(set(rep)), len(auts)


def stab_reps(auts, fixed, n):
    """minimal elements of the orbits of the pointwise stabilizer of `fixed` in auts"""
    S = [phi for phi in auts if all(phi[p] == p for p in fixed)]
    return sorted(set(min(phi[g] for phi in S) for g in range(n))), S


AUTCAP = 20000          # v4 listed ALL of Aut(G): |Aut(Z2^5)| = 9,999,360 -> MemoryError in every worker (12-03 11:23)
AUTITER = 3 * 10 ** 6


def automorphisms_capped(mul, cap=AUTCAP, max_iter=AUTITER):
    """up to `cap` automorphisms (the identity first), scanning at most max_iter generator-image candidates.
    Soundness of the symmetry chain does NOT need a group: for any set A of automorphisms containing the identity,
    every model f has a conjugate phi.f.phi^-1 (phi in A attaining the orbit-minimum) satisfying each chain level,
    and each level's transform fixes the earlier prefix (phi in Stab_A(prefix))."""
    import itertools
    from p9.regstar2 import order, _closure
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
    auts = [list(range(m))]
    it = 0
    for imgs in itertools.product(*cands):
        it += 1
        if it > max_iter or len(auts) >= cap:
            break
        phi = [0] * m
        for x in q[1:]:
            pp, j = par[x]
            phi[x] = mul[phi[pp]][imgs[j]]
        if phi == auts[0] or len(set(phi)) != m:
            continue
        if all(phi[mul[x][g]] == mul[phi[x]][imgs[j]] for x in range(m) for j, g in enumerate(gens)):
            auts.append(phi)
    return auts


NODECAP = 3000          # v5 expanded EVERY prefix to depth 8: > 200,000 nodes on every group of order 48 (12-03 11:4x)


def symbreak_chain(E, F, MUL, depth, cap=AUTCAP, nodecap=NODECAP):
    """WLOG chain along the f-orbit of e, expanded BREADTH-FIRST under a node budget:
    node (t1..tk) adds  [f(e)=t1 & .. & f(t_{k-1})=tk] -> f(tk) in reps(Stab_A(e,t1..tk)),  A = capped Aut list.
    Each node's clause is valid on its own (phi in Stab_A(prefix) fixes the prefix, f' = phi.f.phi^-1 has
    f'(tk) = phi(f(tk))), so stopping the expansion anywhere (depth, budget) only weakens the break."""
    from collections import deque
    auts = automorphisms_capped(MUL, cap)
    n = len(MUL)
    q = deque([([0], [], auts, depth)])
    nodes = 0
    while q and nodes < nodecap:
        prefix, lits, A, d = q.popleft()
        nodes += 1
        if d == 0 or len(A) <= 1:
            continue
        last = prefix[-1]
        reps = sorted(set(min(phi[g] for phi in A) for g in range(n)))
        for v in range(n):
            if v not in reps:
                E.cl.append([-l for l in lits] + [-F[last][v]])
        for v in reps:
            if v in prefix:
                continue
            A2 = [phi for phi in A if phi[v] == v]
            if len(A2) > 1:
                q.append((prefix + [v], lits + [F[last][v]], A2, d - 1))
    return nodes


def encode(law, n, MUL, INV, lemmas=False, symbreak=False, notonto=None, symdepth=1, autcap=AUTCAP,
           nodecap=NODECAP):
    """v3 options.
    symbreak: f -> phi.f.phi^-1 (phi in Aut(G)) maps models to isomorphic models (T'(a,b) = phi(T(phi^-1 a, phi^-1 b))
      = a.phi(f(phi^-1(a^-1 b)))), and f(e) -> phi(f(e)); so WLOG f(e) is the minimal element of its Aut(G)-orbit.
    notonto='row' (E23357: no left translation is onto, every model): L_e = f is not onto.
    notonto='col' (E23337: no right translation is onto, every model): R_e(a) = a.f(a^-1) is not onto, i.e. some v
      has f(t) != t.v for every t."""
    lhs, rhs = [p.strip() for p in law.split("=")]
    X = lhs
    A, B = parse(rhs)
    E = Enc()
    F = [E.vec(n) for _ in range(n)]
    for h in range(n):
        E.cl.append(list(F[h]))
        for i in range(n):
            for j in range(i + 1, n):
                E.cl.append([-F[h][i], -F[h][j]])
    if lemmas:
        for t in range(n):
            E.cl.append([-F[t][0]])
            E.cl.append([-F[t][t]])
    if symbreak:
        symbreak_chain(E, F, MUL, symdepth, autcap, nodecap)
    if notonto in ("row", "col"):
        N = E.vec(n)
        E.cl.append(list(N))
        for v in range(n):
            for t in range(n):
                E.cl.append([-N[v], -F[t][v if notonto == "row" else MUL[t][v]]])

    def lit(a, c, w):
        ia = INV[a]
        return F[MUL[ia][c]][MUL[ia][w]]

    va, vb = tvars(A), tvars(B)
    shared = sorted((set(va) & set(vb)) - {X})
    memo = {}

    def ev(u, env, side_counts):
        """('c', a) | ('x', V) | ('i', V) | ('all',)"""
        if isinstance(u, str):
            if u == X:
                return ("c", 0)
            if u in env:
                return ("c", env[u])
            assert side_counts[u] == 1
            return ("all",)
        key = (id(u), tuple(sorted((v, env[v]) for v in set(tvars(u)) if v in env)))
        if key in memo:
            return memo[key]
        P, Q = ev(u[0], env, side_counts), ev(u[1], env, side_counts)
        if P[0] == "c" and Q[0] == "c":
            a, c = P[1], Q[1]
            res = ("x", [lit(a, c, w) for w in range(n)])
        else:
            kind = "x" if P[0] in ("c", "x") and Q[0] in ("c", "x") else "i"
            U = E.vec(n)
            dp = [(P[1], None)] if P[0] == "c" else ([(a, None) for a in range(n)] if P[0] == "all"
                                                    else [(a, P[1][a]) for a in range(n)])
            dq = [(Q[1], None)] if Q[0] == "c" else ([(c, None) for c in range(n)] if Q[0] == "all"
                                                    else [(c, Q[1][c]) for c in range(n)])
            for a, la in dp:
                for c, lc in dq:
                    pre = ([] if la is None else [-la]) + ([] if lc is None else [-lc])
                    for w in range(n):
                        E.cl.append(pre + [-lit(a, c, w), U[w]])
            res = (kind, U)
        memo[key] = res
        return res

    def side(u, env):
        cnt = {}
        for v in tvars(u):
            cnt[v] = cnt.get(v, 0) + 1
        loc = sorted(v for v, k in cnt.items() if k > 1 and v != X and v not in env)
        if not loc:
            return ev(u, env, cnt)
        U = E.vec(n)
        for vals in itertools.product(range(n), repeat=len(loc)):
            env2 = dict(env)
            env2.update(zip(loc, vals))
            R = ev(u, env2, cnt)
            if R[0] == "c":
                E.cl.append([U[R[1]]])
            elif R[0] == "all":
                for w in range(n):
                    E.cl.append([U[w]])
            else:
                for w in range(n):
                    E.cl.append([-R[1][w], U[w]])
        return ("i", U)

    for vals in itertools.product(range(n), repeat=len(shared)):
        env = dict(zip(shared, vals))
        RA, RB = side(A, env), side(B, env)
        da = [(RA[1], None)] if RA[0] == "c" else ([(a, None) for a in range(n)] if RA[0] == "all"
                                                  else [(a, RA[1][a]) for a in range(n)])
        db = [(RB[1], None)] if RB[0] == "c" else ([(c, None) for c in range(n)] if RB[0] == "all"
                                                  else [(c, RB[1][c]) for c in range(n)])
        for a, la in da:
            for c, lc in db:
                pre = ([] if la is None else [-la]) + ([] if lc is None else [-lc])
                E.cl.append(pre + [lit(a, c, 0)])
    return E, F


def table_of(f, n, MUL, INV):
    return [[MUL[a][f[MUL[INV[a]][b]]] for b in range(n)] for a in range(n)]


def check_law(law, T):
    lhs, rhs = [p.strip() for p in law.split("=")]
    t = parse(rhs)
    vs = sorted(set(tvars(t)) | {lhs})
    n = len(T)

    def ev(u, env):
        if isinstance(u, str):
            return env[u]
        return T[ev(u[0], env)][ev(u[1], env)]
    for vals in itertools.product(range(n), repeat=len(vs)):
        env = dict(zip(vs, vals))
        if ev(t, env) != env[lhs]:
            return False
    return True


def solve(E, secs, assumptions=()):
    """CaDiCaL in conflict-budget chunks with a wall clock.  v1 used Solver.interrupt() from a timer thread, which
    pysat's CaDiCaL does not support (NotImplementedError in the timer thread; the solve ran on unbounded, 12-03
    10:4x).  The memory note 'interrupt() does not stop CaDiCaL; use conf_budget chunks' was not applied in v1."""
    from pysat.solvers import Solver
    s = Solver(name="cadical195", bootstrap_with=E.cl)
    t_end = time.time() + secs
    try:
        while True:
            s.conf_budget(20000)
            r = s.solve_limited(assumptions=list(assumptions))
            if r is True:
                return "SAT", s.get_model()
            if r is False:
                return "UNSAT", None
            if time.time() > t_end:
                return "UNKNOWN", None
    finally:
        s.delete()


def decode(model, F, n):
    pos = set(v for v in model if v > 0)
    return [next(v for v in range(n) if F[h][v] in pos) for h in range(n)]


def selftest():
    """SAT model sets == brute force over all f, for small groups and several laws (incl. ones with TI models)."""
    from p9 import smallgroups as SG
    from pysat.solvers import Solver
    laws = list(LAWS.values()) + ["x = y*(y*x)", "x = (x*y)*y", "x = y*(x*y)", "x = (y*(x*y))*y",
                                  "x = (y*x)*(z*(y*z))", "x = ((x*y)*z)*(y*z)", "x = y*((x*z)*(y*z))",
                                  "x = (y*(z*x))*(z*y)", "x = ((y*z)*x)*(z*(y*y))"]
    cases = 0
    bad = 0
    with_models = 0
    for m in range(2, 7):
        for name, MUL, INV in SG.groups(m):
            for law in laws:
                E, F = encode(law, m, MUL, INV)
                s = Solver(name="cadical195", bootstrap_with=E.cl)
                sat_set = set()
                while s.solve():
                    f = tuple(decode(s.get_model(), F, m))
                    sat_set.add(f)
                    s.add_clause([-F[h][f[h]] for h in range(m)])
                s.delete()
                brute = set()
                for f in itertools.product(range(m), repeat=m):
                    if check_law(law, table_of(f, m, MUL, INV)):
                        brute.add(f)
                cases += 1
                with_models += bool(brute)
                if sat_set != brute:
                    bad += 1
                    print("MISMATCH", m, name, law, len(sat_set), len(brute), flush=True)
    print(json.dumps({"selftest_cases": cases, "with_models": with_models, "mismatches": bad}), flush=True)
    return bad == 0


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        sys.exit(0 if selftest() else 1)
