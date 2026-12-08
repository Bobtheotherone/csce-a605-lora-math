"""runs9/cayley2o/cayley2o_v2.py (2026-12-03 11:5x; v1 + symmetry breaking for K = 2): models with a SEMIREGULAR automorphism group G acting with
K orbits (K = 1 is runs9/cayley; K = 2, 3 here), G ANY finite group.  Agent-derived (rule A1).

Carrier M = G x {0..K-1}, element (c, k) has index k*m + c.  G acts by g.(c, k) = (gc, k); T is G-invariant:
  T((a,i), (b,j)) = a . F_ij(a^-1 b),   F_ij : G -> M  (K*K functions, one-hot).
So  T(u, w) = v  <=>  F[i][j][a^-1 b] = (a^-1 c, k)   for u = (a,i), w = (b,j), v = (c,k).
By invariance the law  x = A*B  is needed only at x in {(e, k)}: one representative per orbit.
The law clauses use the projected scheme of runs9/cayley/cayley_v2.py (shared variables enumerated, once-private
variables free leaves, multiply-private variables enumerated inside the side, forward-implied value/image vectors
used only negatively), generalized to an arbitrary literal map lit(a, c, w) and a list of representatives.
Every SAT answer is decoded to the full n x n table and re-checked by two independent evaluators before anything
is reported.  `python cayley2o.py selftest` compares SAT model sets with brute force (all F) on tiny groups."""
import itertools
import json
import os
import sys
import time

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from cayley_v2 import parse, tvars, Enc, check_law, LAWS  # noqa: E402


def encode_law(E, law, n, lit, reps):
    """append the projected law clauses for  x = A*B  at every x in reps"""
    lhs, rhs = [p.strip() for p in law.split("=")]
    X = lhs
    A, B = parse(rhs)
    va, vb = tvars(A), tvars(B)
    shared = sorted((set(va) & set(vb)) - {X})
    for r in reps:
        memo = {}

        def ev(u, env, side_counts):
            if isinstance(u, str):
                if u == X:
                    return ("c", r)
                if u in env:
                    return ("c", env[u])
                assert side_counts[u] == 1
                return ("all",)
            key = (id(u), tuple(sorted((v, env[v]) for v in set(tvars(u)) if v in env)))
            if key in memo:
                return memo[key]
            P, Q = ev(u[0], env, side_counts), ev(u[1], env, side_counts)
            if P[0] == "c" and Q[0] == "c":
                res = ("x", [lit(P[1], Q[1], w) for w in range(n)])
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
                    E.cl.append(pre + [lit(a, c, r)])


def encode(law, m, MUL, INV, K, lemmas=(), symbreak=False, closed_ok=True, nodecap=3000):
    """returns (E, F, lit, n); F[i][j][t] is a one-hot vector over the n = K*m elements"""
    if lemmas:
        assert m >= 2 or "E23337" not in lemmas
    n = K * m
    E = Enc()
    F = [[[E.vec(n) for _ in range(m)] for _ in range(K)] for _ in range(K)]
    for i in range(K):
        for j in range(K):
            for t in range(m):
                vec = F[i][j][t]
                E.cl.append(list(vec))
                for p in range(n):
                    for q in range(p + 1, n):
                        E.cl.append([-vec[p], -vec[q]])

    def lit(u, w, v):
        a, i = u % m, u // m
        b, j = w % m, w // m
        c, k = v % m, v // m
        ia = INV[a]
        return F[i][j][MUL[ia][b]][k * m + MUL[ia][c]]
    # lemma units, sound in every nontrivial FINITE model of the law (the caller is responsible):
    #   E23357: gen1sat's --noidem --noleftfix --norightfix (proved for finite models);
    #   E23337: Theorem F (every model): at most one idempotent; y*x = y => x = y; y*x = x => x idempotent.
    #   In a G-invariant model idempotents form whole G-orbits, so for m >= 2 "at most one" means none, and then
    #   Theorem F gives exactly the same three unit families.
    for u in range(n):
        for w in range(n):
            if "noidem" in lemmas and u == w:
                E.cl.append([-lit(u, u, u)])
            if "noleftfix" in lemmas:
                E.cl.append([-lit(u, w, w)])
            if "norightfix" in lemmas and u != w:
                E.cl.append([-lit(u, w, u)])
    encode_law(E, law, n, lit, [k * m for k in range(K)])
    if symbreak:
        assert K == 2
        symbreak2(E, F, m, MUL, nodecap=nodecap, closed_ok=closed_ok)
    return E, F, lit, n


def symbreak2(E, F, m, MUL, nodecap=3000, autcap=20000, closed_ok=True):
    """K = 2 symmetry breaking (each rule justified by an isomorphism that commutes with the G-action):
    (gauge) psi(c,0) = (c,0), psi(c,1) = (c g,1) maps G-invariant models to G-invariant models and changes F_00 only by
       (c,1) -> (cg,1) on its orbit-1 values (orbit-0 values and positions unchanged).  So WLOG the FIRST t (index
       order) with F_00(t) in orbit 1 has F_00(t) = (e,1).
    (Aut) phi in Aut(G) acting diagonally: F'_ij(t) = psi(F_ij(phi^-1 t)), psi(c,k) = (phi(c),k).
       Case B, F_00(e) = (t1,0) in orbit 0: chain on F_00 along orbit-0 values (t1 minimal in its Aut-orbit, then
       F_00(t1) = (t2,0) with t2 minimal under Stab(t1), ...); applying phi first and re-gauging afterwards keeps
       both normal forms (the gauge does not touch orbit-0 values of F_00).
       Case A, F_00(e) in orbit 1: then F_00(e) = (e,1) by the gauge rule, every phi keeps it, and the chain runs on
       the G-components of F_10 from e (F'_10(t) = psi(F_10(phi^-1 t)), phi in Stab(prefix) fixes the prefix).
    closed_ok=False adds: orbit 0 is not a submagma (some F_00(t) in orbit 1).  Valid when no Cayley-type model of
       order m exists (the one-orbit sweep), or for a smallest model (no proper submagmas)."""
    import sys as _s
    _s.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley")
    from cayley_v6 import automorphisms_capped
    from collections import deque
    n = 2 * m
    F00 = F[0][0]
    # O_t <- "F_00(t) in orbit 1" (used positively below, so O_t -> OR must hold)
    O = [E.new() for _ in range(m)]
    for t in range(m):
        E.cl.append([-O[t]] + [F00[t][m + c] for c in range(m)])
    for t in range(m):
        for c in range(1, m):
            E.cl.append([-F00[t][m + c]] + [O[t2] for t2 in range(t)])
    if not closed_ok:
        E.cl.append([F00[t][m + c] for t in range(m) for c in range(m)])
    auts = automorphisms_capped(MUL, autcap)
    # case B: chain on F_00 restricted to orbit-0 values; prefix literals F00[t_{k-1}][t_k] (orbit 0)
    q = deque([([0], [], auts, 8)])
    nodes = 0
    while q and nodes < nodecap:
        prefix, lits, A, d = q.popleft()
        nodes += 1
        if d == 0 or len(A) <= 1:
            continue
        last = prefix[-1]
        reps = sorted(set(min(phi[g] for phi in A) for g in range(m)))
        for v in range(m):
            if v not in reps:
                E.cl.append([-l for l in lits] + [-F00[last][v]])
        for v in reps:
            if v in prefix:
                continue
            A2 = [phi for phi in A if phi[v] == v]
            if len(A2) > 1:
                q.append((prefix + [v], lits + [F00[last][v]], A2, d - 1))
    # case A: F_00(e) = (e,1); chain on G-components of F_10; D[t][c] <- F10[t][c] or F10[t][m+c]
    F10 = F[1][0]
    caseA = F00[0][m + 0]
    D = [[E.new() for _ in range(m)] for _ in range(m)]
    for t in range(m):
        for c in range(m):
            E.cl.append([-F10[t][c], D[t][c]])
            E.cl.append([-F10[t][m + c], D[t][c]])
    q = deque([([0], [caseA], auts, 8, True)])
    nodes2 = 0
    while q and nodes2 < nodecap:
        prefix, lits, A, d, first = q.popleft()
        nodes2 += 1
        if d == 0 or len(A) <= 1:
            continue
        last = prefix[-1]
        reps = sorted(set(min(phi[g] for phi in A) for g in range(m)))
        for v in range(m):
            if v not in reps:
                E.cl.append([-l for l in lits] + [-F10[last][v]])
                E.cl.append([-l for l in lits] + [-F10[last][m + v]])
        for v in reps:
            if v in prefix and not (first and v == 0):
                continue
            A2 = [phi for phi in A if phi[v] == v]
            if len(A2) > 1 and v not in prefix:
                q.append((prefix + [v], lits + [D[last][v]], A2, d - 1, False))
    return nodes, nodes2


def decode_table(model, lit, n):
    pos = set(v for v in model if v > 0)
    return [[next(v for v in range(n) if lit(u, w, v) in pos) for w in range(n)] for u in range(n)]


def solve(E, secs, assumptions=()):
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


def invariant_tables(m, MUL, INV, K):
    """brute force: every G-invariant table, as (F-tuple, table)"""
    n = K * m
    keys = [(i, j, t) for i in range(K) for j in range(K) for t in range(m)]
    for vals in itertools.product(range(n), repeat=len(keys)):
        Fv = dict(zip(keys, vals))
        T = [[0] * n for _ in range(n)]
        for u in range(n):
            a, i = u % m, u // m
            for w in range(n):
                b, j = w % m, w // m
                v = Fv[(i, j, MUL[INV[a]][b])]
                c, k = v % m, v // m
                T[u][w] = k * m + MUL[a][c]
        yield vals, T


def selftest():
    from p9 import smallgroups as SG
    from pysat.solvers import Solver
    laws = list(LAWS.values()) + ["x = y*(y*x)", "x = (x*y)*y", "x = y*(x*y)", "x = (y*(x*y))*y",
                                  "x = (y*x)*(z*(y*z))", "x = ((x*y)*z)*(y*z)", "x = y*((x*z)*(y*z))",
                                  "x = (y*(z*x))*(z*y)", "x = ((y*z)*x)*(z*(y*y))", "x = (y*x)*x"]
    groups = [(1, ("Z1", [[0]], [0]))] + [(2, g) for g in SG.groups(2)]
    cases = bad = with_models = 0
    for K in (2, 3):
        for m, (name, MUL, INV) in groups:
            if (K * m) ** (K * K * m) > 3 * 10 ** 6:
                continue
            tabs = list(invariant_tables(m, MUL, INV, K))
            for law in laws:
                E, F, lit, n = encode(law, m, MUL, INV, K)
                s = Solver(name="cadical195", bootstrap_with=E.cl)
                sat_set = set()
                while s.solve():
                    T = decode_table(s.get_model(), lit, n)
                    sat_set.add(tuple(map(tuple, T)))
                    pos = set(v for v in s.get_model() if v > 0)
                    s.add_clause([-x for i in range(K) for j in range(K) for t in range(m)
                                  for x in F[i][j][t] if x in pos])
                s.delete()
                brute = set(tuple(map(tuple, T)) for _, T in tabs if check_law(law, T))
                cases += 1
                with_models += bool(brute)
                if sat_set != brute:
                    bad += 1
                    print("MISMATCH", K, m, name, law, len(sat_set), len(brute), flush=True)
    print(json.dumps({"selftest_cases": cases, "with_models": with_models, "mismatches": bad}), flush=True)
    return bad == 0


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        sys.exit(0 if selftest() else 1)
