"""p9.loopsat2: finite ★★-loops (= finite models of E20911, see p9.loopsat) by SAT, with the centralizer of λ broken,
redundant ★★ propagation clauses, wall-clock-limited solving and cube-and-conquer.  Agent-derived tool, 2026-12-02.

TWO MODES, never mixed (a defect found on 2026-12-02 22:4x: the first version put the ★-loop's (★0) and the ★★-loop's
triangle into ONE CNF.  The report (runs9/night/E20911deep/REPORT.md, section 2(c)) shows that the ★-loop M of a model
and its derived ★★-loop P = M' are DIFFERENT loops, equal iff CIP.  The conjunction asks for ONE loop that is both a
★-loop and a ★★-loop; that is not known to follow from E20911 (Prover9, 60 s each, runs9/loopsat2/p9chk: no proof of
★ ⇒ z∘λz = ρz, none of ★ ⇒ ★★), so its UNSAT answers (orders 17-19, all < 1 s) say nothing about E20911.  Void.)
 mode M: the ★-loop of p9.loopsat, encoded by p9.loopsat.encode() itself (Latin, λ canonical, u∘u = λ²u,
         λ³u∘u = λu, (★)), plus the symmetry breaking below.
 mode P: the ★★-loop: Latin, λ canonical, u·u = λ²u, u·λu = ρu (★★ at x = e, x = u), and the ★★ triangle as
         "two edges give the third" clauses: for all z, x, a, b
             z·x=a ∧ z·a=b ⇒ b·λz=x ;  z·x=a ∧ b·λz=x ⇒ z·a=b ;  z·a=b ∧ b·λz=x ⇒ z·x=a     (R_{λz} = L_z^{-2}).
         λ has no cycle of length 1..4 in any ★★-loop (2026-12-02 21:17 entry), and M, P have the same λ.
 Each mode alone is complete for finite E20911 models of order n (M: x*y = x∘ρy; P: x*y = y\\x).
 2. symmetry breaking for C(λ), the relabellings that commute with λ (they keep λ canonical, so they map models to
    models).  Cycles are listed as in p9.loopsat; cycle 1 = (f1 .. f1+L1-1), k = an offset with (x, λ^k x) not forced.
    (a) δ(x) = offset of x∘λ^k(x) inside cycle 1, or OUT = L1 if that value lies outside cycle 1;  δ(f1) <= δ(x) for all
        x in cycle 1.  Rotating cycle 1 alone shifts δ cyclically, so some rotation satisfies (a).
    (b) block B = cycle1 x cycle1 (row-major).  For every other cycle j: the first cell of B whose value lies in cycle j
        holds the first element of cycle j.  Rotating cycle j alone fixes B's cells and δ and rotates those values.
    (c) cycles j < j' (both != cycle 1) of equal length: if a value of cycle j' occurs in B, a value of cycle j occurs
        in an earlier cell of B.  Swapping two equal cycles fixes B's cells and δ.
    Normalise in the order (a), then (c), then (b): later steps do not undo earlier ones.  Checked by `selftest`: for
    random solutions of a satisfiable relative (loops with λ fixed, no ★), the whole C(λ)-orbit is generated and some
    member must satisfy the clauses.
 3. cube-and-conquer over the free cells of row f1, conflict-budget chunks with a wall clock (pysat's interrupt() does
    not stop CaDiCaL in this build), one CNF per worker process.

  python -m p9.loopsat2 selftest
  python -m p9.loopsat2 one --n 19 --cycles 19 [--secs 600] [--workers 8] [--depth 2]
  python -m p9.loopsat2 order --n 20 --workers 16 --secs 900 --out runs9/loopsat2/n20.jsonl
A model found is checked independently (p9.loopsat.check_loop_star and the raw E20911 law on the decoded magma)
before anything is said; it is a CANDIDATE (rules A2/A7).
Human-written machinery (rule A1): Claude, lab agent.  No model weights.
"""
import argparse
import itertools
import json
import os
import random
import resource
import sys
import time

from p9 import loopsat as LS


def cycles_of(n, cycles):
    out, s = [], 1
    for L in cycles:
        out.append(list(range(s, s + L)))
        s += L
    assert s == n
    return out


FORCED_OFFSETS = {"M": (0, -1, -3),                       # x∘x, x∘ρx = e, λ³u∘u = λu   (p9.loopsat's ★-loop)
                  "P": (0, -1, 1),                        # x·x, x·ρx = e, x·λx = ρx    (★★-loop)
                  "MP": (0, -1, 1),                       # SB acts on P's table
                  None: (0, -1)}


def offset_k(L, mode="P"):
    """an offset k such that the cell (x, λ^k x) of an L-cycle element is not a forced cell (any k is SOUND for the
    symmetry breaking; a forced cell only makes it useless)."""
    forced = {f % L for f in FORCED_OFFSETS[mode]}
    for k in range(1, L):
        if k % L not in forced:
            return k
    return None


class Enc:
    def __init__(self, n):
        self.n = n
        self.nv = n * n * n
        self.clauses = []

    def X(self, a, b, c):
        return 1 + (a * self.n + b) * self.n + c

    def new(self):
        self.nv += 1
        return self.nv


def base_clauses(E, lam, star=True):
    """Latin square + identity; star=True adds p9.loopsat's forced cells and (★0) and the new ★★ clauses."""
    n = E.n
    X = E.X
    cl = E.clauses
    rho = [0] * n
    for u in range(n):
        rho[lam[u]] = u
    fixed = {}

    def fix(a, b, c):
        if fixed.get((a, b), c) != c:
            raise ValueError(f"conflicting forced cells at {(a, b)}: {fixed[(a, b)]} vs {c}")
        fixed[(a, b)] = c
    for b in range(n):
        fix(0, b, b)
    for a in range(n):
        fix(a, 0, a)
    for u in range(1, n):
        fix(lam[u], u, 0)                                   # λ(u)∘u = e (definition of λ)
    if star:                                                # facts of the ★★-loop P (derived from ★★ only)
        sq = [lam[lam[u]] for u in range(n)]
        for u in range(1, n):
            fix(u, u, sq[u])                                # u·u = λ²u   ((u·u)·λu = e by ★★ at x = e)
            fix(u, lam[u], rho[u])                          # u·λu = ρu   (★★ at x = u)
    for a in range(n):
        for b in range(n):
            cl.append([X(a, b, c) for c in range(n)])
            for c1 in range(n):
                for c2 in range(c1 + 1, n):
                    cl.append([-X(a, b, c1), -X(a, b, c2)])
    for a in range(n):
        for c in range(n):
            cl.append([X(a, b, c) for b in range(n)])
            for b1 in range(n):
                for b2 in range(b1 + 1, n):
                    cl.append([-X(a, b1, c), -X(a, b2, c)])
    for b in range(n):
        for c in range(n):
            cl.append([X(a, b, c) for a in range(n)])
            for a1 in range(n):
                for a2 in range(a1 + 1, n):
                    cl.append([-X(a1, b, c), -X(a2, b, c)])
    for (a, b), c in fixed.items():
        cl.append([X(a, b, c)])
    if star:
        triangle_clauses(E, lam)                           # ★★ triangle x -L_z-> a -L_z-> b -R_{λz}-> x
    return fixed


def triangle_clauses(E, mu):
    """R_{mu(z)} = L_z^{-2} as 'two edges give the third' clauses (mu = λ gives ★★)."""
    n, X, cl = E.n, E.X, E.clauses
    for z in range(n):
        lz = mu[z]
        for x in range(n):
            for a in range(n):
                e1 = X(z, x, a)
                for b in range(n):
                    e2 = X(z, a, b)
                    e3 = X(b, lz, x)
                    cl.append([-e1, -e2, e3])
                    cl.append([-e1, -e3, e2])
                    cl.append([-e2, -e3, e1])


def sb_clauses(E, cycles, mode="P"):
    """symmetry-breaking clauses (a), (b), (c) of the module docstring."""
    n = E.n
    X = E.X
    cl = E.clauses
    C = cycles_of(n, cycles)
    lam = LS.canonical_lambda(n, cycles)

    def lamk(x, k):
        for _ in range(k):
            x = lam[x]
        return x
    c1 = C[0]
    L1 = len(c1)
    f1 = c1[0]
    pos1 = {x: i for i, x in enumerate(c1)}
    k = offset_k(L1, mode)
    if k is not None:                                       # (a)
        def delta(x, v):
            return (pos1[v] - pos1[x]) % L1 if v in pos1 else L1
        for x in c1[1:]:
            for v1 in range(n):
                d1 = delta(f1, v1)
                for v2 in range(n):
                    if d1 > delta(x, v2):
                        cl.append([-X(f1, lamk(f1, k), v1), -X(x, lamk(x, k), v2)])
    cells = [(r, c) for r in c1 for c in c1]               # block B, row-major
    P = {}
    for j in range(1, len(C)):                              # (b)
        S = C[j]
        P[j] = [E.new() for _ in cells]
        for t, (r, c) in enumerate(cells):
            prev = [P[j][t - 1]] if t > 0 else []
            cl.append([-P[j][t]] + prev + [X(r, c, v) for v in S])
            for v in S[1:]:
                cl.append([-X(r, c, v)] + prev)
    for j in range(1, len(C) - 1):                          # (c)
        if len(C[j]) == len(C[j + 1]):
            for t, (r, c) in enumerate(cells):
                prev = [P[j][t - 1]] if t > 0 else []
                for v in C[j + 1]:
                    cl.append([-X(r, c, v)] + prev)
    return k


def lex_sb_clauses(E, cycles, fixed, max_sigma=None, max_pos=None, seed=0):
    """(2026-12-03 01:1x) LEX-LEADER symmetry breaking on ROW f1, replacing (a)-(c) (never combined with them).
    Measured before (runs at 00:59): (a)-(c) leave 4-11 members of every C(λ)-orbit (|C| 72-750).
    For every σ in C(λ) other than the identity: row f1 of T <=_lex row f1 of σ(T), where σ(T)[a][b] = σ(T[σ⁻¹a][σ⁻¹b]), so row f1 of
    σ(T) is row u = σ⁻¹(f1) of T, relabelled.  Positions = the free columns of row f1 in increasing order (the forced
    columns 0, f1, λf1, ρf1 of row f1 tie with the forced columns of row u because σ commutes with λ).
    SOUND: in every orbit the member whose row f1 is lex-least satisfies every constraint, and C(λ) maps models to
    models.  Encoding per σ: e_1 = true; e_j -> (A_j >= t -> B_j >= t) for all t (A_j >= t is the shared order
    variable G[j][t] <-> OR_{v>=t} X(f1,b_j,v)); e_{j+1} -> e_j and e_{j+1} -> A_j = B_j (soundness: e only when
    equal so far); e_j & A_j = B_j = v -> e_{j+1} (strength).
    ANY SUBSET of these constraints is sound (the lex-least member satisfies all of them): max_sigma keeps a fixed
    pseudo-random subset of C(λ) (seeded), max_pos compares only the first max_pos free columns.  Reason (01:3x):
    with all 1,295 σ of (6,6,6) at order 19 the clause overhead made the solve 5x slower; (9,9), (18) were 1.9x faster."""
    n, X, cl = E.n, E.X, E.clauses
    f1 = 1
    cols = [b for b in range(n) if (f1, b) not in fixed]
    G = {}
    for j, b in enumerate(cols):
        for t in range(1, n):
            g = E.new()
            G[(j, t)] = g
            cl.append([-g] + [X(f1, b, v) for v in range(t, n)])
            for v in range(t, n):
                cl.append([-X(f1, b, v), g])
    ident = list(range(n))
    count = 0
    sigmas = [g for g in centralizer(n, cycles) if g != ident]
    if max_sigma is not None and len(sigmas) > max_sigma:
        random.Random(seed).shuffle(sigmas)
        sigmas = sigmas[:max_sigma]
    if max_pos is not None:
        cols = cols[:max_pos]
    for s in sigmas:
        si = [0] * n
        for x in range(n):
            si[s[x]] = x
        u = si[f1]
        e_prev = None                                       # None = true
        for j, b in enumerate(cols):
            cu = si[b]
            assert (u, cu) not in fixed, "forced cells of row f1 and row u do not correspond"
            pre = [] if e_prev is None else [-e_prev]
            for t in range(1, n):                           # A >= t  ->  B >= t
                cl.append(pre + [-G[(j, t)]] + [X(u, cu, si[w]) for w in range(t, n)])
            if j == len(cols) - 1:
                break
            e = E.new()
            if e_prev is not None:
                cl.append([-e, e_prev])
            for v in range(n):
                cl.append([-e, -X(f1, b, v), X(u, cu, si[v])])
                cl.append(pre + [-X(f1, b, v), -X(u, cu, si[v]), e])
            e_prev = e
        count += 1
    return count


def build(n, cycles, mode="P", sb=True):
    """mode "M": the ★-loop M of p9.loopsat (its encode() verbatim: Latin, forced cells, (★)); mode "P": the ★★-loop
    P = M' (report section 2(c)): Latin, λ, u·u = λ²u, u·λu = ρu, the ★★ triangle.  M and P are DIFFERENT loops of the
    same E20911 model (P = M iff CIP), so their identities must never be mixed in one CNF.  Each mode alone is complete
    for finite E20911 models of order n."""
    lam = LS.canonical_lambda(n, cycles)
    E = Enc(n)
    if mode == "M":
        C, fixed = LS.encode(n, lam)
        assert C.nv == E.nv and all(C.X(a, b, c) == E.X(a, b, c) for a in (0, n - 1) for b in (0, n - 1) for c in (0, n - 1))
        E.clauses = C.clauses
    elif mode == "P":
        fixed = base_clauses(E, lam, star=True)
    elif mode == "MP":
        # P's CNF on P's variables, PLUS p9.loopsat's CNF for M moved onto P's variables through the bijection
        #   M[a][b] = c  <=>  P[λb][c] = a        (y·w = w /_M ρ(y), report §2(c); same λ in M and P)
        # Sound: every finite model has both loops, linked by this map (unlike the void 22:2x CNF, which put M's
        # identities on P's table itself).  Complete: it is P's CNF plus consequences.
        fixed = base_clauses(E, lam, star=True)
        C, fixedM = LS.encode(n, lam)
        assert C.nv == n * n * n
        mp = [0] * (n * n * n + 1)
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    mp[C.X(a, b, c)] = E.X(lam[b], c, a)
        for (a, b), c in fixedM.items():                   # M's forced cells must agree with P's (sanity check)
            y, w, x = lam[b], c, a
            if fixed.get((y, w), x) != x:
                raise AssertionError(f"M/P forced cells disagree at P{(y, w)}: {fixed[(y, w)]} vs {x}")
        for cl in C.clauses:
            E.clauses.append([mp[l] if l > 0 else -mp[-l] for l in cl])
    elif mode == "LOOP":
        # CONTROL ONLY (scheduler tests): loops with λ canonical and no ★★ - satisfiable; selftest part 1 checks that
        # sb_clauses(.., "P") is sound for exactly this family.  Never used for E20911 results.
        fixed = base_clauses(E, lam, star=False)
    else:
        raise ValueError(mode)
    nosub = int(os.environ.get("LOOPSAT2_NOSUB", "0") or 0)
    if nosub and mode in ("P", "MP"):
        # 02:5x (agent-derived): a finite subset S containing e and closed under · is a subloop (translations are
        # injective, S is finite), it is lambda-closed, and it is itself a ★★-loop.  If no nontrivial ★★-loop of order
        # |S| exists (|S| <= nosub <= the proven bound), S is not closed: some a·b with a, b in S lies outside S.
        # Candidates S = {e} + any proper union of λ-cycles.  Sound only with nosub <= the bound already proved.
        Cy = cycles_of(n, cycles)
        for k in range(1, len(Cy)):
            for comb in itertools.combinations(range(len(Cy)), k):
                S = [0] + [v for i in comb for v in Cy[i]]
                if 2 <= len(S) <= nosub and len(S) < n:
                    Ss = set(S)
                    E.clauses.append([E.X(a, b, v) for a in S for b in S for v in range(n) if v not in Ss])
    if isinstance(sb, str) and sb.startswith("lex"):          # "lex", "lex:MAX_SIGMA:MAX_POS" (empty = no cap)
        parts = sb.split(":") + ["", ""]
        lex_sb_clauses(E, cycles, fixed, max_sigma=int(parts[1]) if parts[1] else None,
                       max_pos=int(parts[2]) if parts[2] else None)
    elif sb:
        sb_clauses(E, cycles, "P" if mode == "LOOP" else mode)
    return E, lam, fixed


def centralizer(n, cycles):
    """all permutations of 0..n-1 that fix 0 and commute with the canonical λ (rotations of cycles, swaps of equal
    cycles with aligned starts)."""
    C = cycles_of(n, cycles)
    bylen = {}
    for i, c in enumerate(C):
        bylen.setdefault(len(c), []).append(i)
    groups = list(bylen.values())
    perms_of_groups = [list(itertools.permutations(g)) for g in groups]
    rots = [range(len(c)) for c in C]
    out = []
    for choice in itertools.product(*perms_of_groups):
        target = {}
        for g, pg in zip(groups, choice):
            for src, dst in zip(g, pg):
                target[src] = dst
        for r in itertools.product(*rots):
            s = list(range(n))
            for i, c in enumerate(C):
                d = C[target[i]]
                L = len(c)
                for p, x in enumerate(c):
                    s[x] = d[(p + r[i]) % L]
            out.append(s)
    return out


def relabel(T, s):
    n = len(T)
    U = [[None] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            U[s[x]][s[y]] = s[T[x][y]]
    return U


def decode(E, model):
    n = E.n
    ms = set(v for v in model if v > 0)
    return [[next(c for c in range(n) if E.X(a, b, c) in ms) for b in range(n)] for a in range(n)]


# ------------------------------------------------------------------------------------------------------- self-test
def selftest():
    from pysat.solvers import Solver
    ok = True
    rng = random.Random(7)
    # 1. soundness of the symmetry breaking on a satisfiable relative (loops with λ fixed, no ★)
    for n, cycles in ((8, (7,)), (9, (4, 4)), (10, (3, 3, 3)), (11, (5, 5)), (13, (4, 4, 4)), (12, (5, 3, 3)),
                      (14, (6, 4, 3)), (13, (6, 6))):
        Ef = Enc(n)
        lam = LS.canonical_lambda(n, cycles)
        base_clauses(Ef, lam, star=False)
        Es = Enc(n)
        base_clauses(Es, lam, star=False)
        sb_clauses(Es, cycles)
        G = centralizer(n, cycles)
        sf = Solver(name="cadical195", bootstrap_with=Ef.clauses)
        ss = Solver(name="cadical195", bootstrap_with=Es.clauses)
        bad = 0
        hits = 0
        trials = 40
        for t in range(trials):
            # a random solution: random assumptions on a few cells, then solve
            for _ in range(50):
                ass = []
                for _ in range(3):
                    a, b = rng.randrange(1, n), rng.randrange(1, n)
                    ass.append(Ef.X(a, b, rng.randrange(n)))
                if sf.solve(assumptions=ass):
                    break
            else:
                assert sf.solve(), "relative family unexpectedly UNSAT"
            T = decode(Ef, sf.get_model())
            orbit_ok = False
            cnt = 0
            for s in G:
                U = relabel(T, s)
                ass = [Es.X(a, b, U[a][b]) for a in range(n) for b in range(n)]
                if ss.solve(assumptions=ass):
                    orbit_ok = True
                    cnt += 1
            hits += cnt
            if not orbit_ok:
                bad += 1
        sf.delete()
        ss.delete()
        good = bad == 0
        ok &= good
        print(f"{'ok ' if good else 'BAD'} SB soundness n={n} cycles={cycles}: |C(λ)|={len(G)}, {trials} random "
              f"orbits, orbits without an SB member: {bad}, mean SB members per orbit {hits / trials:.2f}", flush=True)
    # 1b. POSITIVE control for the triangle clauses + symmetry breaking: abelian groups of exponent 3 satisfy
    #     R_z = L_z^{-2} (x + z = x - 2z), and their λ = -id is canonical of cycle type 2^((n-1)/2).  Must be SAT
    #     (Z_3, Z_3^2, Z_3^3), and the decoded table must satisfy the identity; with mu = λ (★★ shape) it must be UNSAT
    #     (λ-period 2 is impossible).
    for n in (3, 9):                                       # (27 takes > 10 min: too slow for a self-test)
        cycles = (2,) * ((n - 1) // 2)
        for mu_name in ("id", "lam"):
            E = Enc(n)
            lam = LS.canonical_lambda(n, cycles)
            base_clauses(E, lam, star=False)
            mu = list(range(n)) if mu_name == "id" else lam
            triangle_clauses(E, mu)
            sb_clauses(E, cycles)
            s = Solver(name="cadical195", bootstrap_with=E.clauses)
            r = s.solve()
            detail = ""
            if r:
                T = decode(E, s.get_model())
                viol = sum(1 for z in range(n) for x in range(n) if T[T[z][T[z][x]]][mu[z]] != x)
                lat = all(sorted(row) == list(range(n)) for row in T)
                detail = f" decoded: latin={lat}, violations of R_mu(z)=L_z^-2: {viol}"
                r = r and viol == 0 and lat
            s.delete()
            want = mu_name == "id"
            good = bool(r) == want
            ok &= good
            print(f"{'ok ' if good else 'BAD'} control n={n} mu={mu_name}: {'SAT' if r else 'UNSAT'} (want "
                  f"{'SAT' if want else 'UNSAT'}){detail}", flush=True)
    # 2. agreement with the known results: no ★★-loop of order 6..14 (p9.loopsat, Vampire FMB)
    for mode in ("M", "P", "MP"):
        for n in range(6, 15):
            for cycles in LS.partitions(n - 1, 5):
                r = run_one(n, cycles, secs=300, workers=0, depth=0, quiet=True, mode=mode)
                good = r["status"] == "UNSAT"
                ok &= good
                print(f"{'ok ' if good else 'BAD'} mode {mode} n={n} cycles={cycles}: {r['status']} {r['secs']} s",
                      flush=True)
    print("SELFTEST", "PASSED" if ok else "FAILED", flush=True)
    return ok


# ------------------------------------------------------------------------------------------------------- solving
_W = {}


def _init(n, cycles, memgb, mode="P", sb=True):
    if memgb:
        lim = int(memgb * 1024 ** 3)
        resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
    from pysat.solvers import Solver
    E, lam, fixed = build(n, tuple(cycles), mode, sb=sb)
    s = Solver(name="cadical195", bootstrap_with=E.clauses)
    nvars, ncl = E.nv, len(E.clauses)
    E.clauses = None
    _W.update(E=E, s=s, lam=lam, fixed=fixed, n=n, cycles=tuple(cycles), nvars=nvars, ncl=ncl)


def _solve_cube(args):
    cube, secs = args
    E, s = _W["E"], _W["s"]
    t0 = time.time()
    ass = [E.X(a, b, c) for (a, b, c) in cube]
    r = None
    while True:
        s.conf_budget(20000)
        r = s.solve_limited(assumptions=ass)
        if r is not None or time.time() - t0 > secs:
            break
    dt = round(time.time() - t0, 1)
    if r is None:
        return {"cube": cube, "status": "SPLIT", "secs": dt}
    if r is False:
        return {"cube": cube, "status": "UNSAT", "secs": dt}
    T = decode(E, s.get_model())
    return {"cube": cube, "status": "SAT", "secs": dt, "table": T}


def free_cells_row(n, cycles, fixed):
    f1 = 1
    return [(f1, c) for c in range(1, n) if (f1, c) not in fixed]


def extend(cube, cell, n):
    used = {c for (a, b, c) in cube if a == cell[0]}
    return [cube + [(cell[0], cell[1], v)] for v in range(n) if v not in used]


def check_model(T, mode="P"):
    """independent checks of a decoded table: Latin + identity, then the raw law E20911 on the magma of the mode
    (M: x*y = x∘ρ(y), p9.loopsat; P: x*y = y\\x, report section 3)."""
    from p9 import fmsat as F
    n = len(T)
    latin = all(sorted(row) == list(range(n)) for row in T) and all(sorted(T[a][b] for a in range(n)) == list(range(n))
                                                                    for b in range(n))
    ident = all(T[0][b] == b and T[b][0] == b for b in range(n))
    if mode == "LOOP":
        return {"latin": latin, "identity": ident, "mode": mode}
    if mode == "M":
        mag = LS.magma_of_loop(T)                          # (mode MP decodes P's table: the else branch)
    else:
        ld = [[next(z for z in range(n) if T[x][z] == y) for y in range(n)] for x in range(n)]
        mag = [[ld[y][x] for y in range(n)] for x in range(n)]
    law_ok, cex = F.check_law(mag, "x = (y*y)*(((z*x)*x)*z)")
    return {"latin": latin, "identity": ident, "E20911": bool(law_ok), "mode": mode}


def run_one(n, cycles, secs=600, workers=8, depth=2, quiet=False, log=None, memgb=3.0, maxdepth=6, mode="P", sb=True):
    """decide one cycle type by cube-and-conquer; returns {"status": UNSAT|SAT|OPEN, ...}"""
    from multiprocessing import get_context
    t0 = time.time()
    if workers == 0:                                       # single process, no cubes
        _init(n, cycles, 0, mode, sb)
        r = _solve_cube(([], secs))
        st = {"UNSAT": "UNSAT", "SAT": "SAT", "SPLIT": "OPEN"}[r["status"]]
        out = {"n": n, "cycles": list(cycles), "mode": mode, "sb": sb, "status": st, "secs": round(time.time() - t0, 1)}
        if st == "SAT":
            out["table"] = r["table"]
            out["check"] = check_model(r["table"], mode)
        _W.get("s") and _W["s"].delete()
        _W.clear()
        return out
    E, lam, fixed = build(n, tuple(cycles), mode, sb=sb)
    cells = free_cells_row(n, cycles, fixed)
    del E
    cubes = [[]]
    for d in range(depth):
        cubes = [c2 for c in cubes for c2 in extend(c, cells[d], n)]
    ctx = get_context("fork")
    todo = [(c, secs) for c in cubes]
    level = depth
    stats = {"UNSAT": 0, "SPLIT": 0, "SAT": 0}
    found = None
    with ctx.Pool(workers, initializer=_init, initargs=(n, tuple(cycles), memgb, mode, sb)) as pool:
        while todo and level <= maxdepth and found is None:
            nxt = []
            for r in pool.imap_unordered(_solve_cube, todo):
                stats[r["status"]] += 1
                if log:
                    log({k: r[k] for k in ("cube", "status", "secs")} | {"n": n, "cycles": list(cycles), "level": level})
                if r["status"] == "SAT":
                    found = r
                    pool.terminate()
                    break
                if r["status"] == "SPLIT":
                    if level < len(cells):
                        nxt += [(c2, secs) for c2 in extend(r["cube"], cells[level], n)]
            if not quiet:
                print(f"  n={n} {cycles} level {level}: {stats} next {len(nxt)} ({time.time() - t0:.0f} s)", flush=True)
            todo = nxt
            level += 1
    out = {"n": n, "cycles": list(cycles), "mode": mode, "sb": sb, "secs": round(time.time() - t0, 1), "stats": stats}
    if found is not None:
        out["status"] = "SAT"
        out["table"] = found["table"]
        out["check"] = check_model(found["table"], mode)
    else:
        out["status"] = "UNSAT" if not todo else "OPEN"
        out["open_cubes"] = len(todo)
    return out



# ------------------------------------------------------------------------------- dynamic cube scheduler (23:3x)
# Why (2026-12-02 23:2x, measured on order 20): the level-synchronous run_one waits for the hardest cube of a level, so
# 14-39 % of the 18 workers were busy on 8 of 10 types and every type's wall time equalled its single hardest cube.
# run_one_dyn keeps exactly W cubes in flight from a queue (no level barrier) and SPLITS A RUNNING CUBE EARLY when a
# worker is idle and the queue is empty: a shared counter tells the workers how many workers are starving; a cube that
# has run split_min * 2^(depth - base depth) seconds then returns SPLIT and its children (the same extend() as
# run_one) go to the queue.  The cube tree and its completeness are unchanged; only the timing of splits differs.
# Accounting is asserted: every cube created is finished exactly once (UNSAT, SPLIT or SAT).
_STARVE = None


def _init_dyn(n, cycles, memgb, mode, sb, starve):
    global _STARVE
    _STARVE = starve
    _init(n, cycles, memgb, mode, sb)


def _solve_cube_dyn(args):
    cube, secs, split_min, can_split = args
    E, s = _W["E"], _W["s"]
    t0 = time.time()
    ass = [E.X(a, b, c) for (a, b, c) in cube]
    why = None
    while True:
        s.conf_budget(20000)
        r = s.solve_limited(assumptions=ass)
        if r is not None:
            break
        if can_split:
            el = time.time() - t0
            if el > secs:
                why = "limit"
                break
            if el > split_min and _STARVE.value > 0:
                why = "starve"
                break
    dt = round(time.time() - t0, 1)
    if r is None:
        return {"cube": cube, "status": "SPLIT", "secs": dt, "why": why}
    if r is False:
        return {"cube": cube, "status": "UNSAT", "secs": dt}
    T = decode(E, s.get_model())
    return {"cube": cube, "status": "SAT", "secs": dt, "table": T}


def run_one_dyn(n, cycles, secs=900, workers=8, depth=2, quiet=False, log=None, memgb=3.0, split_min=10.0, mode="P",
                sb=True, progress_s=120):
    """decide one cycle type by cube-and-conquer with dynamic early splitting; returns {"status": UNSAT|SAT, ...}"""
    import collections
    import queue
    from multiprocessing import get_context
    t0 = time.time()
    E, lam, fixed = build(n, tuple(cycles), mode, sb=sb)
    cells = free_cells_row(n, cycles, fixed)
    del E
    cubes = [[]]
    for d in range(depth):
        cubes = [c2 for c in cubes for c2 in extend(c, cells[d], n)]
    ctx = get_context("fork")
    starve = ctx.Value("i", 0, lock=False)
    pending = collections.deque(cubes)
    created = len(cubes)
    finished = 0
    results = queue.Queue()
    inflight = 0
    stats = {"UNSAT": 0, "SPLIT": 0, "SAT": 0}
    why = collections.Counter()
    maxlev = depth
    found = None

    def task(c):
        return (c, secs, split_min * 2 ** (len(c) - depth), len(c) < len(cells))
    with ctx.Pool(workers, initializer=_init_dyn, initargs=(n, tuple(cycles), memgb, mode, sb, starve)) as pool:
        last = time.time()
        while (pending or inflight) and found is None:
            while pending and inflight < workers:
                pool.apply_async(_solve_cube_dyn, (task(pending.pop()),), callback=results.put,
                                 error_callback=lambda e: results.put({"error": repr(e)}))
                inflight += 1
            starve.value = (workers - inflight) if not pending else 0
            try:
                r = results.get(timeout=1.0)
            except queue.Empty:
                continue
            inflight -= 1
            if "error" in r:
                pool.terminate()
                raise RuntimeError(f"worker error: {r['error']}")
            finished += 1
            stats[r["status"]] += 1
            lev = len(r["cube"])
            maxlev = max(maxlev, lev)
            if log:
                log({k: r[k] for k in ("cube", "status", "secs")} | {"why": r.get("why"), "n": n, "cycles": list(cycles),
                                                                     "level": lev, "sched": "dyn"})
            if r["status"] == "SAT":
                found = r
                pool.terminate()
                break
            if r["status"] == "SPLIT":
                why[r["why"]] += 1
                kids = extend(r["cube"], cells[lev], n)
                created += len(kids)
                pending.extend(kids)
            if not quiet and time.time() - last > progress_s:
                last = time.time()
                print(f"  n={n} {cycles} dyn: {stats} pending {len(pending)} inflight {inflight} maxlevel {maxlev} "
                      f"({time.time() - t0:.0f} s)", flush=True)
    out = {"n": n, "cycles": list(cycles), "mode": mode, "sb": sb, "secs": round(time.time() - t0, 1), "stats": stats,
           "sched": "dyn", "split_why": dict(why), "maxlevel": maxlev, "cubes_created": created}
    if found is not None:
        out["status"] = "SAT"
        out["table"] = found["table"]
        out["check"] = check_model(found["table"], mode)
    else:
        assert not pending and inflight == 0 and finished == created, (len(pending), inflight, finished, created)
        out["status"] = "UNSAT"
    if not quiet:
        print(f"  n={n} {cycles} dyn done: {out['status']} {stats} split_why {dict(why)} maxlevel {maxlev} "
              f"({out['secs']} s)", flush=True)
    return out


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["selftest", "one", "order"])
    ap.add_argument("--n", type=int, default=19)
    ap.add_argument("--cycles", default="")
    ap.add_argument("--secs", type=float, default=600)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--maxdepth", type=int, default=6)
    ap.add_argument("--memgb", type=float, default=3.0)
    ap.add_argument("--out", default=None)
    ap.add_argument("--mode", default="P", choices=["M", "P", "MP"])
    a = ap.parse_args(argv)
    if a.cmd == "selftest":
        sys.exit(0 if selftest() else 1)
    outf = open(a.out, "a") if a.out else None

    def log(rec):
        if outf:
            outf.write(json.dumps(rec) + "\n")
            outf.flush()
    if a.cmd == "one":
        cycles = tuple(int(x) for x in a.cycles.split(","))
        r = run_one(a.n, cycles, a.secs, a.workers, a.depth, log=log, memgb=a.memgb, maxdepth=a.maxdepth, mode=a.mode)
        print(json.dumps({k: v for k, v in r.items() if k != "table"}), flush=True)
        log({"result": {k: v for k, v in r.items()}})
        return
    if a.cmd == "order":
        for cycles in LS.partitions(a.n - 1, 5):
            r = run_one(a.n, cycles, a.secs, a.workers, a.depth, log=log, memgb=a.memgb, maxdepth=a.maxdepth,
                        mode=a.mode)
            print(json.dumps({k: v for k, v in r.items() if k != "table"}), flush=True)
            log({"result": r})
            if r["status"] == "SAT":
                print("CANDIDATE FOUND - check:", r.get("check"), flush=True)
                break


if __name__ == "__main__":
    main()
