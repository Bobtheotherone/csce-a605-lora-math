"""p9.affstar (2026-12-03 01:3x): finite ★★-loops of AFFINE type over F_2 (report runs9/night/E20911deep/REPORT.md sec. 4,
its NEXT item (2), never run): P = circle loop of a nonassociative F_2-algebra N = F_2^d, z·x = z + x + zx, zx = β(z,x)
bilinear with structure constants c[i][j][k].  A minimal counterexample of order 2^d whose (primitive) multiplication
group is of affine type is such a loop (report sec. 4; p <= 2d is forced there, so p = 2 is never excluded).

Derivation (char 2, hand, this session): L^P_z(x) = z + A_z x with A_z = I + L_z; (L^P_z)²(x) = zz + A_z² x;
R^P_w(y) = w + (I + R_w) y.  So ★★ (R^P_{λz} (L^P_z)² = id) for all x  <=>
   (C4) (I + R_{λz}) A_z² = I        (C5) A_z² λz = zz,
with λz the left inverse: (C7) (I + R_z) λz = z, and P a loop: (C6) I + R_z invertible (A_z invertible follows from C4).
Variables: c (d³ bits), per z != 0: λz (d bits) and Tseitin aux for every matrix entry and product.
CONTROL mode "k1": the identity R^P_z = (L^P_z)⁻¹ instead (linear (I+R_z)A_z = I, constant zz = 0): the zero algebra
satisfies it, so it must be SAT.  Every SAT answer is decoded and the full loop table is checked by brute force
(Latin, ★★ on all z,x, E20911 on the magma x*y = y\\x): a CANDIDATE only (rules A2/A7).
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import itertools
import json
import sys
import time


class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []
        self.T = None

    def new(self):
        self.nv += 1
        return self.nv

    def true(self):
        if self.T is None:
            self.T = self.new()
            self.cl.append([self.T])
        return self.T

    def AND(self, a, b):
        if a is None or b is None:
            return None                                     # None = constant false
        g = self.new()
        self.cl += [[-g, a], [-g, b], [g, -a, -b]]
        return g

    def XOR(self, lits, const=0):
        """a fresh variable equal to XOR(lits) ^ const (lits: variables or None = false); chained in blocks of 3."""
        lits = [l for l in lits if l is not None]
        if not lits:
            return -self.true() if const == 0 else self.true()
        cur = lits[0]
        for l in lits[1:]:
            g = self.new()
            # g = cur xor l
            self.cl += [[-g, cur, l], [-g, -cur, -l], [g, -cur, l], [g, cur, -l]]
            cur = g
        return -cur if const else cur

    def EQ(self, a, val):
        """force literal a to the constant val (0/1)."""
        self.cl.append([a] if val else [-a])


def build(d, mode="star"):
    E = CNF()
    LAM = {}
    c = [[[E.new() for k in range(d)] for j in range(d)] for i in range(d)]
    N = [tuple((v >> i) & 1 for i in range(d)) for v in range(1 << d)]
    for z in N[1:]:
        # L_z[k][j] = sum_i z_i c[i][j][k];  R_z[k][i] = sum_j z_j c[i][j][k];  zz_k = sum_{i,j} z_i z_j c[i][j][k]
        Lz = [[E.XOR([c[i][j][k] for i in range(d) if z[i]]) for j in range(d)] for k in range(d)]
        Rz = [[E.XOR([c[i][j][k] for j in range(d) if z[j]]) for i in range(d)] for k in range(d)]
        zz = [E.XOR([c[i][j][k] for i in range(d) for j in range(d) if z[i] and z[j]]) for k in range(d)]
        A = [[(-Lz[k][j] if k == j else Lz[k][j]) for j in range(d)] for k in range(d)]        # I + L_z
        IR = [[(-Rz[k][i] if k == i else Rz[k][i]) for i in range(d)] for k in range(d)]       # I + R_z
        lam = [E.new() for _ in range(d)]
        LAM[sum(b << i for i, b in enumerate(z))] = lam
        # (C7) (I + R_z) λz = z
        for k in range(d):
            E.EQ(E.XOR([E.AND(IR[k][i], lam[i]) for i in range(d)]), z[k])
        # (C6) I + R_z invertible: (I + R_z) P = I
        P = [[E.new() for _ in range(d)] for _ in range(d)]
        for k in range(d):
            for j in range(d):
                E.EQ(E.XOR([E.AND(IR[k][m], P[m][j]) for m in range(d)]), 1 if k == j else 0)
        if mode == "star":
            B = [[E.XOR([E.AND(A[k][m], A[m][j]) for m in range(d)]) for j in range(d)] for k in range(d)]   # A_z²
            # R_{λz}[k][i] = sum_j λz_j c[i][j][k]
            Rl = [[E.XOR([E.AND(lam[j], c[i][j][k]) for j in range(d)]) for i in range(d)] for k in range(d)]
            IRl = [[(-Rl[k][i] if k == i else Rl[k][i]) for i in range(d)] for k in range(d)]
            # (C4) (I + R_{λz}) B = I
            for k in range(d):
                for j in range(d):
                    E.EQ(E.XOR([E.AND(IRl[k][m], B[m][j]) for m in range(d)]), 1 if k == j else 0)
            # (C5) B λz = zz
            for k in range(d):
                E.cl += [[-x, -y] for x, y in []]
                v = E.XOR([E.AND(B[k][m], lam[m]) for m in range(d)])
                # v == zz[k]
                E.cl += [[-v, zz[k]], [v, -zz[k]]]
        elif mode == "loop":                                 # control: any algebra whose circle operation is a loop
            Q = [[E.new() for _ in range(d)] for _ in range(d)]
            for k in range(d):
                for j in range(d):
                    E.EQ(E.XOR([E.AND(A[k][m], Q[m][j]) for m in range(d)]), 1 if k == j else 0)
        else:                                                # control k1: (I + R_z) A_z = I and zz = 0
            for k in range(d):
                for j in range(d):
                    E.EQ(E.XOR([E.AND(IR[k][m], A[m][j]) for m in range(d)]), 1 if k == j else 0)
                E.cl.append([-zz[k]])
    E.LAM = LAM
    return E, c


class TooMany(Exception):
    pass


def cases(d, max_steps, cap=200000):
    """COMPLETE case split normalising the basis along λ-orbits (rewritten 01:4x after the first version enumerated an
    unbounded tree: 19 GB, killed).  Start e_1 := any nonzero vector; follow o_0 = e_1, o_{t+1} = λ(o_t).  The next point
    is a NEW basis vector (WLOG e_{r+1}: the stabiliser of e_1..e_r in GL(d,2) is transitive outside their span) or a
    vector of the current span that is not yet a λ-image (λ injective) and does not close a cycle of length <= 4 (no
    λ-cycle of length 1..4 in a ★★-loop: NOTEBOOK 2026-12-02 21:17, p9/loopsat2.py header).  When the orbit closes and
    r < d, the next orbit starts at e_{r+1} (WLOG again).  A leaf is reached when r = d (GL(d,2) fully broken up to the
    choice of e_1) or after max_steps λ-values; every model matches at least one leaf.  Raises TooMany past cap
    leaves (no unbounded enumeration).  Leaf = list of (v, w) meaning λ(v) = w in the normalised basis."""
    out = []

    def rec(orbit, start, r, cons, used):
        if r == d or len(cons) >= max_steps:
            out.append(list(cons))
            if len(out) > cap:
                raise TooMany(cap)
            return
        o_t = orbit[-1]
        t = len(orbit) - 1
        nb = 1 << r
        rec(orbit + [nb], start, r + 1, cons + [(o_t, nb)], used | {nb})            # new basis vector
        for w in range(1, 1 << r):
            if w in used:
                continue
            if w == start:
                if t + 1 <= 4:
                    continue
                rec([nb], nb, r + 1, cons + [(o_t, w)], used | {w})                 # closed; next orbit at e_{r+1}
            else:
                rec(orbit + [w], start, r, cons + [(o_t, w)], used | {w})
    rec([1], 1, 1, [], frozenset())
    return out


def normalise(lam, d, max_steps):
    """the leaf a given λ (dict on nonzero ints, any permutation without short cycles) falls into, by the constructive
    procedure the docstring of cases() describes (used by the soundness self-test)."""
    basis = [1]                                      # basis vectors in ORIGINAL coordinates
    def coords(v):                                   # coordinates of v in the current basis, or None if outside span
        r = len(basis)
        for mask in range(1, 1 << r):
            x = 0
            for i in range(r):
                if mask >> i & 1:
                    x ^= basis[i]
            if x == v:
                return mask
        return None
    cons = []
    o, start = 1, 1
    while len(basis) < d and len(cons) < max_steps:
        w = lam[o]
        cw = coords(w)
        if cw is None:
            basis.append(w)
            cons.append((coords(o), 1 << (len(basis) - 1)))
            o = w
        else:
            cons.append((coords(o), cw))
            if w == start:
                if len(basis) < d:
                    nxt = next(v for v in range(1, 1 << d) if coords(v) is None)
                    basis.append(nxt)
                    o = start = nxt
            else:
                o = w
    return cons


def selftest(d=4, max_steps=6, trials=3000, seed=1):
    import random
    rg = random.Random(seed)
    leaves = set(tuple(l) for l in cases(d, max_steps))
    n = (1 << d) - 1
    bad = 0
    for _ in range(trials):
        while True:                                  # random permutation of 1..n without cycles of length <= 4
            p = list(range(1, n + 1))
            rg.shuffle(p)
            lam = {i + 1: p[i] for i in range(n)}
            ok = True
            for v in range(1, n + 1):
                x, L = lam[v], 1
                while x != v:
                    x, L = lam[x], L + 1
                if L <= 4:
                    ok = False
                    break
            if ok:
                break
        e1 = rg.randrange(1, n + 1)                  # also randomise the starting vector via a relabelling
        cons = normalise(lam if e1 == 1 else {v: _sw(lam[_sw(v, e1)], e1) for v in lam}, d, max_steps)   # conjugate
        if tuple(cons) not in leaves:
            bad += 1
    return len(leaves), bad


def _sw(v, e1):                                      # the transposition 1 <-> e1 on labels (a relabelling, not linear)
    return e1 if v == 1 else (1 if v == e1 else v)


def solve_leaves(d, leaves, secs, mode="star", out=None):
    """one CNF, one solver, every leaf as assumptions (learned clauses are consequences of the base CNF, so they stay
    valid across leaves)."""
    from pysat.solvers import Solver
    E, c = build(d, mode)
    s = Solver(name="cadical195", bootstrap_with=E.cl)
    fo = leaf_writer(out) if out else None
    res = []
    for cons in leaves:
        t0 = time.time()
        assum = []
        for v, w in cons:
            lam = E.LAM[v]
            assum += [lam[i] if (w >> i) & 1 else -lam[i] for i in range(d)]
        r = None
        while True:
            s.conf_budget(20000)
            r = s.solve_limited(assumptions=assum)
            if r is not None or time.time() - t0 > secs:
                break
        out = {"d": d, "cons": cons, "status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r],
               "secs": round(time.time() - t0, 2)}
        if r:
            C = decode(E, c, s.get_model(), d)
            T = loop_table(C, d)
            out["check"] = check(T, mode)
            out["C"] = C
            if out["check"].get("identity_ok"):
                from p9 import loopsat2 as L2
                out["e20911"] = L2.check_model(T, "P")
        res.append(out)
        if fo is not None:
            fo.write(json.dumps(out) + "\n")
            fo.flush()
            if out["status"] != "UNSAT":
                print(json.dumps(out)[:400], flush=True)
    s.delete()
    if fo is not None:
        fo.close()
    return [{"status": r["status"]} for r in res] if fo is not None else res


def control_loop(d=4, max_steps=6, models=12, seed=3):
    """positive control for the assumption machinery (01:4x): in mode "loop" (only the loop axioms, models exist), (i)
    every SAT leaf's decoded table has λ(v) = w for each (v, w) of the leaf; (ii) for random models whose λ has no short
    cycle, the leaf that normalise() assigns is SAT."""
    import random
    from pysat.solvers import Solver
    rg = random.Random(seed)
    leaves = cases(d, max_steps)
    E, c = build(d, "loop")
    s = Solver(name="cadical195", bootstrap_with=E.cl)
    n = 1 << d

    def lam_of(T):
        return {u: next(v for v in range(n) if T[v][u] == 0) for u in range(1, n)}

    nsat = bad_i = 0
    for cons in leaves[:60]:
        assum = [E.LAM[v][i] if (w >> i) & 1 else -E.LAM[v][i] for v, w in cons for i in range(d)]
        if s.solve(assumptions=assum):
            nsat += 1
            T = loop_table(decode(E, c, s.get_model(), d), d)
            lm = lam_of(T)
            if any(lm[v] != w for v, w in cons):
                bad_i += 1
    leafset = set(tuple(l) for l in leaves)
    tried = ok_ii = bad_ii = 0
    for _ in range(400):
        if tried >= models:
            break
        rnd = [E.LAM[v][i] if rg.random() < 0.5 else -E.LAM[v][i] for v in range(1, n) for i in range(d) if rg.random() < 0.15]
        if not s.solve(assumptions=rnd):
            continue
        T = loop_table(decode(E, c, s.get_model(), d), d)
        lm = lam_of(T)
        short = False
        for v in lm:
            x, L = lm[v], 1
            while x != v:
                x, L = lm[x], L + 1
            if L <= 4:
                short = True
        if short:
            continue
        tried += 1
        cons = normalise(lm, d, max_steps)
        assert tuple(cons) in leafset
        assum = [E.LAM[v][i] if (w >> i) & 1 else -E.LAM[v][i] for v, w in cons for i in range(d)]
        if s.solve(assumptions=assum):
            ok_ii += 1
        else:
            bad_ii += 1
    s.delete()
    return {"leaves_tested": min(60, len(leaves)), "sat_leaves": nsat, "decode_mismatch": bad_i,
            "random_models_no_short_cycle": tried, "their_leaf_SAT": ok_ii, "their_leaf_UNSAT(must be 0)": bad_ii}


def _pdeath_init(limit_gb):
    """worker initializer: memory cap, and SIGTERM when the parent dies (02:0x fix: killing the driver left 8 orphan
    workers that had to be found and killed by hand)."""
    import resource, ctypes, signal
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    want = limit_gb * 1024 ** 3
    if hard != resource.RLIM_INFINITY:              # 02:0x fix: never ask for more than the inherited hard limit
        want = min(want, hard)                       # (raising it failed in every worker and the pool respawned them)
    resource.setrlimit(resource.RLIMIT_AS, (want, want))
    try:
        ctypes.CDLL("libc.so.6").prctl(1, signal.SIGTERM)          # PR_SET_PDEATHSIG
    except Exception:
        pass


def done_leaves(out):
    """decided leaves from out and its per-worker files out.w<pid> (OPEN leaves are re-run)."""
    import glob, os
    done = set()
    for f in [out] + glob.glob(out + ".w*"):
        if os.path.exists(f):
            for l in open(f):
                try:
                    r = json.loads(l)
                except ValueError:
                    continue                                          # a torn last line of a killed worker
                if r["status"] in ("UNSAT", "SAT"):
                    done.add(json.dumps(r["cons"]))
    return done


def leaf_writer(out):
    import os
    return open(out + ".w%d" % os.getpid(), "a")


def _chunk_task(a):
    d, leaves, secs, out = a
    return solve_leaves(d, leaves, secs, out=out)


def decode(E, c, model, d):
    s = set(v for v in model if v > 0)
    return [[[1 if c[i][j][k] in s else 0 for k in range(d)] for j in range(d)] for i in range(d)]


def loop_table(C, d):
    n = 1 << d
    def mul(z, x):
        zv = [(z >> i) & 1 for i in range(d)]
        xv = [(x >> i) & 1 for i in range(d)]
        out = 0
        for k in range(d):
            b = zv[k] ^ xv[k]
            for i in range(d):
                if zv[i]:
                    for j in range(d):
                        if xv[j] and C[i][j][k]:
                            b ^= 1
            out |= b << k
        return out
    return [[mul(z, x) for x in range(n)] for z in range(n)]


def check(T, mode="star"):
    n = len(T)
    latin = all(sorted(r) == list(range(n)) for r in T) and all(sorted(T[a][b] for a in range(n)) == list(range(n)) for b in range(n))
    if not latin:
        return {"latin": False}
    lam = [next(v for v in range(n) if T[v][u] == 0) for u in range(n)]
    linv = [[next(v for v in range(n) if T[z][v] == x) for x in range(n)] for z in range(n)]
    if mode == "star":
        ok = all(T[T[z][T[z][x]]][lam[z]] == x for z in range(n) for x in range(n))
    elif mode == "loop":
        ok = True
    else:
        ok = all(T[T[z][x]][z] == x for z in range(n) for x in range(n))
    return {"latin": True, "identity_ok": ok}


def solve(d, mode="star", secs=600, solver="cadical195"):
    from pysat.solvers import Solver
    t0 = time.time()
    E, c = build(d, mode)
    tb = time.time() - t0
    s = Solver(name=solver, bootstrap_with=E.cl)
    r = None
    while True:
        s.conf_budget(50000)
        r = s.solve_limited()
        if r is not None or time.time() - t0 > secs:
            break
    out = {"d": d, "n": 1 << d, "mode": mode, "vars": E.nv, "clauses": len(E.cl), "build_s": round(tb, 1),
           "status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r], "secs": round(time.time() - t0, 1)}
    if r:
        C = decode(E, c, s.get_model(), d)
        T = loop_table(C, d)
        out["check"] = check(T, mode)
        out["C"] = C
        if mode == "star" and out["check"].get("identity_ok"):
            from p9 import loopsat2 as L2
            out["e20911"] = L2.check_model(T, "P")
    s.delete()
    return out


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        for d, ms in ((3, 5), (4, 6), (4, 8), (5, 6)):
            nl, bad = selftest(d, ms, trials=1500)
            print(f"d={d} max_steps={ms}: {nl} leaves, {bad} uncovered random λ (must be 0)", flush=True)
    elif sys.argv[1] == "control":
        print(json.dumps(control_loop(int(sys.argv[2]), int(sys.argv[3]))))
    elif sys.argv[1] == "count":
        d, ms = int(sys.argv[2]), int(sys.argv[3])
        try:
            print(d, ms, len(cases(d, ms)))
        except TooMany as e:
            print(d, ms, "more than", e)
    elif sys.argv[1] == "split":
        d, ms, secs, W, out = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
        done = done_leaves(out)
        leaves = [l for l in cases(d, ms) if json.dumps([list(x) for x in l]) not in done]
        nch = max(1, min(len(leaves), W * 8))
        chunks = [leaves[i::nch] for i in range(nch)]
        print(f"d={d} max_steps={ms}: {len(done)} decided earlier, {len(leaves)} to do in {len(chunks)} chunks, {W} workers", flush=True)
        from multiprocessing import get_context
        t0 = time.time()
        cnt = {}
        with get_context("fork").Pool(W, initializer=_pdeath_init, initargs=(3,)) as pool:
            for rs in pool.imap_unordered(_chunk_task, [(d, ch, secs, out) for ch in chunks if ch]):
                for r in rs:
                    cnt[r["status"]] = cnt.get(r["status"], 0) + 1
                print(f"  {time.strftime('%H:%M:%S')} {cnt} ({time.time() - t0:.0f} s)", flush=True)
        print("done", cnt, f"{time.time() - t0:.0f} s", flush=True)
    else:
        d, mode, secs = int(sys.argv[1]), sys.argv[2], float(sys.argv[3])
        r = solve(d, mode, secs)
        print(json.dumps(r))
