"""p9.affstarp (2026-12-03 01:5x): affine-type ★★-loops over F_p for any prime p (p9.affstar is the F_2-only version).

P = circle loop z·x = z + x + β(z,x) on V = F_p^d, β bilinear with structure constants c[i][j][k] (β(e_i,e_j) =
sum_k c[i][j][k] e_k).  Hand derivation (this session, any characteristic):
  L^P_z x = z + A_z x, A_z = I + L_z;  (L^P_z)² x = z + A_z z + A_z² x;  R^P_w y = w + B_w y, B_w = I + R_w;
  λz = left inverse: (C7) B_z λz = -z, with (C6) B_z invertible;
  ★★ (R^P_{λz}(L^P_z)² = id) <=> (C4) B_{λz} A_z² = I  and  (C5) A_z² λz = -(2z + β(z,z)).
(For p = 2, (C5) reads A_z² λz = β(z,z), as in p9.affstar.)  Encoding: every F_p quantity is one-hot (exactly one of p
literals); sums and products by p² implication clauses plus exactly-one on the result; constants are folded.
Symmetry: the λ-orbit basis split of p9.affstar generalised to F_p (vectors are base-p integers; the span of
e_1..e_r is {0..p^r - 1}; a new basis vector is WLOG p^r).  Every SAT answer is decoded and the loop table checked by
brute force.  Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import sys
import time


class FP:
    def __init__(self, p):
        self.p = p
        self.nv = 0
        self.cl = []

    def _new(self):
        self.nv += 1
        return self.nv

    def var(self):
        x = [self._new() for _ in range(self.p)]
        self.cl.append(list(x))
        for a in range(self.p):
            for b in range(a + 1, self.p):
                self.cl.append([-x[a], -x[b]])
        return ("v", x)

    def const(self, a):
        return ("c", a % self.p)

    def scale(self, x, a):
        a %= self.p
        if x[0] == "c":
            return ("c", x[1] * a % self.p)
        if a == 0:
            return ("c", 0)
        lits = x[1]
        # (a*x)[b] = x[b * a^-1]
        ai = pow(a, self.p - 2, self.p)
        return ("v", [lits[b * ai % self.p] for b in range(self.p)])

    def add(self, x, y):
        p = self.p
        if x[0] == "c" and y[0] == "c":
            return ("c", (x[1] + y[1]) % p)
        if x[0] == "c":
            x, y = y, x
        if y[0] == "c":                                    # shift: (x + k)[b] = x[b - k]
            k = y[1]
            return ("v", [x[1][(b - k) % p] for b in range(p)])
        z = self.var()
        for a in range(p):
            for b in range(p):
                self.cl.append([-x[1][a], -y[1][b], z[1][(a + b) % p]])
        return z

    def mul(self, x, y):
        p = self.p
        if x[0] == "c":
            return self.scale(y, x[1])
        if y[0] == "c":
            return self.scale(x, y[1])
        z = self.var()
        for a in range(p):
            for b in range(p):
                self.cl.append([-x[1][a], -y[1][b], z[1][(a * b) % p]])
        return z

    def lin(self, terms):
        """sum of a list of F_p quantities."""
        acc = ("c", 0)
        for t in terms:
            acc = self.add(acc, t)
        return acc

    def eq_const(self, x, a):
        a %= self.p
        if x[0] == "c":
            if x[1] != a:
                self.cl.append([])                          # constant contradiction: UNSAT
            return
        self.cl.append([x[1][a]])

    def eq(self, x, y):
        if x[0] == "c":
            return self.eq_const(y, x[1])
        if y[0] == "c":
            return self.eq_const(x, y[1])
        for a in range(self.p):
            self.cl.append([-x[1][a], y[1][a]])
            self.cl.append([x[1][a], -y[1][a]])


def digits(v, p, d):
    return [(v // p ** i) % p for i in range(d)]


def matmul(F, X, Y, d):
    return [[F.lin([F.mul(X[k][m], Y[m][j]) for m in range(d)]) for j in range(d)] for k in range(d)]


def matvec(F, X, v, d):
    return [F.lin([F.mul(X[k][m], v[m]) for m in range(d)]) for k in range(d)]


def build(p, d, mode="star", zs=None):
    F = FP(p)
    c = [[[F.var() for k in range(d)] for j in range(d)] for i in range(d)]
    LAM = {}
    one = F.const(1)
    for zi in (zs if zs is not None else range(1, p ** d)):
        z = digits(zi, p, d)
        Lz = [[F.lin([F.scale(c[i][j][k], z[i]) for i in range(d)]) for j in range(d)] for k in range(d)]
        Rz = [[F.lin([F.scale(c[i][j][k], z[j]) for j in range(d)]) for i in range(d)] for k in range(d)]
        A = [[(F.add(Lz[k][j], one) if k == j else Lz[k][j]) for j in range(d)] for k in range(d)]
        B = [[(F.add(Rz[k][i], one) if k == i else Rz[k][i]) for i in range(d)] for k in range(d)]
        lam = [F.var() for _ in range(d)]
        LAM[zi] = lam
        # (C7) B_z λ = -z
        for k, val in enumerate(matvec(F, B, lam, d)):
            F.eq_const(val, -z[k])
        # (C6) B_z invertible
        Pm = [[F.var() for _ in range(d)] for _ in range(d)]
        for k, row in enumerate(matmul(F, B, Pm, d)):
            for j, val in enumerate(row):
                F.eq_const(val, 1 if k == j else 0)
        if mode == "star":
            A2 = matmul(F, A, A, d)
            Rl = [[F.lin([F.mul(lam[j], c[i][j][k]) for j in range(d)]) for i in range(d)] for k in range(d)]
            Bl = [[(F.add(Rl[k][i], one) if k == i else Rl[k][i]) for i in range(d)] for k in range(d)]
            for k, row in enumerate(matmul(F, Bl, A2, d)):          # (C4)
                for j, val in enumerate(row):
                    F.eq_const(val, 1 if k == j else 0)
            zz = [F.lin([F.scale(c[i][j][k], z[i] * z[j]) for i in range(d) for j in range(d)]) for k in range(d)]
            lhs = matvec(F, A2, lam, d)                               # (C5)
            for k in range(d):
                F.eq(lhs[k], F.scale(F.add(zz[k], F.const(2 * z[k])), -1))
        elif mode == "loop":                                          # control: loop axioms only
            Q = [[F.var() for _ in range(d)] for _ in range(d)]
            for k, row in enumerate(matmul(F, A, Q, d)):
                for j, val in enumerate(row):
                    F.eq_const(val, 1 if k == j else 0)
    F.LAM = LAM
    return F, c


def value(x, model_set):
    if x[0] == "c":
        return x[1]
    vals = [a for a, l in enumerate(x[1]) if l in model_set]
    assert len(vals) == 1, vals
    return vals[0]


def decode(F, c, model, d):
    s = set(v for v in model if v > 0)
    return [[[value(c[i][j][k], s) for k in range(d)] for j in range(d)] for i in range(d)]


def loop_table(C, p, d):
    n = p ** d
    def mul(z, x):
        zv, xv = digits(z, p, d), digits(x, p, d)
        out = 0
        for k in range(d):
            b = zv[k] + xv[k]
            for i in range(d):
                if zv[i]:
                    for j in range(d):
                        if xv[j]:
                            b += zv[i] * xv[j] * C[i][j][k]
            out += (b % p) * p ** k
        return out
    return [[mul(z, x) for x in range(n)] for z in range(n)]


def check(T, mode="star"):
    n = len(T)
    if not (all(sorted(r) == list(range(n)) for r in T) and
            all(sorted(T[a][b] for a in range(n)) == list(range(n)) for b in range(n))):
        return {"latin": False}
    lam = [next(v for v in range(n) if T[v][u] == 0) for u in range(n)]
    if mode == "star":
        ok = all(T[T[z][T[z][x]]][lam[z]] == x for z in range(n) for x in range(n))
    else:
        ok = True
    return {"latin": True, "identity_ok": ok}


class TooMany(Exception):
    pass


def cases(p, d, max_steps, cap=300000):
    """the λ-orbit basis split of p9.affstar over F_p (see that docstring); complete; raises TooMany past cap."""
    out = []

    def rec(orbit, start, r, cons, used):
        if r == d or len(cons) >= max_steps:
            out.append(list(cons))
            if len(out) > cap:
                raise TooMany(cap)
            return
        o_t = orbit[-1]
        t = len(orbit) - 1
        nb = p ** r
        rec(orbit + [nb], start, r + 1, cons + [(o_t, nb)], used | {nb})
        for w in range(1, p ** r):
            if w in used:
                continue
            if w == start:
                if t + 1 <= 4:
                    continue
                rec([nb], nb, r + 1, cons + [(o_t, w)], used | {w})
            else:
                rec(orbit + [w], start, r, cons + [(o_t, w)], used | {w})
    rec([1], 1, 1, [], frozenset())
    return out


def _vec_add(a, b, p, d):
    return sum(((x + y) % p) * p ** i for i, (x, y) in enumerate(zip(digits(a, p, d), digits(b, p, d))))


def _vec_scale(a, s, p, d):
    return sum((x * s % p) * p ** i for i, x in enumerate(digits(a, p, d)))


def normalise(lam, p, d, max_steps):
    basis = [1]
    def coords(v):
        r = len(basis)
        for m in range(1, p ** r):
            x = 0
            for i, a in enumerate(digits(m, p, r)):
                if a:
                    x = _vec_add(x, _vec_scale(basis[i], a, p, d), p, d)
            if x == v:
                return m
        return None
    cons = []
    o, start = 1, 1
    while len(basis) < d and len(cons) < max_steps:
        w = lam[o]
        cw = coords(w)
        if cw is None:
            basis.append(w)
            cons.append((coords(o), p ** (len(basis) - 1)))
            o = w
        else:
            cons.append((coords(o), cw))
            if w == start:
                if len(basis) < d:
                    nxt = next(v for v in range(1, p ** d) if coords(v) is None)
                    basis.append(nxt)
                    o = start = nxt
            else:
                o = w
    return cons


def selftest_cover(p, d, max_steps, trials=800, seed=1):
    import random
    rg = random.Random(seed)
    leaves = set(tuple(l) for l in cases(p, d, max_steps))
    n = p ** d - 1
    bad = 0
    for _ in range(trials):
        while True:
            q = list(range(1, n + 1))
            rg.shuffle(q)
            lam = {i + 1: q[i] for i in range(n)}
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
        e1 = rg.randrange(1, n + 1)
        sw = lambda v: e1 if v == 1 else (1 if v == e1 else v)
        lam2 = {v: sw(lam[sw(v)]) for v in lam}
        if tuple(normalise(lam2, p, d, max_steps)) not in leaves:
            bad += 1
    return len(leaves), bad


def assumptions(F, cons):
    return [F.LAM[v][i][1][a] if F.LAM[v][i][0] == "v" else None
            for v, w in cons for i, a in enumerate(digits(w, F.p, len(F.LAM[v])))]


def control_loop(p, d, max_steps, models=10, seed=3, budget=20000):
    """positive control of the leaf assumptions (mode "loop": loop axioms only, models exist).  (i) SAT leaves among
    the first 40 decode to tables with λ(v) = w on every leaf literal; (ii) random models (found under random
    STRUCTURE-CONSTANT assumptions) without short λ-cycles: the leaf normalise() assigns must be SAT.  Every solve has
    a conflict budget (02:1x: unbudgeted solves of random λ-assumptions ran past 250 s); undecided ones are counted."""
    import random
    from pysat.solvers import Solver
    rg = random.Random(seed)
    leaves = cases(p, d, max_steps)
    F, c = build(p, d, "loop")
    s = Solver(name="cadical195", bootstrap_with=F.cl)
    n = p ** d

    def lam_of(T):
        return {u: next(v for v in range(n) if T[v][u] == 0) for u in range(1, n)}

    def solve(assum):
        s.conf_budget(budget)
        return s.solve_limited(assumptions=assum)

    nsat = mism = und = 0
    for cons in leaves[:40]:
        r = solve(assumptions(F, cons))
        if r is None:
            und += 1
        elif r:
            nsat += 1
            lm = lam_of(loop_table(decode(F, c, s.get_model(), d), p, d))
            if any(lm[v] != w for v, w in cons):
                mism += 1
    leafset = set(tuple(l) for l in leaves)
    tried = good = bad = und2 = 0
    for _ in range(400):
        if tried >= models:
            break
        rnd = [c[i][j][k][1][rg.randrange(p)] for i in range(d) for j in range(d) for k in range(d) if rg.random() < 0.25]
        if solve(rnd) is not True:
            continue
        lm = lam_of(loop_table(decode(F, c, s.get_model(), d), p, d))
        short = False
        for v in lm:
            x, L = lm[v], 1
            while x != v:
                x, L = lm[x], L + 1
            if L <= 4:
                short = True
                break
        if short:
            continue
        tried += 1
        cons = normalise(lm, p, d, max_steps)
        assert tuple(cons) in leafset
        r = solve(assumptions(F, cons))
        if r is True:
            good += 1
        elif r is False:
            bad += 1
        else:
            und2 += 1
    s.delete()
    return {"p": p, "d": d, "leaves": len(leaves), "first40_sat": nsat, "first40_undecided": und,
            "decode_mismatch": mism, "random_models": tried, "their_leaf_SAT": good,
            "their_leaf_UNSAT(must be 0)": bad, "their_leaf_undecided": und2}


def control_single(p, d, trials=6, seed=7):
    """validates (C4)/(C5)/(C7) and the conventions for this p, independently of the full problem: impose the
    ★★ constraints at ONE z0 only (satisfiable with nonzero algebras), decode, and check by brute force that
    (z0·(z0·x))·λ = x for all x and λ·z0 = 0 (01:5x)."""
    import random
    from pysat.solvers import Solver
    rg = random.Random(seed)
    res = []
    for t in range(trials):
        z0 = rg.randrange(1, p ** d)
        F, c = build(p, d, "star", zs=[z0])
        s = Solver(name="cadical195", bootstrap_with=F.cl)
        assum = [c[i][j][k][1][rg.randrange(p)] for i in range(d) for j in range(d) for k in range(d) if rg.random() < 0.3]
        ok = s.solve(assumptions=assum)
        if not ok:
            ok = s.solve()
        if not ok:
            res.append("UNSAT?")
            s.delete()
            continue
        m = set(v for v in s.get_model() if v > 0)
        C = decode(F, c, s.get_model(), d)
        lam = sum(value(x, m) * p ** i for i, x in enumerate(F.LAM[z0]))
        T = loop_table(C, p, d)
        n = p ** d
        good = T[lam][z0] == 0 and all(T[T[z0][T[z0][x]]][lam] == x for x in range(n))
        nonzero = any(C[i][j][k] for i in range(d) for j in range(d) for k in range(d))
        res.append(("ok" if good else "BAD") + ("" if nonzero else "(zero algebra)"))
        s.delete()
    return res


def solve_leaves(p, d, leaves, secs, mode="star", out=None):
    from pysat.solvers import Solver
    F, c = build(p, d, mode)
    s = Solver(name="cadical195", bootstrap_with=F.cl)
    fo = leaf_writer(out) if out else None
    res = []
    for cons in leaves:
        t0 = time.time()
        r = None
        while True:
            s.conf_budget(20000)
            r = s.solve_limited(assumptions=assumptions(F, cons))
            if r is not None or time.time() - t0 > secs:
                break
        out = {"p": p, "d": d, "cons": cons, "status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r],
               "secs": round(time.time() - t0, 2)}
        if r:
            C = decode(F, c, s.get_model(), d)
            T = loop_table(C, p, d)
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
    p, d, leaves, secs, out = a
    return solve_leaves(p, d, leaves, secs, out=out)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "size":
        p, d = int(sys.argv[2]), int(sys.argv[3])
        t0 = time.time()
        F, c = build(p, d, sys.argv[4] if len(sys.argv) > 4 else "star")
        print(json.dumps({"p": p, "d": d, "vars": F.nv, "clauses": len(F.cl), "build_s": round(time.time() - t0, 1)}))
    elif cmd == "count":
        p, d, ms = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        try:
            print(p, d, ms, len(cases(p, d, ms)))
        except TooMany as e:
            print(p, d, ms, "more than", e)
    elif cmd == "cover":
        p, d, ms = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        print(p, d, ms, selftest_cover(p, d, ms))
    elif cmd == "single":
        print(int(sys.argv[2]), int(sys.argv[3]), control_single(int(sys.argv[2]), int(sys.argv[3])))
    elif cmd == "control":
        print(json.dumps(control_loop(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))))
    elif cmd == "split":
        p, d, ms, secs, W, out = (int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]),
                                  int(sys.argv[6]), sys.argv[7])
        done = done_leaves(out)
        leaves = [l for l in cases(p, d, ms) if json.dumps([list(x) for x in l]) not in done]
        nch = max(1, min(len(leaves), W * 8))
        chunks = [leaves[i::nch] for i in range(nch)]
        print(f"p={p} d={d} max_steps={ms}: {len(done)} decided earlier, {len(leaves)} to do in {len(chunks)} chunks, {W} workers", flush=True)
        from multiprocessing import get_context
        t0 = time.time()
        cnt = {}
        with get_context("fork").Pool(W, initializer=_pdeath_init, initargs=(4,)) as pool:
            for rs in pool.imap_unordered(_chunk_task, [(p, d, ch, secs, out) for ch in chunks if ch]):
                for r in rs:
                    cnt[r["status"]] = cnt.get(r["status"], 0) + 1
                print(f"  {time.strftime('%H:%M:%S')} {cnt} ({time.time() - t0:.0f} s)", flush=True)
        print("done", cnt, f"{time.time() - t0:.0f} s", flush=True)
