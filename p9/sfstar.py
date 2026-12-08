"""p9.sfstar (2026-12-03 02:5x): ★★-loops that are MULTIPLICATIVE LOOPS OF FINITE SEMIFIELDS (E20911 finite side).

A semifield S = F_p^d with a bilinear product β, identity e_0 = 1 and no zero divisors; (S*, β) is a loop of order
p^d - 1.  Its multiplication group lies in GL(d,p) acting on S* (for p = 2 that is PSL(d,2) on the points of
PG(d-1,2): primitive and non-solvable, as the theory of a minimal counterexample demands, report sec. 9).  Orders
q - 1 = 26 (q=27), 31 (32), 63 (64), 80 (81), 124 (125), ... lie beyond the order bound 20.  Proper semifields exist
for q = 16, 27, 32, 64, 81, 125, ...; fields are excluded automatically (a group is never a ★★-loop).
Conditions for every z in S* (hand derivation; all maps linear on S):
  (D1) L_z invertible (no zero divisors; equivalent to R_z invertible for all z != 0);
  (D2) λz is the left inverse: R_z λz = 1 (λz·z = 1);
  (D3) ★★: R_{λz} L_z² = I   ((z·(z·x))·λz = x for all x, extended linearly to S).
Identity: c[0][j][k] = c[j][0][k] = δ_jk (e_0 = 1).  Symmetry: GL(d,p)_{e_0}; λ-orbit basis split as in p9.affstar,
started at e_1 (the stabiliser of e_0 is transitive on vectors outside span(e_0)); λ has no cycle of length 1..4 on
S* \\ {1} (NOTEBOOK 2026-12-02 21:17).  F_p arithmetic as in p9.affstarp (one-hot; constants folded).
Every SAT answer is decoded and the loop is checked by brute force (Latin on S*, ★★ on all z, x).  A hit is a CANDIDATE
(E20911 model check, tools.tt_check, Lean).  Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import sys
import time

from p9.affstarp import FP, digits, matmul, matvec, value, TooMany, _pdeath_init, done_leaves, leaf_writer


def build(p, d, mode="star", zs=None):
    F = FP(p)
    one, zero = F.const(1), F.const(0)
    c = [[[None] * d for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            for k in range(d):
                if i == 0:
                    c[i][j][k] = F.const(1 if j == k else 0)
                elif j == 0:
                    c[i][j][k] = F.const(1 if i == k else 0)
                else:
                    c[i][j][k] = F.var()
    LAM = {}
    e0 = [1] + [0] * (d - 1)
    for zi in (zs if zs is not None else range(1, p ** d)):
        z = digits(zi, p, d)
        Lz = [[F.lin([F.scale(c[i][j][k], z[i]) for i in range(d)]) for j in range(d)] for k in range(d)]
        Rz = [[F.lin([F.scale(c[i][j][k], z[j]) for j in range(d)]) for i in range(d)] for k in range(d)]
        Q = [[F.var() for _ in range(d)] for _ in range(d)]                       # (D1) L_z Q = I
        for k, row in enumerate(matmul(F, Lz, Q, d)):
            for j, val in enumerate(row):
                F.eq_const(val, 1 if k == j else 0)
        lam = [F.var() for _ in range(d)]
        LAM[zi] = lam
        for k, val in enumerate(matvec(F, Rz, lam, d)):                         # (D2) R_z λ = 1
            F.eq_const(val, e0[k])
        if mode == "m1":                                                         # CONTROL: R_λ L_z = I
            Rl = [[F.lin([F.mul(lam[j], c[i][j][k]) for j in range(d)]) for i in range(d)] for k in range(d)]
            for k, row in enumerate(matmul(F, Rl, Lz, d)):
                for j, val in enumerate(row):
                    F.eq_const(val, 1 if k == j else 0)
        if mode == "star":
            L2 = matmul(F, Lz, Lz, d)
            Rl = [[F.lin([F.mul(lam[j], c[i][j][k]) for j in range(d)]) for i in range(d)] for k in range(d)]
            for k, row in enumerate(matmul(F, Rl, L2, d)):                      # (D3) R_λ L_z² = I
                for j, val in enumerate(row):
                    F.eq_const(val, 1 if k == j else 0)
    F.LAM = LAM
    return F, c


def decode(F, c, model, d):
    s = set(v for v in model if v > 0)
    return [[[value(c[i][j][k], s) for k in range(d)] for j in range(d)] for i in range(d)]


def mult_table(C, p, d):
    """the product on all of S (ints base p); the loop is its restriction to S* (identity = 1)."""
    n = p ** d
    def mul(a, b):
        av, bv = digits(a, p, d), digits(b, p, d)
        out = 0
        for k in range(d):
            s = 0
            for i in range(d):
                if av[i]:
                    for j in range(d):
                        if bv[j]:
                            s += av[i] * bv[j] * C[i][j][k]
            out += (s % p) * p ** k
        return out
    return [[mul(a, b) for b in range(n)] for a in range(n)]


def check(C, p, d):
    T = mult_table(C, p, d)
    n = p ** d
    S = list(range(1, n))
    if any(T[a][b] == 0 for a in S for b in S):
        return {"division": False}
    lam = {u: next(v for v in S if T[v][u] == 1) for u in S}
    ok = all(T[T[z][T[z][x]]][lam[z]] == x for z in S for x in S)
    m1 = all(T[T[z][x]][lam[z]] == x for z in S for x in S)
    assoc = all(T[T[a][b]][c] == T[a][T[b][c]] for a in S[:12] for b in S[:12] for c in S[:12])
    return {"division": True, "identity_ok": ok, "m1_ok": m1, "assoc_sample": assoc}


def loop_relabel(C, p, d):
    """the loop (S*, ·) as a table on 0..n-2 with 0 = identity (for p9.loopsat2.check_model)."""
    T = mult_table(C, p, d)
    els = [1] + [v for v in range(2, p ** d)]
    idx = {v: i for i, v in enumerate(els)}
    return [[idx[T[a][b]] for b in els] for a in els]


def cases(p, d, max_steps, cap=300000):
    """λ-orbit basis split with e_0 = 1 fixed (vector 1); the orbit starts at e_1 = p (base-p int of the 2nd basis
    vector).  A vector of the current span is a candidate λ-value if it is not 0, not 1 (λ(1) = 1 and λ is
    injective), not yet an image, and does not close a cycle of length <= 4."""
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
        for w in range(2, p ** r):
            if w in used:
                continue
            if w == start:
                if t + 1 <= 4:
                    continue
                rec([nb], nb, r + 1, cons + [(o_t, w)], used | {w})
            else:
                rec(orbit + [w], start, r, cons + [(o_t, w)], used | {w})
    rec([p], p, 2, [], frozenset())
    return out


def assumptions(F, cons):
    d = len(next(iter(F.LAM.values())))
    out = []
    for v, w in cons:
        for i, a in enumerate(digits(w, F.p, d)):
            x = F.LAM[v][i]
            out.append(x[1][a])
    return out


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
        rec = {"p": p, "d": d, "cons": cons, "status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r],
               "secs": round(time.time() - t0, 2)}
        if r:
            C = decode(F, c, s.get_model(), d)
            rec["C"] = C
            rec["check"] = check(C, p, d)
            if rec["check"].get("identity_ok"):
                from p9 import loopsat2 as L2
                rec["e20911"] = L2.check_model(loop_relabel(C, p, d), "P")
        res.append(rec)
        if fo is not None:
            fo.write(json.dumps(rec) + "\n")
            fo.flush()
            if rec["status"] != "UNSAT":
                print(json.dumps(rec)[:500], flush=True)
    s.delete()
    if fo is not None:
        fo.close()
    return [{"status": r["status"]} for r in res]


def _chunk_task(a):
    p, d, leaves, secs, out = a
    return solve_leaves(p, d, leaves, secs, out=out)


def control_single(p, d, trials=6, seed=7):
    """(D2)/(D3) at one z0 only + the division condition only at z0; decode; brute-force check of ★★ at z0."""
    import random
    from pysat.solvers import Solver
    rg = random.Random(seed)
    res = []
    for _ in range(trials):
        z0 = rg.randrange(2, p ** d)
        F, c = build(p, d, "star", zs=[z0])
        s = Solver(name="cadical195", bootstrap_with=F.cl)
        assum = [c[i][j][k][1][rg.randrange(p)] for i in range(1, d) for j in range(1, d) for k in range(d)
                 if c[i][j][k][0] == "v" and rg.random() < 0.3]
        ok = s.solve(assumptions=assum) or s.solve()
        if not ok:
            res.append("UNSAT?")
            s.delete()
            continue
        m = set(v for v in s.get_model() if v > 0)
        C = decode(F, c, s.get_model(), d)
        lam = sum(value(x, m) * p ** i for i, x in enumerate(F.LAM[z0]))
        T = mult_table(C, p, d)
        n = p ** d
        good = T[lam][z0] == 1 and all(T[T[z0][T[z0][x]]][lam] == x for x in range(n))
        res.append("ok" if good else "BAD")
        s.delete()
    return res


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "single":
        print(sys.argv[2], sys.argv[3], control_single(int(sys.argv[2]), int(sys.argv[3])))
    elif cmd == "count":
        p, d, ms = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        try:
            print(p, d, ms, len(cases(p, d, ms)))
        except TooMany as e:
            print(p, d, ms, "more than", e)
    elif cmd == "size":
        p, d = int(sys.argv[2]), int(sys.argv[3])
        F, c = build(p, d, sys.argv[4] if len(sys.argv) > 4 else "star")
        print(json.dumps({"p": p, "d": d, "vars": F.nv, "clauses": len(F.cl)}))
    elif cmd == "whole":                      # no split: the whole problem in one solver call (controls)
        from pysat.solvers import Solver
        p, d, mode, secs = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], float(sys.argv[5])
        F, c = build(p, d, mode)
        s = Solver(name="cadical195", bootstrap_with=F.cl)
        t0 = time.time()
        r = None
        while True:
            s.conf_budget(50000)
            r = s.solve_limited()
            if r is not None or time.time() - t0 > secs:
                break
        rec = {"p": p, "d": d, "mode": mode, "status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r],
               "secs": round(time.time() - t0, 1)}
        if r:
            C = decode(F, c, s.get_model(), d)
            rec["check"] = check(C, p, d)
            rec["C"] = C
        print(json.dumps(rec)[:600])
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
