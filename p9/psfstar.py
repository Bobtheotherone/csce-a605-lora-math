"""p9.psfstar (2026-12-03 03:0x): ★★-loops that are PROJECTIVE SEMIFIELD LOOPS P = S*/F_p* (E20911 finite side).

S = F_p^d with an F_p-bilinear product ∘, identity e_0 and no zero divisors (a semifield whose centre contains F_p).
The scalars F_p* are central, and P = S*/F_p* is a loop on the N = (p^d - 1)/(p - 1) points of PG(d-1, p):
[x]·[y] = [x∘y], identity [e_0]. Mlt(P) <= PGL(d, p) is 2-transitive, so primitive and (for N > 4) non-solvable:
the shape a minimal counterexample must have.  Unlike p9.sfstar, p may be odd (-1 is trivial in P).
Targets beyond the order bound 20: (p,d) = (5,3) N=31, (3,4) N=40, (7,3) N=57, (3,5) N=121, (11,3) N=133,
(5,4) N=156, (13,3) N=183.  (p,d) = (3,3), N=13 is a control (no ★★-loop of order 13 exists).
Exact conditions (hand derivation, 03:0x).  A linear map fixing every point of PG(d-1,p) is a scalar, so
P is a ★★-loop  <=>  for every point [z] there is a vector w with
  (D3) R_w L_z^2 = I          (normalises the scalar to 1; then w = L_z^{-2} e_0 exactly)
  (D2') w∘z = c e_0, c != 0    ([w] = λ[z], the left inverse in P)
  (D1) L_z invertible          (implied by (D3); kept as propagation help)
λ on exact vectors: λ(a z) = a^{-2} λ(z).  The λ-orbit split (cases) follows exact vectors; the leaf constraint
λ(o) = w becomes W[canon(o)] = a^2 w for o = a canon(o).
Every SAT answer is decoded; the point loop is built and checked by brute force (Latin, ★★ for all z, x) and by
p9.loopsat2.check_model (raw E20911 on the magma x*y = y\\x).  A hit is a CANDIDATE (tools.tt_check, Lean).
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import sys
import time

from p9.affstarp import FP, digits, matmul, matvec, value, TooMany, _pdeath_init, done_leaves, leaf_writer


def canon(v, p, d):
    """(canonical int, a) with v = a * canonical; canonical = first nonzero coordinate (lowest index) equal to 1."""
    x = digits(v, p, d)
    i = next(k for k in range(d) if x[k])
    a = x[i]
    ai = pow(a, p - 2, p)
    return sum(((x[k] * ai) % p) * p ** k for k in range(d)), a


def points(p, d):
    """canonical representatives of the points of PG(d-1,p), e_0 (int 1) first."""
    out = [v for v in range(1, p ** d) if canon(v, p, d)[1] == 1]
    out.remove(1)
    return [1] + out


def neq_const(F, x, a):
    a %= F.p
    if x[0] == "c":
        if x[1] == a:
            F.cl.append([])
        return
    F.cl.append([-x[1][a]])


def build(p, d, mode="star", zs=None):
    F = FP(p)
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
    W = {}
    for zi in (zs if zs is not None else points(p, d)[1:]):
        z = digits(zi, p, d)
        Lz = [[F.lin([F.scale(c[i][j][k], z[i]) for i in range(d)]) for j in range(d)] for k in range(d)]
        Rz = [[F.lin([F.scale(c[i][j][k], z[j]) for j in range(d)]) for i in range(d)] for k in range(d)]
        Q = [[F.var() for _ in range(d)] for _ in range(d)]                       # (D1) L_z Q = I
        for k, row in enumerate(matmul(F, Lz, Q, d)):
            for j, val in enumerate(row):
                F.eq_const(val, 1 if k == j else 0)
        w = [F.var() for _ in range(d)]
        W[zi] = w
        wz = matvec(F, Rz, w, d)                                                  # (D2') w∘z = c e_0, c != 0
        neq_const(F, wz[0], 0)
        for k in range(1, d):
            F.eq_const(wz[k], 0)
        Rw = [[F.lin([F.mul(w[j], c[i][j][k]) for j in range(d)]) for i in range(d)] for k in range(d)]
        if mode == "star":                                                        # (D3) R_w L_z^2 = I
            M = matmul(F, Rw, matmul(F, Lz, Lz, d), d)
        elif mode == "m1":                                                        # CONTROL: R_w L_z = I
            M = matmul(F, Rw, Lz, d)
        elif mode == "loop":                                                      # CONTROL: (D1)+(D2') only
            M = None
        else:
            raise ValueError(mode)
        if M is not None:
            for k, row in enumerate(M):
                for j, val in enumerate(row):
                    F.eq_const(val, 1 if k == j else 0)
    F.W = W
    return F, c


def decode(F, c, model, d):
    s = set(v for v in model if v > 0)
    return [[[value(c[i][j][k], s) for k in range(d)] for j in range(d)] for i in range(d)]


def vmul(C, a, b, p, d):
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


def point_table(C, p, d):
    """the loop P on points, as a table on 0..N-1 with 0 = [e_0]; None if S has zero divisors."""
    pts = points(p, d)
    idx = {v: i for i, v in enumerate(pts)}
    T = []
    for a in pts:
        row = []
        for b in pts:
            v = vmul(C, a, b, p, d)
            if v == 0:
                return None
            row.append(idx[canon(v, p, d)[0]])
        T.append(row)
    return T


def check(C, p, d):
    T = point_table(C, p, d)
    if T is None:
        return {"division": False}
    n = len(T)
    latin = all(sorted(r) == list(range(n)) for r in T) and all(sorted(T[a][b] for a in range(n)) == list(range(n)) for b in range(n))
    if not latin:
        return {"division": True, "latin": False}
    lam = [next(v for v in range(n) if T[v][u] == 0) for u in range(n)]
    star = all(T[T[z][T[z][x]]][lam[z]] == x for z in range(n) for x in range(n))
    m1 = all(T[T[z][x]][lam[z]] == x for z in range(n) for x in range(n))
    assoc = all(T[T[a][b]][e] == T[a][T[b][e]] for a in range(n) for b in range(n) for e in range(n))
    return {"division": True, "latin": True, "N": n, "star_ok": star, "m1_ok": m1, "assoc": assoc}


def cases(p, d, max_steps, cap=300000):
    """projective λ-orbit split on EXACT vectors (ints base p).  Basis e_0 (=1), e_1 (=p) fixed; the stabiliser of
    e_0..e_{r-1} in GL(d,p) is transitive on vectors outside their span, so a new vector may be taken to be e_r
    exactly.  An image inside the span is any exact vector whose point is not [e_0], not already an image, and
    not inside a closed orbit; hitting the start's point closes a cycle, allowed only at length >= 5."""
    out = []

    def pt(v):
        return canon(v, p, d)[0]

    def rec(orbit_pts, start_pt, cur, r, cons, img_pts, closed_pts):
        if r == d or len(cons) >= max_steps:
            out.append(list(cons))
            if len(out) > cap:
                raise TooMany(cap)
            return
        nb = p ** r
        rec(orbit_pts + [pt(nb)], start_pt, nb, r + 1, cons + [(cur, nb)], img_pts | {pt(nb)}, closed_pts)
        t = len(orbit_pts) - 1
        for w in range(1, p ** r):
            q = pt(w)
            if q == 1 or q in img_pts or q in closed_pts:
                continue
            if q == start_pt:
                if t + 1 <= 4:
                    continue
                nb2 = p ** r
                rec([pt(nb2)], pt(nb2), nb2, r + 1, cons + [(cur, w)], img_pts | {q},
                    closed_pts | set(orbit_pts))
            else:
                rec(orbit_pts + [q], start_pt, w, r, cons + [(cur, w)], img_pts | {q}, closed_pts)
    rec([pt(p)], pt(p), p, 2, [], frozenset(), frozenset())
    return out


def assumptions(F, cons, p, d):
    out = []
    for o, w in cons:
        z, a = canon(o, p, d)
        a2 = a * a % p
        for i, b in enumerate(digits(w, p, d)):
            out.append(F.W[z][i][1][(a2 * b) % p])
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
            r = s.solve_limited(assumptions=assumptions(F, cons, p, d))
            if r is not None or time.time() - t0 > secs:
                break
        rec = {"p": p, "d": d, "cons": cons, "status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r],
               "secs": round(time.time() - t0, 2)}
        if r:
            C = decode(F, c, s.get_model(), d)
            rec["C"] = C
            rec["check"] = check(C, p, d)
            if rec["check"].get("star_ok"):
                from p9 import loopsat2 as L2
                rec["e20911"] = L2.check_model(point_table(C, p, d), "P")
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


def whole(p, d, mode, secs):
    from pysat.solvers import Solver
    F, c = build(p, d, mode)
    s = Solver(name="cadical195", bootstrap_with=F.cl)
    t0 = time.time()
    r = None
    while True:
        s.conf_budget(50000)
        r = s.solve_limited()
        if r is not None or time.time() - t0 > secs:
            break
    rec = {"p": p, "d": d, "N": (p ** d - 1) // (p - 1), "mode": mode, "vars": F.nv, "clauses": len(F.cl),
           "status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r], "secs": round(time.time() - t0, 1)}
    if r:
        C = decode(F, c, s.get_model(), d)
        rec["check"] = check(C, p, d)
        rec["C"] = C
        if rec["check"].get("star_ok"):
            from p9 import loopsat2 as L2
            rec["e20911"] = L2.check_model(point_table(C, p, d), "P")
    s.delete()
    return rec


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "count":
        p, d, ms = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        try:
            print(p, d, ms, len(cases(p, d, ms)))
        except TooMany as e:
            print(p, d, ms, "more than", e)
    elif cmd == "whole":
        print(json.dumps(whole(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], float(sys.argv[5])))[:700], flush=True)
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


def refine(p, d, cons):
    """one more λ-step below a leaf: replay the chain of `cons` (as built by cases), then branch on λ(cur) over EVERY
    exact vector w whose point is allowed (not [e_0], not already an image, not inside a closed orbit, not closing a
    cycle of length <= 4); a new basis vector e_r is offered only while r < d (WLOG as in cases).  The union of the
    returned sub-leaves is the leaf (each branch condition is necessary for every ★★ projective semifield)."""
    pt = lambda v: canon(v, p, d)[0]
    r = 2
    start = pt(p)
    cur = p
    orbit = [pt(p)]
    img, closed = set(), set()
    for o, w in cons:
        assert o == cur, (o, cur)
        q = pt(w)
        if r < d and w == p ** r:
            r += 1
            orbit.append(q)
            img.add(q)
            cur = w
        elif q == start:
            closed |= set(orbit)
            img.add(q)
            if r < d:
                cur = p ** r
                start = pt(cur)
                orbit = [start]
                r += 1
            else:
                raise ValueError("closed at r == d: refine does not choose a new start")
        else:
            orbit.append(q)
            img.add(q)
            cur = w
    out = []
    if r < d:
        out.append(list(cons) + [(cur, p ** r)])
    t = len(orbit) - 1
    for w in range(1, p ** r):
        q = pt(w)
        if q == 1 or q in img or q in closed:
            continue
        if q == start and t + 1 <= 4:
            continue
        out.append(list(cons) + [(cur, w)])
    return out


def _refine_main(argv):
    p, d = int(argv[0]), int(argv[1])
    cons = [tuple(x) for x in json.loads(argv[2])]
    secs, W, out = float(argv[3]), int(argv[4]), argv[5]
    subs = refine(p, d, cons)
    done = done_leaves(out)
    subs = [l for l in subs if json.dumps([list(x) for x in l]) not in done]
    nch = max(1, min(len(subs), W * 8))
    chunks = [subs[i::nch] for i in range(nch)]
    print(f"refine p={p} d={d} leaf={cons}: {len(subs)} sub-leaves to do, {W} workers", flush=True)
    from multiprocessing import get_context
    t0 = time.time()
    cnt = {}
    with get_context("fork").Pool(W, initializer=_pdeath_init, initargs=(4,)) as pool:
        for rs in pool.imap_unordered(_chunk_task, [(p, d, ch, secs, out) for ch in chunks if ch]):
            for x in rs:
                cnt[x["status"]] = cnt.get(x["status"], 0) + 1
            print(f"  {time.strftime('%H:%M:%S')} {cnt} ({time.time() - t0:.0f} s)", flush=True)
    print("done", cnt, f"{time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "refine":
    _refine_main(sys.argv[2:])
