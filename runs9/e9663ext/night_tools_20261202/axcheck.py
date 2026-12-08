"""Base axioms on final GA states of adverse-interleaved drives (ct(X,Y) = X created before Y = X < Y):
  CT  ct_ss, ct_bth, ct_l1, ct_l2 (original) and ct_l2v (repaired)
  DCHAR dchar1, dchar2, dchar3 (restricted structure at t = facts whose elements are all < t)
  STAT  C1 C1b C1c C1d S1 W2 J I (monotone: a violation at any state persists, final state suffices)
  INV   the 16 core invariants (l2check.inv_viol)
  python axcheck.py SECONDS SEED0 PADV
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
import pateval as PE
from p9 import greedy9663 as G
from l2check import find_cfgs, P, inv_viol
dd = collections.defaultdict


def check(g, ST, EX):
    T, how = g.T, g.how
    def bad(k, item):
        ST["VIOL " + k] += 1
        if len(EX[k]) < 2: EX[k].append(item)
    birth = {v: k for k, v in T.items() if how.get(k) == "fresh"}
    # time-stamped relations: (S,C) -> min witness time for rt/up; fv[S][X] = (F, time)
    rpt = dd(dict)
    for (r, s), c in T.items():
        t = max(r, s, c); rpt[s][c] = min(rpt[s].get(c, t), t)
    for (c, x), q in T.items():
        s = T.get((x, q))
        if s is not None:
            t = max(c, x, q, s); rpt[s][c] = min(rpt[s].get(c, t), t)
    fvt = dd(dict)
    for (x, s), p in T.items():
        f = T.get((x, p))
        if f is not None: fvt[s][x] = (f, max(x, s, p, f))
    rinv, finv = dd(list), dd(list)
    for s, d in rpt.items():
        for c, t in d.items(): rinv[c].append((s, t))
    for s, d in fvt.items():
        for x, (f, t) in d.items(): finv[f].append((s, x, t))
    # CT
    for (s, t), v in T.items():
        if how.get((s, t)) == "fresh":
            ST["n births"] += 1
            if not (s < v and t < v): bad("ct_bth", (s, t, v))
            continue
        if s == t: bad("ct_ss", (s, v))
        if s < t:
            if not v < t: bad("ct_l1", (s, t, v))
            ST["n L1"] += 1
            bt = birth.get(t)                                   # dchar1
            ok = bt is not None and rpt[s].get(bt[0], 10**12) < t and fvt[s].get(v, (None, 0))[0] == bt[1] and fvt[s][v][1] < t
            if not ok: bad("dchar1", (s, t, v, bt))
        elif t < s:
            ST["n L2"] += 1
            x = T.get((v, s)); q = T.get((v, x)) if x is not None else None
            reg = q is not None and T.get((x, q)) == t
            if not (v < s and reg): bad("ct_l2", (s, t, v))
            ta_tb = birth.get(s)
            virt = q is not None and ta_tb is not None and any(T.get((c, ta_tb[0])) == ta_tb[1] and T.get((c, q)) == t for c in g.right.get(ta_tb[0], {}))
            if not (v < s and (reg or virt)): bad("ct_l2v", (s, t, v))
    # dchar2, dchar3: Y_t = {S < t : C in rtp_<t(S), F in F_<t(S)}
    for t, (c, f) in birth.items():
        rs = {s for (s, tm) in rinv.get(c, ()) if tm < t and s < t}
        for (s, x, tm) in finv.get(f, ()):
            if tm < t and s in rs:
                ST["n Y_t"] += 1
                if (s, t) not in T or how.get((s, t)) == "fresh": bad("dchar2", (s, t))
                q = T.get((s, x)); u = T.get((x, q)) if q is not None else None
                if u is not None and max(s, x, q, u) < t:
                    ST["n dchar3"] += 1
                    if T.get((t, u)) != s: bad("dchar3", (t, s, u, T.get((t, u))))
    # STAT
    for (y, x), fq in T.items():                               # y*x = F
        if T.get((x, fq)) == x: bad("S1", (x, y))
        u = T.get((x, fq))
        if u is not None:
            xu = T.get((x, u))
            if xu == y: bad("C1b", (x, y))
            if xu == x: bad("C1c", (x, y))
            if xu == fq: bad("C1d", (x, y))
            if xu is not None and T.get((x, y)) == xu: bad("C1", (x, y))
    keyJ, keyI = {}, {}
    for (x, y), pb in T.items():                               # x*y = P
        f = T.get((y, x))
        if f is not None and (x, pb, f) in keyJ and keyJ[(x, pb, f)] != y: bad("J", (x, y, keyJ[(x, pb, f)]))
        if f is not None: keyJ[(x, pb, f)] = y
        bq = T.get((x, pb))
        if bq is not None and f is not None:
            if (bq, f) in keyI and keyI[(bq, f)] != y: bad("I", (x, y, keyI[(bq, f)]))
            keyI[(bq, f)] = y
            q = T.get((y, x)); s = T.get((x, q)) if q is not None else None
            if s is not None and x != y and bq in {ff for (ff, _) in fvt.get(s, {}).values()}: bad("W2", (x, y, s, bq))
    for k, n in inv_viol(P(T, how), how).items(): bad("INV " + k, n)


def main():
    secs, seed, padv = float(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    ST, EX = collections.Counter(), dd(list); t0 = time.time(); s0 = seed
    while time.time() - t0 < secs:
        rnd = random.Random(seed); g = G.GA(rnd.choice([2, 2, 3, 4]))
        ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
        try:
            if rnd.random() < padv:
                PE.drive(g, rnd, rnd.choice([300, 800, 1500, 3000]), ps, rc, pd)
                for r in range(rnd.choice([4, 8, 16])):
                    cf = find_cfgs(g)
                    if not cf: break
                    C, A0, B0, X2, Y2, F = rnd.choice(cf)
                    g.step(C, F); g.step(A0, B0); ST["adverse pairs"] += 1
                    PE.drive(g, rnd, rnd.choice([10, 30, 60, 100]), ps, rc, pd)
            else:
                PE.drive(g, rnd, rnd.choice([500, 1500, 3000]), ps, rc, pd)
        except G.Conflict as e:
            ST["CONFLICT"] += 1; EX["CONFLICT"].append((seed, str(e)[:120])); seed += 1; continue
        check(g, ST, EX); ST["states"] += 1; seed += 1
    print(f"seeds {s0}..{seed}", dict(sorted(ST.items())))
    for k, v in EX.items(): print("EX", k, v)


if __name__ == "__main__":
    main()
