"""Layer-2 step lemmas (gen_ext5.L2 with sr_p2u) and the core invariants (gen_ext3.INV), evaluated literally as
gen_ext3's definitions on GA states, at ADVERSE steps (the lx_up configuration: (C,F) processed while (A0,B0) with
C*A0 = B0 is pending) and at ordinary steps.  Also: does the GA's step equal the formal step d_p2?
  python l2check.py SECONDS SEED
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
import pateval as PE
from p9 import greedy9663 as G
dd = collections.defaultdict


class P:
    def __init__(self, T, how):
        self.T = T
        self.births = {v: k for k, v in T.items() if how.get(k) == "fresh"}
        self.elems = {x for k, v in T.items() for x in (k[0], k[1], v)}
        self.rt, self.up, self.fv = dd(set), dd(set), dd(dict)
        for (r, s), c in T.items():
            self.rt[s].add(c)
        for (c, x), q in T.items():
            s = T.get((x, q))
            if s is not None:
                self.up[s].add(c)
        for (x, s), p in T.items():
            f = T.get((x, p))
            if f is not None:
                self.fv[s][x] = f
        rinv, finv = dd(set), dd(set)
        for d, inv in ((self.rt, rinv), (self.up, rinv)):
            for s, cs in d.items():
                for c in cs:
                    inv[c].add(s)
        for s, m in self.fv.items():
            for x, f in m.items():
                finv[f].add(s)
        self.codes = set()
        for t, (c, f) in self.births.items():
            for s in rinv.get(c, set()) & finv.get(f, set()):
                self.codes.add((s, t))

    def rtp(self, s):
        return self.rt.get(s, set()) | self.up.get(s, set())


def inv_viol(Q, how):
    T, bad = Q.T, collections.Counter()
    for (A, B), V in T.items():
        if how.get((A, B)) == "fresh":
            if (A, B) in Q.codes: bad["nolate"] += 1
            continue
        bt = Q.births.get(B)
        if bt is None or bt[0] not in Q.rtp(A) or Q.fv[A].get(V) != bt[1]: bad["dec"] += 1
    for (s, t) in Q.codes:
        if (s, t) not in T: bad["closed"] += 1
        if t in Q.rtp(s): bad["codesep"] += 1
    for s, m in Q.fv.items():
        if len(set(m.values())) != len(m): bad["inj"] += 1
        for c in Q.rtp(s):
            for x, f in m.items():
                if (c, f) in T and how.get((c, f)) != "fresh": bad["codebirth"] += 1
    for (x, y), v in T.items():
        if v == y: bad["nolfp"] += 1
        if x == y == v: bad["noidem"] += 1
        if T.get((y, v)) == x: bad["nosemi"] += 1
        if x == y and T.get((x, v)) == x: bad["noxxx"] += 1
        if T.get((x, v)) == y: bad["noswap"] += 1
    return bad


def l2_viol(Q0, Q1, a, b, w, ST, EX):
    old = Q0.elems
    Y = {y for y in old if a in Q0.rtp(y) and b in Q0.fv[y].values()}
    xY = {y: [x for x, f in Q0.fv[y].items() if f == b][0] for y in Y}
    def bad(k, item):
        ST["VIOL " + k] += 1
        if len(EX[k]) < 2: EX[k].append(item)
    for s in old:
        for c in Q1.rt.get(s, set()) - {w}:
            if c not in Q0.rtp(s): bad("sr_rt", (s, c))
        for c in Q1.up.get(s, set()) - {w}:
            if c not in Q0.rtp(s): bad("sr_up", (s, c))
        for x, f in Q1.fv.get(s, {}).items():
            if f != w and Q0.fv[s].get(x) != f: bad("sr_fv", (s, x, f))
    reg = {xY[y]: None for y in Y}
    wcodes_reg = set()
    for y in Y:
        q = Q0.T.get((y, xY[y]))
        if q is not None and (xY[y], q) in Q0.T: wcodes_reg.add(Q0.T[(xY[y], q)])
    Cs = {c for (c, x), q in Q0.T.items() if x == a and q == b}
    virt = set()                                      # virtual Rt-members: S = CU*(Z*x_Z), CU*a = b, Z in Y -> (S, Z)
    wcodes_v = set()
    for z in Y:
        q = Q0.T.get((z, xY[z]))
        if q is None: continue
        for cu in Cs:
            u = Q0.T.get((cu, q))
            if u is not None: virt.add((u, z)); wcodes_v.add(u)
    for s in old:
        for c in Q1.rt.get(s, set()) - {w}:
            if c not in Q0.rtp(s) and (s, c) not in virt: bad("sr_rtv", (s, c))
    for (s, t) in Q1.codes:
        if s == w and t not in wcodes_reg and t not in wcodes_v: bad("sr_wcodev", (t, Q1.births.get(t)))
    for (s, t) in Q1.codes:
        if s in old and t in old and (s, t) not in Q0.codes: bad("sr_code", (s, t))
        if t == w and s not in Y: bad("sr_codew", (s,))
        if s == w and t not in wcodes_reg: bad("sr_wcode", (t, Q1.births.get(t)))
    # literal formal step d_p2 vs GA, and sr_p2u
    p1 = dict(Q0.T); p1[(a, b)] = w
    for y in Y: p1[(y, w)] = xY[y]
    rtw = {c for (r, s), c in p1.items() if s == w} | {c for (c, x), q in p1.items() if p1.get((x, q)) == w}
    fvw = {}
    for (x, s), p in p1.items():
        if s == w and (x, p) in p1: fvw[x] = p1[(x, p)]
    p2 = dict(p1)
    for c in rtw:
        for x, f in fvw.items():
            u = p1.get((c, f))
            if u is not None:
                if (w, u) in p2 and p2[(w, u)] != x: bad("d_p2 not functional", (u,))
                p2[(w, u)] = x
    if p2 != Q1.T:
        bad("GA step != formal step", (len(p2), len(Q1.T), sorted(set(p2.items()) ^ set(Q1.T.items()))[:3]))
    p2u = dict(p1)
    Cs = {c for (c, x), q in Q0.T.items() if x == a and q == b}
    for z in Y:
        q = Q0.T.get((z, xY[z]))
        if q is None: continue
        u = Q0.T.get((xY[z], q))
        if u is not None: p2u[(w, u)] = z
        for c in Cs:
            u = Q0.T.get((c, q))
            if u is not None: p2u[(w, u)] = z
    if p2u != Q1.T: bad("sr_p2u", sorted(set(p2u.items()) ^ set(Q1.T.items()))[:3])
    # general form sr_p2g: C ranges over Rt+(w) = {x_Y : Y in Y} u {C : C*a = b}
    p2g = dict(p1); Cg = Cs | set(xY.values())
    for z in Y:
        q = Q0.T.get((z, xY[z]))
        if q is None: continue
        for c in Cg:
            u = Q0.T.get((c, q))
            if u is not None: p2g[(w, u)] = z
    if p2g != Q1.T: bad("sr_p2g", sorted(set(p2g.items()) ^ set(Q1.T.items()))[:3])
    # sr_rtg / sr_wcodeg: virtual members/codes with CU ranging over Rt+(w) = Cg
    virtg, wcodes_g = set(), set()
    for z in Y:
        q = Q0.T.get((z, xY[z]))
        if q is None: continue
        for cu in Cg:
            u = Q0.T.get((cu, q))
            if u is not None: virtg.add((u, z)); wcodes_g.add(u)
    for s_ in old:
        for c in Q1.rt.get(s_, set()) - {w}:
            if c not in Q0.rtp(s_) and (s_, c) not in virtg: bad("sr_rtg", (s_, c))
    for (s_, t) in Q1.codes:
        if s_ == w and t not in wcodes_g: bad("sr_wcodeg", (t, Q1.births.get(t)))


def find_cfgs(g):
    T = g.T; rev = dd(list)
    for (x, y), v in T.items(): rev[v].append((x, y))
    out = []
    for (C, A0), B0 in T.items():
        if (A0, B0) in T: continue
        for (X2, Pp) in rev.get(B0, ()):
            for Y2, v in g.left[X2].items():
                if v != Pp or not any(y == Y2 for (r, y) in rev.get(A0, ())): continue
                F = T.get((Y2, X2))
                if F is None or (C, F) in T or C == X2: continue
                out.append((C, A0, B0, X2, Y2, F))
                if len(out) > 40: return out
    return out


def checked_step(g, a, b, ST, EX, tag):
    Q0 = P(dict(g.T), dict(g.how)); g.step(a, b); w = g.T[(a, b)]
    Q1 = P(g.T, g.how)
    l2_viol(Q0, Q1, a, b, w, ST, EX)
    for k, n in inv_viol(Q1, g.how).items():
        ST[f"INV {k} after {tag} step"] += n
    ST[f"checked {tag} steps"] += 1


def main():
    secs, seed = float(sys.argv[1]), int(sys.argv[2])
    ST, EX = collections.Counter(), dd(list); t0 = time.time()
    while time.time() - t0 < secs:
        rnd = random.Random(seed); g = G.GA(rnd.choice([2, 3]))
        PE.drive(g, rnd, rnd.choice([800, 1500, 3000]), rnd.choice([6, 10, 14]), rnd.choice([0, 10, 25]), rnd.choice([0.3, 0.6, 0.9]))
        for rep in range(4):
            if time.time() - t0 > secs: break
            cf = find_cfgs(g)
            if not cf:
                ST["no adverse configuration"] += 1; break
            C, A0, B0, X2, Y2, F = rnd.choice(cf)
            try:
                checked_step(g, C, F, ST, EX, "pre-adverse")
                checked_step(g, A0, B0, ST, EX, "ADVERSE")
                PE.drive(g, rnd, 100, rnd.choice([6, 10]), rnd.choice([0, 10]), 0.5)
                pend = [(x, y) for x in range(min(g.n, 12)) for y in range(min(g.n, 12)) if (x, y) not in g.T]
                if pend:
                    x, y = rnd.choice(pend); checked_step(g, x, y, ST, EX, "ordinary")
            except G.Conflict as e:
                ST["CONFLICT"] += 1; EX["CONFLICT"].append(str(e)[:150]); break
        seed += 1
    print("seeds", seed - int(sys.argv[2]), dict(sorted(ST.items())))
    for k, v in EX.items(): print(k, v)


if __name__ == "__main__":
    main()
