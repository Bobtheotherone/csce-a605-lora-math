"""Coincidence monitor for the eager E9663 TI greedy (14:4x hand enumeration of the cascade of f(p) = l).
Per fresh definition, with X_p = gen-1 values (x with m_x p^-1 in Col), Y_p = f^-1(p), Z_p = {x : c_x = p}:
  A   : y^-1 p m_x^-1 in Col                      (y in Y_p, x in X_p)  -> would force the OLD point y^-1 p b_x^-1
  B   : e in Col (some f(t) = t)                   D: e in M (f(f(u)) = u)
  C   : b_x^-1 f(c_x) in M                         (x in X_p, c_x in dom f) -> would force the OLD point m_x^-1
  X   : cross-diagonal b_x b_x'^-1 c_x' in dom f with b_x != b_x'   (x != x' in X_p)
  F   : b_x^-1 f(c_x) = b_x'^-1 f(c_x')  (x != x')  gen-2 points collide
  G   : b_x^-1 c_x = b_x'^-1 c_x'        (x != x')  new m elements collide
  V9  : virtual-diagonal: x0 in Z_p, x in X_p, q = x0 p b_x^-1 c_x in dom f   (records whether the OLD column
        element f(q)^-1 x0 p m_x^-1 was already in Col, and its tag)
  H13 : n_x^-1 in dom f and f(n_x^-1)^-1 in M      (x in X_p)
  N13 : b_x'^-1 f(c_x') = b_x^-1   (f(c_{W_x}) defined by coincidence)
  W1  : b_x'^-1 f(c_x') = m_x^-1   (f(W_x^-1) defined by coincidence)
  python ti9663_coinc.py level|random|fuzz SEED MAXPOINTS"""
import sys, random, json, collections
import ti9663_eager as TE
from ti9663 import mul, inv
from ti9663_drive import drive
import ti9663_fuzz2 as Z

w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"


class C(TE.Eager):
    def __init__(self):
        super().__init__(("R2",))
        self.p = None
        self.Xp = {}
        self.cnt = collections.Counter()
        self.ex = collections.defaultdict(list)

    def note(self, k, msg=""):
        self.cnt[k] += 1
        if msg and len(self.ex[k]) < 4:
            self.ex[k].append(msg)

    def force(self, d, x, q):
        if self.p is not None and q == self.p:
            self.Xp[x] = d
        super().force(d, x, q)

    def val(self, t):
        if t in self.F:
            return self.F[t]
        p = t
        Yp = list(self.Finv.get(p, ()))
        Zp = list(self.Cby.get(p, ()))
        self.p, self.Xp = p, {}
        TE.Eager.define(self, t, self.fresh(), ("fresh",))
        self.propagate()
        self.p = None
        F, Col, M = self.F, self.Col, self.M
        Xp = list(self.Xp)
        self.note("cascades")
        self.cnt["|X_p|"] += len(Xp)
        if () in Col: self.note("B e in Col")
        if () in M: self.note("D e in M")
        info = {}
        for x in Xp:
            a = F.get(inv(x)); b = F.get(a) if a is not None else None
            if b is None:
                continue
            m = mul(x, b)
            cx = mul(inv(x), F[x]) if x in F else None
            fcx = F.get(cx) if cx is not None else None
            info[x] = (b, m, cx, fcx)
            for y in Yp:
                if mul(mul(inv(y), p), inv(m)) in Col:
                    self.note("A", "p=%s y=%s x=%s" % (w(p)[:30], w(y)[:30], w(x)[:30]))
            if fcx is not None:
                if mul(inv(b), fcx) in M:
                    self.note("C", "p=%s x=%s" % (w(p)[:30], w(x)[:30]))
                nx = mul(x, fcx)
                if inv(nx) in F and inv(F[inv(nx)]) in M:
                    self.note("H13", "x=%s" % w(x)[:30])
            if cx is not None:
                for x0 in Zp:
                    q = mul(mul(mul(x0, p), inv(b)), cx)
                    if q in F:
                        cW = mul(mul(mul(inv(F[q]), x0), p), inv(m))
                        tag = Col.get(cW)
                        kind = "absent" if tag is None else ("virt" if isinstance(tag, tuple) and len(tag) == 2 and
                                                             tag[0] == "virt" else "real")
                        self.note("V9 col " + kind, "p=%s x0=%s x=%s q=%s cW=%s tag=%s" % (
                            w(p)[:20], w(x0)[:20], w(x)[:20], w(q)[:30], w(cW)[:30], str(tag)[:40]))
        xs = list(info)
        for i in range(len(xs)):
            for j in range(len(xs)):
                if i == j: continue
                x, x2 = xs[i], xs[j]
                b, m, cx, fcx = info[x]
                b2, m2, cx2, fcx2 = info[x2]
                if b != b2 and cx2 is not None and mul(mul(b, inv(b2)), cx2) in F:
                    self.note("X cross", "x=%s x'=%s" % (w(x)[:30], w(x2)[:30]))
                if fcx is not None and fcx2 is not None and mul(inv(b), fcx) == mul(inv(b2), fcx2):
                    self.note("F gen2 collide")
                if cx is not None and cx2 is not None and mul(inv(b), cx) == mul(inv(b2), cx2):
                    self.note("G m collide")
                if fcx2 is not None and mul(inv(b2), fcx2) == inv(b):
                    self.note("N13")
                if fcx2 is not None and mul(inv(b2), fcx2) == inv(m):
                    self.note("W1")
            b, m, cx, fcx = info[xs[i]]
            if fcx is not None and mul(inv(b), fcx) == inv(b):
                self.note("N13 self")
            if fcx is not None and mul(inv(b), fcx) == inv(m):
                self.note("W1 self")
        return F[t]


mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = C()
elems = [()]
while not M.conflicts and len(M.F) <= maxp:
    if mode == "level":
        cur = list(elems)
        for x in cur:
            for z in cur:
                drive(M, x, z)
                if M.conflicts or len(M.F) > maxp: break
            if M.conflicts or len(M.F) > maxp: break
        s = set(elems)
        for p in list(M.F) + list(M.F.values()):
            if p not in s: s.add(p); elems.append(p)
    elif mode == "random":
        pool = list(set(list(M.F) + list(M.F.values()) + [()]))
        for _ in range(300):
            drive(M, rng.choice(pool), rng.choice(pool))
            if M.conflicts or len(M.F) > maxp: break
    else:
        L = Z.lists(M)
        for i in range(100):
            if i % 20 == 0: L = Z.lists(M)
            Z.apply(M, Z.hop(rng, M, L))
            if M.conflicts or len(M.F) > maxp: break
print(json.dumps({"mode": mode, "seed": seed, "points": len(M.F), "conflicts": len(M.conflicts), "counts": dict(M.cnt)}))
for k, v in M.ex.items():
    for e in v: print("  ", k, "|", e)
