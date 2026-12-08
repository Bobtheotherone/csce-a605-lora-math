"""Do CROSS-diagonal forcings occur in the eager closure?  In the cascade of l (fresh f(p) = l) the gen-1 points are
W_x = m_x p^-1 l -> x (x in X_p).  A forcing with d = c_{W_x} and value W_x'^-1 is diagonal if x = x', cross if not.
Also: size of X_p per cascade, and which column elements d make d^-1 m_x = p (real / virtual / tag).
  python ti9663_xdiag.py MODE SEED MAXPOINTS"""
import sys, random, json, collections
import ti9663_eager as TE
from ti9663 import mul, inv
from ti9663_drive import drive
import ti9663_fuzz2 as Z

mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)


class X(TE.Eager):
    def __init__(self):
        super().__init__(("R2",))
        self.cur = None
        self.p = None
        self.gen1 = {}      # W -> x  in current cascade
        self.cnt = collections.Counter()
        self.xp = collections.Counter()
        self.big = []

    def force(self, d, x, q):
        l = self.cur
        if l is not None:
            W = mul(d, self.F[q])
            if q == self.p and W not in self.F:
                self.gen1[W] = x
                tag = self.Col.get(d)
                self.cnt["gen1 d " + ("virt" if isinstance(tag, tuple) and len(tag) == 2 and tag[0] == "virt"
                                      else "real")] += 1
            # d = c_{W_a} for a gen-1 point W_a, value x = W_b^-1 for a gen-1 point W_b
            Wa = None
            for Wg, xg in self.gen1.items():
                if mul(inv(Wg), xg) == d:
                    Wa = Wg; break
            if Wa is not None and inv(x) in self.gen1 and W not in self.F:
                self.cnt["diag" if inv(x) == Wa else "CROSS"] += 1
        super().force(d, x, q)

    def val(self, t):
        if t not in self.F:
            self.cur = self.ngen + 1
            self.p = t
            self.gen1 = {}
            TE.Eager.define(self, t, self.fresh(), ("fresh",))
            self.propagate()
            self.xp[min(len(self.gen1), 20)] += 1
            if len(self.gen1) > 20 and len(self.big) < 3:
                self.big.append((t, len(self.gen1), list(self.gen1.items())[:4]))
            self.cur = None
        return self.F[t]


M = X()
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
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"
print(json.dumps({"mode": mode, "seed": seed, "points": len(M.F), "conflicts": len(M.conflicts),
                  "counts": dict(M.cnt), "|X_p| histogram (20 = >=20)": {str(k): v for k, v in sorted(M.xp.items())}}))
for t, n, ex in M.big:
    print("  big cascade p=%s |X_p|=%d e.g. %s" % (w(t)[:50], n, "; ".join("%s->%s" % (w(a)[:40], w(b)[:30]) for a, b in ex)))
