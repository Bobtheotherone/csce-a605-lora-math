"""E9663 eager TI greedy on the FREE ABELIAN group Z^(infinity) (exploratory, A1): same closure as ti9663_eager
(Psi + R2), but elements are integer vectors (sparse, sorted (index, coeff) tuples).  A conflict here only means the
free-abelian greedy fails (the free-group version is the main line).
  python ti9663_ab.py level|random SEED MAXPOINTS"""
import sys, json, random, time
from collections import deque, defaultdict


def add(a, b):
    d = dict(a)
    for k, v in b:
        d[k] = d.get(k, 0) + v
        if d[k] == 0:
            del d[k]
    return tuple(sorted(d.items()))


def neg(a):
    return tuple((k, -v) for k, v in a)


class Ab:
    def __init__(self):
        self.F, self.Finv, self.Col, self.M = {}, defaultdict(set), {}, {}
        self.Cby = defaultdict(set)
        self.ngen, self.ev, self.conflicts, self.why, self.nforced = 0, deque(), [], {}, 0

    def fresh(self):
        self.ngen += 1
        return ((self.ngen, 1),)

    def define(self, t, v, why):
        if t in self.F:
            if self.F[t] != v:
                self.conflicts.append({"point": t, "old": self.F[t], "new": v, "why_old": self.why.get(t), "why_new": why})
            return
        self.F[t] = v; self.Finv[v].add(t); self.why[t] = why; self.ev.append((t, v))

    def force(self, d, x, q):
        self.nforced += 1
        self.define(add(d, self.F[q]), x, ("psi", d, x))

    def add_col(self, d, tag):
        if d in self.Col: return
        self.Col[d] = tag
        for m, x in list(self.M.items()):
            q = add(neg(d), m)
            if q in self.F: self.force(d, x, q)

    def add_m(self, x):
        a = self.F.get(neg(x))
        if a is None or a not in self.F: return
        m = add(x, self.F[a])
        old = self.M.get(m)
        if old is not None:
            if old != x: self.conflicts.append({"m_collision": m, "x1": old, "x2": x})
            return
        self.M[m] = x
        for d in list(self.Col):
            q = add(neg(d), m)
            if q in self.F: self.force(d, x, q)

    def try_n(self, x):
        fx = self.F.get(x)
        if fx is None: return
        c = add(neg(x), fx)
        fc = self.F.get(c)
        if fc is None: return
        self.add_col(neg(add(x, fc)), ("virt", x))

    def propagate(self):
        while self.ev:
            if self.conflicts: return
            p, v = self.ev.popleft()
            d = add(neg(p), v)
            self.Cby[d].add(p)
            self.add_col(d, p)
            self.try_n(p)
            for x in list(self.Cby.get(p, ())): self.try_n(x)
            self.add_m(neg(p))
            for xi in list(self.Finv.get(p, ())): self.add_m(neg(xi))
            for m, x in list(self.M.items()):
                dd = add(m, neg(p))
                if dd in self.Col: self.force(dd, x, p)

    def val(self, t):
        if t not in self.F:
            self.define(t, self.fresh(), ("fresh",)); self.propagate()
        return self.F[t]


def drive(M, x, z):
    a = M.val(neg(x))
    if M.conflicts: return
    M.val(a)
    if M.conflicts: return
    g = M.val(neg(z))
    if M.conflicts: return
    d = add(z, g); m = add(x, M.F[a]); q = add(neg(d), m)
    M.val(q)
    if M.conflicts: return
    W = add(d, M.F[q])
    if W not in M.F:
        M.define(W, x, ("drive", d, x)); M.propagate()
    elif M.F[W] != x:
        M.conflicts.append({"drive_conflict": W, "old": M.F[W], "new": x})


mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = Ab()
elems = [()]
t0 = time.time()
while not M.conflicts and len(M.F) <= maxp and time.time() - t0 < 600:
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
    else:
        pool = list(set(list(M.F) + list(M.F.values()) + [()]))
        for _ in range(300):
            drive(M, rng.choice(pool), rng.choice(pool))
            if M.conflicts or len(M.F) > maxp: break
print(json.dumps({"mode": mode, "seed": seed, "points": len(M.F), "letters": M.ngen, "forced": M.nforced,
                  "conflicts": len(M.conflicts), "secs": round(time.time() - t0, 1)}))
for c in M.conflicts[:2]: print("  ", json.dumps(c, default=list)[:500])
