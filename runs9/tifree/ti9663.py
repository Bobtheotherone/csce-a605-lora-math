"""runs9/tifree/ti9663.py (2026-12-03 13:1x): GREEDY translation-invariant (TI) model of E9663 on a FREE GROUP.
Agent-derived (rule A1).  Exploratory: evidence only, never a proof.

E9663: x = y*((z*y)*(x*(x*y))).  TI magma on a group G: a*b = a f(a^-1 b); left translations are automorphisms, so the
law holds iff it holds at y = e:
  (Psi)  e*(d*m_x) = x   for all d in Col = {z*e} = {t^-1 f(t)} and all x, where m_x = x*(x*e) = x f(f(x^-1)),
  i.e.   f(d f(d^-1 m_x)) = x.
Greedy: points are reduced words in the free group on generators 1, 2, ...; undefined points get FRESH generators;
every definition is propagated through (Psi) over all defined points.  Conflicts: two values for one point, or
m_x = m_x' for x != x' (then e*(d*m) would need two values).
  python ti9663.py LEVELS MAXPOINTS OUT.json [closure]
"""
import json
import sys
import time
from collections import deque, defaultdict

E = ()


def mul(a, b):
    a = list(a)
    i = 0
    while a and i < len(b) and a[-1] == -b[i]:
        a.pop()
        i += 1
    return tuple(a) + tuple(b[i:])


def inv(a):
    return tuple(-g for g in reversed(a))


class TI9663:
    def __init__(self):
        self.F = {}
        self.Finv = defaultdict(set)
        self.Col = {}          # d -> t  (d = t^-1 f(t))
        self.M = {}            # m -> x  (m = x f(f(x^-1)))
        self.ngen = 0
        self.ev = deque()
        self.conflicts = []
        self.why = {}
        self.nforced = 0

    def fresh(self):
        self.ngen += 1
        return (self.ngen,)

    def define(self, t, v, why):
        if t in self.F:
            if self.F[t] != v:
                self.conflicts.append({"point": t, "old": self.F[t], "new": v, "why_old": self.why.get(t),
                                       "why_new": why})
            return
        self.F[t] = v
        self.Finv[v].add(t)
        self.why[t] = why
        self.ev.append((t, v))

    def force(self, d, x, q):
        self.nforced += 1
        self.define(mul(d, self.F[q]), x, ("psi", d, x))

    def add_m(self, x):
        a = self.F.get(inv(x))
        if a is None or a not in self.F:
            return
        m = mul(x, self.F[a])
        old = self.M.get(m)
        if old is not None:
            if old != x:
                self.conflicts.append({"m_collision": m, "x1": old, "x2": x})
            return
        self.M[m] = x
        for d in list(self.Col):
            q = mul(inv(d), m)
            if q in self.F:
                self.force(d, x, q)

    def propagate(self):
        while self.ev:
            if self.conflicts:
                return
            p, v = self.ev.popleft()
            # p as t: new column element d = p^-1 v
            d = mul(inv(p), v)
            if d not in self.Col:
                self.Col[d] = p
                for m, x in list(self.M.items()):
                    q = mul(inv(d), m)
                    if q in self.F:
                        self.force(d, x, q)
            # p as x^-1
            self.add_m(inv(p))
            # p as alpha = f(x^-1)
            for xi in list(self.Finv.get(p, ())):
                self.add_m(inv(xi))
            # p as q: every (d, m) with d^-1 m = p, i.e. d = m p^-1 (loop over the smaller set M)
            pi = inv(p)
            for m, x in list(self.M.items()):
                d = mul(m, pi)
                if d in self.Col:
                    self.force(d, x, p)

    def val(self, t):
        if t not in self.F:
            self.define(t, self.fresh(), ("fresh",))
            self.propagate()
        return self.F[t]

    def prod(self, x, y):
        return mul(x, self.val(mul(inv(x), y)))

    def close(self):
        """make m_x available for every defined point x (define f(x^-1), f(f(x^-1)) freshly if missing)"""
        for x in list(self.F):
            if self.conflicts:
                return
            a = self.val(inv(x))
            self.val(a)


def main():
    levels, maxp, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    closure = len(sys.argv) > 4 and sys.argv[4] == "closure"
    M = TI9663()
    elems = [E]
    seen = {E}
    t0 = time.time()
    hist = []
    for lev in range(levels):
        cur = list(elems)
        new = []
        stop = False
        for x in cur:
            for y in cur:
                p = M.prod(x, y)
                if p not in seen:
                    seen.add(p)
                    new.append(p)
                if len(M.F) > maxp or M.conflicts:
                    stop = True
                    break
            if stop:
                break
        elems += new
        if closure and not stop:
            M.close()
        rec = {"level": lev + 1, "elems": len(elems), "points": len(M.F), "gens": M.ngen, "forced": M.nforced,
               "Col": len(M.Col), "M": len(M.M), "conflicts": len(M.conflicts), "secs": round(time.time() - t0, 1)}
        hist.append(rec)
        print(json.dumps(rec), flush=True)
        if len(M.F) > maxp or M.conflicts:
            break
    res = {"hist": hist, "conflicts": [{k: (list(v) if isinstance(v, tuple) else v) for k, v in c.items()}
                                       for c in M.conflicts[:20]]}
    nf = sum(1 for t, w in M.why.items() if w[0] == "psi")
    res["forced_points"] = nf
    with open(out, "w") as f:
        json.dump(res, f, default=str)
    print(json.dumps({"done": True, "conflicts": len(M.conflicts), "forced_points": nf}), flush=True)
    for c in M.conflicts[:3]:
        print(json.dumps(c, default=str)[:600])


if __name__ == "__main__":
    main()
