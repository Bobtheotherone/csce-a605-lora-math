"""runs9/tifree/tigreedy.py (2026-12-03 12:4x): GREEDY translation-invariant (TI) model of E23357 on a FREE GROUP.
Agent-derived (rule A1).  Exploratory: evidence only, never a proof.

TI magma on a group G: x*y = x f(x^-1 y).  E23357 x = ((y*x)*y)*(x*(y*z)) holds iff it holds at x = e, i.e.
  (Phi)  for all u in G and all v in V_u = f(u^-1 S):  f(c(u) v) = c(u),
         where S = Im f, a = f(u), b = f(a^-1), c(u) = b^-1 a^-1 u.
Lemmas valid in every NONTRIVIAL model (Prover9, runs9/gen1/p9chk): x*y != y, x*y != x, no onto row, no injective
column.  In TI form: f(t) != t, f(t) != e, f not onto.

Greedy: points are reduced words in a free group on generators 1, 2, ... (negative = inverse).  f is defined on
points in BFS order of the 1-generated submagma <e> (x*y needs f(x^-1 y)); an undefined point gets a FRESH
generator.  Every definition is propagated through (Phi) over ALL defined points (forced values).  A forced value
that differs from a stored one, or a forced f(p) in {e, p}, is a CONFLICT (logged with its derivation).
  python tigreedy.py LEVELS MAXPOINTS OUT.json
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


class TI:
    def __init__(self):
        self.F = {}
        self.Finv = defaultdict(set)
        self.S = set()
        self.C = {}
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
        if v == E or v == t:
            self.conflicts.append({"point": t, "lemma": "f(t)=e" if v == E else "f(t)=t", "value": v, "why": why})
        self.F[t] = v
        self.Finv[v].add(t)
        self.why[t] = why
        newS = v not in self.S
        self.S.add(v)
        self.ev.append((t, v, newS))

    def force(self, u, c, w):
        self.nforced += 1
        self.define(mul(c, w), c, ("phi", u, w))

    def try_c(self, u):
        if u in self.C or u not in self.F:
            return
        a = self.F[u]
        ai = inv(a)
        if ai not in self.F:
            return
        b = self.F[ai]
        c = mul(mul(inv(b), ai), u)
        self.C[u] = c
        ui = inv(u)
        for s in list(self.S):
            q = mul(ui, s)
            if q in self.F:
                self.force(u, c, self.F[q])

    def propagate(self):
        while self.ev:
            t, v, newS = self.ev.popleft()
            self.try_c(t)
            for u in list(self.Finv.get(inv(t), ())):
                self.try_c(u)
            if newS:
                for u, c in list(self.C.items()):
                    q = mul(inv(u), v)
                    if q in self.F:
                        self.force(u, c, self.F[q])
            ti = inv(t)
            for s in list(self.S):
                u = mul(s, ti)
                if u in self.C:
                    self.force(u, self.C[u], v)

    def prod(self, x, y):
        q = mul(inv(x), y)
        if q not in self.F:
            self.define(q, self.fresh(), ("fresh",))
            self.propagate()
        return mul(x, self.F[q])


def main():
    levels, maxp, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    M = TI()
    elems = [E]
    seen = {E}
    t0 = time.time()
    hist = []
    for lev in range(levels):
        cur = list(elems)
        new = []
        for x in cur:
            for y in cur:
                p = M.prod(x, y)
                if p not in seen:
                    seen.add(p)
                    new.append(p)
                if len(M.F) > maxp or M.conflicts:
                    break
            if len(M.F) > maxp or M.conflicts:
                break
        elems += new
        rec = {"level": lev + 1, "elems": len(elems), "points": len(M.F), "gens": M.ngen, "forced": M.nforced,
               "S": len(M.S), "C": len(M.C), "conflicts": len(M.conflicts), "secs": round(time.time() - t0, 1)}
        hist.append(rec)
        print(json.dumps(rec), flush=True)
        if len(M.F) > maxp or M.conflicts:
            break
    res = {"hist": hist, "conflicts": [{k: (list(v) if isinstance(v, tuple) else v) for k, v in c.items()}
                                       for c in M.conflicts[:20]]}
    nf = sum(1 for t, w in M.why.items() if w[0] == "phi")
    res["forced_points"] = nf
    with open(out, "w") as f:
        json.dump(res, f, default=str)
    print(json.dumps({"done": True, "conflicts": len(M.conflicts), "forced_points": nf}), flush=True)


if __name__ == "__main__":
    main()
