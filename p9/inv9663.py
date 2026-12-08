"""p9.inv9663: check candidate invariants of the greedy E9663 structures (p9.greedy9663) on simulated runs.

Notation on a partial structure (table T, births = products defined fresh):
  Rt(s) = {r*s},  F(s) = {x*(x*s)} (as a map x -> f),  t is a CODE for s iff t is born as (c, f) with c in Rt(s), f in F(s).
Invariants (candidates for the machine-checked extension lemma):
  I2 every non-birth product a*b is a decode: b is a code for a and f_a(a*b) = f where b is born as (c, f)
  I3 no birth (a, b) has b a code for a
  I4 every code pair (s, t) is defined
  I5 f_s injective
  I6 no left fixed point r*s = s
  I7 for c in Rt(y), f in F(y): if c*f is defined it is a birth
  plus extra candidates (X1..) added while the extension lemma is developed.
  python -m p9.inv9663 --kmax 25 [--seed 3]
Human-written machinery (rule A1 provenance): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import argparse
import collections
import sys

from p9 import greedy9663 as G


def analyse(g, plus=False):
    T = g.T
    births = {k for k, h in g.how.items() if h == "fresh"}
    born = {T[k]: k for k in births}                      # element -> birth pair
    col = collections.defaultdict(dict)                   # col[s][r] = r*s
    for (p, q), v in T.items():
        col[q][p] = v
    Rt = {s: set(d.values()) for s, d in col.items()}
    if plus:
        for (y_, x_), q in T.items():
            u = T.get((x_, q))
            if u is not None:
                Rt.setdefault(u, set()).add(y_)          # E2-predicted member: u = x*(y*x)
    F = collections.defaultdict(dict)                     # F[s][x] = x*(x*s)
    for s, d in col.items():
        for x, p in d.items():
            f = T.get((x, p))
            if f is not None:
                F[s][x] = f
    Finv = {s: collections.defaultdict(list) for s in F}
    for s, d in F.items():
        for x, f in d.items():
            Finv[s][f].append(x)
    rev = collections.defaultdict(list)
    for (p, q), v in T.items():
        rev[v].append((p, q))

    def is_code(s, t):
        bt = born.get(t)
        if bt is None:
            return False
        c, f = bt
        return c in Rt.get(s, ()) and f in Finv.get(s, {})

    bad = collections.Counter()
    ex = {}

    def fail(name, item):
        bad[name] += 1
        ex.setdefault(name, item)

    # I2 / I3
    for (a, b), v in T.items():
        if (a, b) in births:
            if is_code(a, b):
                fail("I3 birth that is a code", (a, b, v))
        else:
            if not is_code(a, b):
                fail("I2 non-birth that is not a decode", (a, b, v))
            else:
                c, f = born[b]
                if Finv[a][f] != [v]:
                    fail("I2 decoded value wrong", (a, b, v, Finv[a][f]))
    # I4: every code pair defined
    ncodes = 0
    for t, (c, f) in born.items():
        for (r, s) in rev.get(c, ()):                   # c = r*s, so c in Rt(s)
            if f in Finv.get(s, {}):
                ncodes += 1
                if (s, t) not in T:
                    fail("I4 code pair undefined", (s, t))
    # I5
    for s, inv in Finv.items():
        for f, xs in inv.items():
            if len(xs) > 1:
                fail("I5 f_s not injective", (s, f, xs))
    # I6
    for (p, q), v in T.items():
        if v == q:
            fail("I6 left fixed point", (p, q))
    # I7
    n7 = 0
    for y in col:
        fs = set(F.get(y, {}).values())
        if not fs:
            continue
        for c in Rt[y]:
            for f in fs:
                if (c, f) in T:
                    n7 += 1
                    if (c, f) not in births:
                        fail("I7 code product not a birth", (y, c, f))
    # extra candidates
    for (p_, q), v in T.items():
        if p_ == q == v:
            fail("X1 idempotent", (p_,))
        if T.get((q, v)) == p_:                      # q*(p*q) = p  with v = p*q  (x*(y*x) = y, N9)
            fail("X2 semisymmetric instance q*(p*q)=p", (p_, q, v))
        if p_ == q and T.get((p_, v)) == p_:         # x*(x*x) = x  (N12)
            fail("X3 x*(x*x)=x", (p_,))
    # Q: if u = x*(y*x) exists and t is born as (y, f) with f in F(u), then y in Rt(u)
    U = collections.defaultdict(set)                  # U[y] = {x*(y*x)}
    for (y_, x_), q in T.items():
        u = T.get((x_, q))
        if u is not None:
            U[y_].add(u)
    left_vals = collections.defaultdict(set)          # left_vals[y] = {y*d}
    for (y_, d), v in T.items():
        left_vals[y_].add(v)
    nq2 = 0
    for (y_, x_), q in T.items():
        if (x_, q) in T:
            nq2 += 1
            if x_ not in left_vals[y_]:
                fail("Q' x*(y*x) defined but x not in y*M", (y_, x_, q, T[(x_, q)]))
    bad["Q'_instances"] = 0; bad.pop("Q'_instances")
    ex["Q'_count"] = nq2
    nqp = 0
    for y_, us in U.items():
        for u in us:
            if Finv.get(u):
                nqp += 1
                if y_ not in Rt.get(u, ()):
                    fail("Q+ u = x*(y*x), F(u) nonempty, y not in Rt(u)", (y_, u))
    ex["Q+_count"] = nqp
    # Q_all: u = x*(y*x), f in F(u), y*f NOT a decode (undefined or a birth)  =>  y in Rt(u)
    nqa = 0
    for y_, us in U.items():
        for u in us:
            if y_ in Rt.get(u, ()):
                continue
            for f in Finv.get(u, {}):
                if (y_, f) in T and (y_, f) not in births:
                    continue                          # y*f is a decode: allowed
                nqa += 1
                fail("Q_all y*f not a decode but y not in Rt(u)", (y_, u, f, "undefined" if (y_, f) not in T else "birth"))
    ex["Q_all_violating_pairs_checked"] = nqa
    nq = 0
    for t, (y_, f) in born.items():
        for u in U.get(y_, ()):
            if f in Finv.get(u, {}):
                nq += 1
                if y_ not in Rt.get(u, ()):
                    fail("Q y not in Rt(u)", (t, y_, f, u))
    return {"products": len(T), "births": len(births), "codes": ncodes, "I7_instances": n7, "Q_instances": nq,
            "violations": dict(bad), "examples": ex}


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=25)
    ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--gens", type=int, default=2)
    ap.add_argument("--plus", action="store_true", help="anticipating construction (GA) and Rt+ codes")
    a = ap.parse_args(argv)

    class A:
        pass
    o = A(); o.kmax = a.kmax; o.secs = 250; o.report = 10 ** 9; o.order = "mixed"; o.seed = a.seed
    g = (G.GA if a.plus else G.G)(a.gens)
    G.run_instances(g, o)
    print(analyse(g, plus=a.plus))


if __name__ == "__main__":
    sys.exit(main())
