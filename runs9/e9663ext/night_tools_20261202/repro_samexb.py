"""Reproduce advmem.py seed 51340 up to the step (7,4) (lm_samexb witness: Y1=968 x=8, Y2=123 x=112), then try the
lx_rt-adverse order: process (X1, Y2*X2) [or (X2, Y1*X1)] before (7,4); check lx_rt's conclusion, the law and INV.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, copy
import pateval as PE
from p9 import greedy9663 as G
from l2check import P, inv_viol, l2_viol, find_cfgs
import collections


class Stop(Exception):
    pass


class GS(G.GA):
    def step(g, a, b):
        if (a, b) == (7, 4) and (a, b) not in g.T and not g.forced_value(a, b) and g.n == 1235:
            raise Stop()
        super().step(a, b)


seed = 51340
rnd = random.Random(seed); g = GS(rnd.choice([2, 3]))
ps, rc, pd = rnd.choice([6, 10, 14]), rnd.choice([0, 10, 25]), rnd.choice([0.3, 0.6, 0.9])
try:
    PE.drive(g, rnd, rnd.choice([800, 1500, 3000]), ps, rc, pd)
    print("did not reach the step"); sys.exit()
except Stop:
    pass
T = g.T
print("state n =", g.n, "products", len(T), " (7,4) pending:", (7, 4) not in T)
for Y, X in ((968, 8), (123, 112)):
    p = T.get((X, Y)); print(f"  Y={Y} X={X}: X*Y={p} X*(X*Y)={T.get((X, p))}  F=Y*X={T.get((Y, X))}  7 in Rt(Y)? {7 in set(g.right[Y].values())}")
F1, F2 = T.get((968, 8)), T.get((123, 112))
for C, F, nm in ((8, F2, "X1*F2"), (112, F1, "X2*F1")):
    if F is None: print(nm, "F undefined"); continue
    print(nm, ": pair", (C, F), "defined" if (C, F) in T else "PENDING", T.get((C, F)), g.how.get((C, F)))
    if (C, F) in T: continue
    g2 = copy.deepcopy(g); G.GA.step(g2, C, F); U = g2.T[(C, F)]
    Q0 = P(dict(g2.T), dict(g2.how)); G.GA.step(g2, 7, 4); w = g2.T[(7, 4)]; Q1 = P(g2.T, g2.how)
    ST, EX = collections.Counter(), collections.defaultdict(list)
    l2_viol(Q0, Q1, 7, 4, w, ST, EX)
    print(f"   adverse: U={U} ({g2.how[(C, F)]}), w={w}, w*U={g2.T.get((w, U))}, INV {dict(inv_viol(Q1, g2.how))}, l2 {dict(ST)}, law {G.verify(g2)[0]}")
    for k, v in EX.items(): print("     ", k, v[:2])

print("---- three-step adverse orders")
for (Y, X, C) in ((123, 112, 8), (968, 8, 112)):
    g2 = copy.deepcopy(g)
    G.GA.step(g2, Y, X); F = g2.T[(Y, X)]; hf = g2.how[(Y, X)]
    if (C, F) in g2.T: print(f"  ({Y},{X}) -> F={F} ({hf}); (C,F) already defined: {g2.T[(C, F)]} ({g2.how[(C, F)]})"); continue
    G.GA.step(g2, C, F); U = g2.T[(C, F)]; hu = g2.how[(C, F)]
    if (7, 4) in g2.T: print("  (7,4) got defined"); continue
    Q0 = P(dict(g2.T), dict(g2.how)); G.GA.step(g2, 7, 4); w = g2.T[(7, 4)]; Q1 = P(g2.T, g2.how)
    ST, EX = collections.Counter(), collections.defaultdict(list)
    l2_viol(Q0, Q1, 7, 4, w, ST, EX)
    print(f"  ({Y},{X})->F={F} ({hf}); ({C},F)->U={U} ({hu}); (7,4)->w={w}: w*U={g2.T.get((w, U))} [lx_rt needs C = x_Y: C={C}, x_Y={X}]")
    print(f"     INV {dict(inv_viol(Q1, g2.how))}, l2 {dict(ST)}, law {G.verify(g2)[0]}")
    for k, v in EX.items(): print("     ", k, v[:2])
