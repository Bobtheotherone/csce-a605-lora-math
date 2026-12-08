import sys
from casc import G
import casc
g = G(2)
def term(v):
    if v < 2: return "ab"[v]
    c, f = g.born[v]; return "(" + term(c) + term(f) + ")"
def P(s, t):
    g.step(s, t); v = g.T[(s, t)]
    print(f"{term(s)} * {term(t)} = {term(v)}   [{g.how[(s,t)]}]"); return v
x, y = 0, 1
yx = P(y, x); u = P(x, yx)
Xp = 0
q = P(Xp, P(Xp, u))
p4 = P(y, q)
P(u, p4)
xy = P(x, y); f = P(x, xy)
try:
    w = P(xy, f)
    print("y*w", term(g.T[(y, w)]), "w*u", term(g.T[(w, u)]), "u*p4", term(g.T[(u, p4)]))
except casc.G0.Conflict as e:
    print("CONFLICT", e)
