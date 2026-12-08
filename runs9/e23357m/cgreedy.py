"""cgreedy.py: drive the C-configuration of E23357 in the greedy engine g23357 (level schedule first, then the
instances (x', y'', z'), (y, s, w), (x, y, s*w) for s = each small element).  Reports conflicts and the kind
(fresh / forced / decode) of the product ((s*Y)*Y)*Y, Y = s*((s*s)*s).  Evidence only."""
import sys
sys.path.insert(0, "../e23357g")
import g23357 as GG
k0 = int(sys.argv[1]); nS = int(sys.argv[2])
g, r = GG.run(k0)
print("level run:", r["status"], "elements", g.n)
st = g.step
out = []
try:
    for s in range(nS):
        t = st(s, s); ypp = st(t, s); Y = st(s, ypp); xp = st(s, Y); x = st(xp, s)
        w = 0; sw = st(s, w)
        # instances in an order that builds (x'*Y)*Y BEFORE the forcing chain exists (hostile) for odd s
        if s % 2:
            p = st(xp, Y); q = st(p, Y)
        g.drive(s, s, ypp)                  # y''*(s*Y) = s
        zp = st(s, st(s, w)); g.drive(xp, ypp, zp)     # y*x = x'
        g.drive(Y, s, w)                    # x*(Y*(s*w)) = Y
        g.drive(x, Y, sw)                   # ((Y*x)*Y)*(x*(Y*sw)) = x
        p = st(xp, Y); q = st(p, Y)
        out.append((s, q == x, g.kind[(p, Y)], g.kind[(Y, x)]))
    print("all instances driven, no conflict")
except GG.Conflict as e:
    print("CONFLICT:", e)
for o in out[:12]: print("  s=%d  ((s*Y)*Y)*Y == (s*Y)*s: %s   kind of outer product: %s   kind of Y*x: %s" % o)
