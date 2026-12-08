import sys, collections, random
from casc import G, drive
import casc2
sys.setrecursionlimit(10000)
g = G(2); drive(g, int(sys.argv[1]) if len(sys.argv) > 1 else 20, None)
def term(v, depth=0):
    if v < 2: return "ab"[v]
    c, f = g.born[v]
    return "(" + term(c) + term(f) + ")"
def name(v):
    t = term(v)
    return f"{v}:{t}" if len(t) < 60 else f"{v}:<{len(t)}>"
shown = 0
for (a0, b0, w, lst, nnew) in g.casc:
    if nnew >= 3 and shown < 3:
        shown += 1
        print("=== fresh", name(a0), "*", name(b0), "=", w)
        for (y, p4, x, why, isnew) in lst:
            print("   ", "NEW" if isnew else "old", name(y), "*", name(p4), "=", name(x), why)
# old-old already events
cnt = 0
for (a0, b0, w, lst, nnew) in g.casc:
    for (y, p4, x, why, isnew) in lst:
        if y != w and p4 != w and cnt < 6:
            cnt += 1
            print("--- fresh", name(a0), "*", name(b0), "=", w, ": old-old", name(y), "*", name(p4), "=", name(x), why, "how:", g.how[(y, p4)])
