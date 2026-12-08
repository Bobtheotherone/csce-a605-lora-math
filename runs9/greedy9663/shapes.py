import collections, sys, argparse
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import greedy9663 as G
ap = argparse.ArgumentParser(); ap.add_argument("--kmax", type=int, default=35); a0 = ap.parse_args()
class A: pass
a = A(); a.kmax = a0.kmax; a.secs = 250; a.report = 10**9; a.order = "mixed"
g = G.G(2)
G.run_instances(g, a)
T = g.T
birth = {}
for (p, q), how in g.how.items():
    if how == "fresh":
        birth[T[(p, q)]] = (p, q)
col = collections.defaultdict(dict)      # col[s][r] = r*s
for (p, q), v in T.items():
    col[q][p] = v
shapes = collections.Counter()
examples = {}
for (s, t), how in g.how.items():
    if how == "fresh":
        continue
    x = T[(s, t)]
    bt = birth.get(t)
    if bt is None:
        key = ("t not fresh",)
    else:
        c, f = bt
        # c in M*s ?  formal: birth[c] == (r, s);  decoded: some r with T[(r, s)] == c and how != fresh
        cf = birth.get(c)
        if cf is not None and cf[1] == s:
            cway = "c=(r,s) formal"
        elif c in col[s].values():
            cway = "c=r*s DECODED"
        else:
            cway = "c NOT in M*s (!)"
        xs = T.get((x, s))
        ff = T.get((x, xs)) if xs is not None else None
        if ff != f:
            fway = "f != x*(x*s) (!)"
        else:
            b1 = birth.get(xs)
            b2 = birth.get(f)
            fway = ("x*s formal" if b1 == (x, s) else "x*s DECODED") + " / " + ("x*(x*s) formal" if b2 == (x, xs) else "x*(x*s) DECODED")
        key = (cway, fway)
    shapes[key] += 1
    if key not in examples:
        examples[key] = (s, t, x)
print("forced products:", sum(shapes.values()))
for k, v in shapes.most_common():
    print(f"{v:8d}  {k}   e.g. {examples[k]}")
