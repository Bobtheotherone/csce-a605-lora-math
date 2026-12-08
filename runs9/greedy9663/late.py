import collections, sys, argparse
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import greedy9663 as G
ap = argparse.ArgumentParser(); ap.add_argument("--kmax", type=int, default=30); ap.add_argument("--seed", type=int, default=None); a0 = ap.parse_args()
class A: pass
a = A(); a.kmax = a0.kmax; a.secs = 250; a.report = 10**9; a.order = "mixed"; a.seed = a0.seed
g = G.G(2); G.run_instances(g, a)
T, W = g.T, g.when
birth, btime = {}, {}
for (p, q), how in g.how.items():
    if how == "fresh":
        birth[T[(p, q)]] = (p, q); btime[T[(p, q)]] = W[(p, q)]
col = collections.defaultdict(dict)
for (p, q), v in T.items(): col[q][p] = v
# for every element b (non-generator) with birth (c, f), and every a: is b a code for a in the FINAL table?
# if so, when did the code become complete (max time of the witnessing products), relative to b's birth and to a*b?
late = collections.Counter(); ex = {}
for b, (c, f) in birth.items():
    tb = btime[b]
    for aa in range(g.n) if False else ():
        pass
# efficient: candidates a are those with c in M*a: iterate over pairs (r, a) with value c
rev = collections.defaultdict(list)
for (p, q), v in T.items(): rev[v].append((p, q))
for b, (c, f) in birth.items():
    tb = btime[b]
    for (r, aa) in rev[c]:                      # r*aa = c
        t1 = W[(r, aa)]
        for (x, q2) in rev[f]:                  # x*q2 = f, need q2 = x*aa
            if T.get((x, aa)) != q2: continue
            t2 = max(W[(x, aa)], W[(x, q2)])
            tcode = max(t1, t2, tb)            # time at which instance (x, aa, r) became complete
            ab = T.get((aa, b))
            status = "a*b undefined" if ab is None else ("a*b = x" if ab == x else "a*b != x (CONFLICT)")
            kind = ("code complete AT b's birth" if tcode == tb else "code completed AFTER b's birth (late)")
            key = (kind, status, "a*b defined before code complete" if ab is not None and W[(aa, b)] < tcode else "")
            late[key] += 1
            ex.setdefault(key, (x, aa, r, c, f, b))
for k, v in late.most_common(): print(f"{v:8d} {k} e.g. (x,a,r,c,f,b)={ex[k]}")
