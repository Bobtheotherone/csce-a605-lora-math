"""test candidate lemmas of the E23357 greedy model on large greedy states (evidence only)."""
import sys, json, random, collections
sys.path.insert(0, ".")
import g23357 as GG
seed = int(sys.argv[1]); ndrive = int(sys.argv[2])
rnd = random.Random(seed)
g, r = GG.run(6)
done = 0
while done < ndrive:
    n = g.n
    mode = rnd.random()
    pick = (lambda: rnd.randrange(n)) if mode < 0.4 else (lambda: n - 1 - min(n - 1, int(rnd.expovariate(1 / 50))))
    x, y, z = pick(), pick(), pick()
    if mode > 0.8:
        w = pick(); x = g.step(g.step(w, y), w)
    g.drive(x, y, z); done += 1
T = g.T; K = g.kind
fresh = lambda p: K[p] == "fresh"
res = collections.Counter()
# L1: (y*x)*y is always fresh (over all defined chains)
for (y, x), a in list(T.items()):
    b = T.get((a, y))
    if b is None: continue
    res["L1 chains"] += 1
    if not fresh((a, y)): res["L1 FAIL (y*x)*y reduced"] += 1
# L2: x*(y*z) reduced  =>  y*x fresh and (y*x)*y fresh  (over all defined chains y*z=c, x*c=d)
for (y, z), c in list(T.items()):
    for x, d in g.col[c].items():
        if fresh((x, c)): continue
        res["L2 chains (d reduced)"] += 1
        a = T.get((y, x))
        if a is None: res["L2 y*x undefined"] += 1; continue
        if not fresh((y, x)): res["L2 FAIL y*x reduced"] += 1
# P1: for every reduced product, does the A-condition hold, the B-condition hold, both?
def condA(p, q, v):
    if q not in g.born or g.born[q][0] != v: return False
    x, c = g.born[q]
    for y, a in g.col[x].items():              # y*x = a
        if T.get((a, y)) == p and any(True for (yy, zz) in g.rev[c] if yy == y):
            return True
    return False
def condB(p, q, v):
    if p not in g.born: return False
    a, y = g.born[p]
    if a not in g.born or g.born[a] != (y, v): return False
    return any(T.get((v, c)) == q and not fresh((v, c)) for (yy, zz), c in [((y, z2), c2) for z2, c2 in g.row[y].items()])
for (p, q), v in list(T.items()):
    if fresh((p, q)): continue
    A, B = condA(p, q, v), condB(p, q, v)
    res[f"reduced: A={A} B={B}"] += 1
# does the B-condition ever hold at a FRESH pair (i.e. B would demand a reduction that the greedy did not make)?
nb = 0
for (p, q), v in list(T.items()):
    if not fresh((p, q)): continue
    if p in g.born:
        a, y = g.born[p]
        if a in g.born and g.born[a][0] == y:
            xx = g.born[a][1]
            for z2, c2 in g.row[y].items():
                if T.get((xx, c2)) == q and not fresh((xx, c2)):
                    nb += 1; break
res["B-condition at a fresh pair (should be 0)"] = nb
print(json.dumps({"seed": seed, "elements": g.n, "products": len(T), **dict(res)}, indent=0))
