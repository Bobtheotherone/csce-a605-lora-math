"""bshape.py (2026-12-03): classify the B-type reductions of the E23357 greedy model.
B-type: p*q = v with p = [[y,v],y] (both fresh) and q reduced.  Question: is q always y, and is v always
[y'*q, y'] (a P-shape with key q)?  Evidence only (rule A1)."""
import sys, json, random, collections, time
sys.path.insert(0, "../e23357g")
import g23357 as GG
seed, ndrive, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rnd = random.Random(seed)
g, r = GG.run(6)
t0 = time.time(); done = 0; status = "no conflict"
try:
    while done < ndrive and time.time() - t0 < secs:
        n = g.n
        mode = rnd.random()
        pick = (lambda: rnd.randrange(n)) if mode < 0.4 else (lambda: n - 1 - min(n - 1, int(rnd.expovariate(1 / 50))))
        x, y, z = pick(), pick(), pick()
        if mode > 0.8:
            w = pick(); x = g.step(g.step(w, y), w)
        g.drive(x, y, z); done += 1
except GG.Conflict as e:
    status = f"CONFLICT after {done}: {e}"
T, K, born = g.T, g.kind, g.born
fresh = lambda pr: K[pr] == "fresh"
res = collections.Counter(); ex = []
for (p, q), v in list(T.items()):
    if fresh((p, q)):
        continue
    # A-type: q born (v, c)
    if q in born and born[q][0] == v:
        res["A"] += 1
        continue
    # B-type: p born (a, y), a born (y, v)
    if p in born and born[p][1] is not None:
        a, y = born[p]
        if a in born and born[a] == (y, v):
            res["B"] += 1
            res["B q==y" if q == y else "B q!=y"] += 1
            # is v a P-shape with key q: v born (a2, y2), a2 = y2*q ?
            if v in born:
                a2, y2 = born[v]
                res["B v=[y2*q,y2]" if T.get((y2, q)) == a2 else "B v other"] += 1
            else:
                res["B v generator"] += 1
            if q != y and len(ex) < 6:
                ex.append((p, q, v, y))
            continue
    res["neither"] += 1
print(json.dumps({"seed": seed, "status": status, "drives": done, "elements": g.n, "products": len(T),
                  "secs": round(time.time() - t0, 1), **dict(res)}))
d = lambda e: f"{e}=[{born[e][0]}*{born[e][1]}]" if e in born else f"{e}=gen"
for (p, q, v, y) in ex:
    print("   B with q!=y:", d(p), "*", d(q), "=", d(v), " y =", d(y))
