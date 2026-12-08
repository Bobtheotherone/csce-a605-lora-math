"""bwit.py (2026-12-03): for each B-type reduction [[y,v],y]*q = v of the E23357 greedy model, find the witness
y*z = d with d in q*(y2*N) (v = [y2*q, y2]) and describe how y relates to q.  Evidence only (rule A1)."""
import sys, json, random, collections, time
sys.path.insert(0, "../e23357g")
import g23357 as GG
seed, ndrive, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rnd = random.Random(seed)
g, r = GG.run(6)
t0 = time.time(); done = 0
while done < ndrive and time.time() - t0 < secs:
    n = g.n; mode = rnd.random()
    pick = (lambda: rnd.randrange(n)) if mode < 0.4 else (lambda: n - 1 - min(n - 1, int(rnd.expovariate(1 / 50))))
    x, y, z = pick(), pick(), pick()
    if mode > 0.8:
        w = pick(); x = g.step(g.step(w, y), w)
    g.drive(x, y, z); done += 1
T, K, born = g.T, g.kind, g.born
def sh(e, d=3):
    if e not in born: return f"g{e}"
    if d == 0: return f"#{e}"
    a, b = born[e]; return f"[{sh(a, d-1)},{sh(b, d-1)}]"
res = collections.Counter(); shown = 0
for (p, q), v in list(T.items()):
    if K[(p, q)] == "fresh" or not (p in born): continue
    a, y = born[p]
    if not (a in born and born[a] == (y, v)) or (q in born and born[q][0] == v): continue
    a2, y2 = born[v]
    # witnesses: y*z = d, d = q*c with c = y2*w
    wits = []
    for z, d in g.row[y].items():
        for (qq, c) in g.rev[d]:
            if qq != q: continue
            if any(T.get((y2, w)) == c for w in g.col[c]) or c in g.row[y2].values():
                wits.append((z, d, c, K[(y, z)], K[(q, c)]))
    if y == q:
        rel = "y==q"
    elif y in born and born[y][0] == q:
        rel = "y=[q,_]" + ("(=[q,v])" if born[y][1] == v else "")
    else:
        rel = "other"
    kinds = sorted(set((w[3], w[4]) for w in wits))
    res[(rel, str(kinds[:3]))] += 1
    if rel == "other" and shown < 6:
        shown += 1
        print("OTHER: y =", sh(y), " q =", sh(q), " v =", sh(v), " wits:", [(sh(w[0], 2), w[3], w[4]) for w in wits[:2]])
print(json.dumps({"seed": seed, "drives": done, "elements": g.n}))
for k, c in sorted(res.items(), key=lambda t: -t[1]): print(c, k)
