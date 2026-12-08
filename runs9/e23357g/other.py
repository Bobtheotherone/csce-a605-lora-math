import sys, json, random, collections
sys.path.insert(0, ".")
import g23357 as GG, deepdrive as DD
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
cnt, other = DD.classify(g)
print(dict(cnt))
T = g.T
def d(e): return f"{e}[{g.born[e][0]}*{g.born[e][1]}]" if e in g.born else f"{e}[gen]"
def k(p): return {"fresh": "n", "forced": "F", "decode": "D"}[g.kind[p]]
pat = collections.Counter()
for (p, q, v) in other:
    x, y, z = g.why[(p, q)]
    a = T[(y, x)]; b = T[(a, y)]; c = T[(y, z)]; dd = T[(x, c)]
    kinds = k((y, x)) + k((a, y)) + k((y, z)) + k((x, c))
    # how was d = x*c forced?  its own instance
    sub = g.why.get((x, c))
    subk = ""
    if sub:
        x2, y2, z2 = sub
        a2 = T[(y2, x2)]; c2 = T[(y2, z2)]
        subk = k((y2, x2)) + k((a2, y2)) + k((y2, z2)) + k((x2, c2))
    pat[(kinds, subk)] += 1
    if pat[(kinds, subk)] <= 2:
        print(f"inst x={d(x)} y={d(y)} z={d(z)} | a={d(a)} b={d(b)} c={d(c)} d={d(dd)} kinds={kinds}; d forced by {sub} kinds {subk}")
print(dict(pat))
