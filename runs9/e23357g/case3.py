"""targeted Case-3 test: for chains y*z = c, x*c = d with x*c REDUCED, drive the instance (x, y, z) (this defines y*x
and (y*x)*y if needed) and record: conflict?  y*x fresh?  (y*x)*y fresh?"""
import sys, json, random, collections
sys.path.insert(0, ".")
import g23357 as GG
seed = int(sys.argv[1]); ndrive = int(sys.argv[2]); ntarget = int(sys.argv[3]); rounds = int(sys.argv[4])
rnd = random.Random(seed)
g, r = GG.run(6)
def rdrive(m):
    for _ in range(m):
        n = g.n
        mode = rnd.random()
        pick = (lambda: rnd.randrange(n)) if mode < 0.4 else (lambda: n - 1 - min(n - 1, int(rnd.expovariate(1 / 50))))
        x, y, z = pick(), pick(), pick()
        if mode > 0.8:
            w = pick(); x = g.step(g.step(w, y), w)
        g.drive(x, y, z)
res = collections.Counter()
try:
    for rd in range(rounds):
        rdrive(ndrive)
        chains = []
        for (x, c), d in list(g.T.items()):
            if g.kind[(x, c)] == "fresh": continue
            for (y, z) in list(g.rev[c]):
                chains.append((x, y, z))
        rnd.shuffle(chains)
        for (x, y, z) in chains[:ntarget]:
            had = (y, x) in g.T
            g.drive(x, y, z)
            a = g.T[(y, x)]
            res["driven"] += 1
            res[f"y*x {'pre' if had else 'new'} {'fresh' if g.kind[(y, x)] == 'fresh' else 'REDUCED'}"] += 1
            res[f"(y*x)*y {'fresh' if g.kind[(a, y)] == 'fresh' else 'REDUCED'}"] += 1
    status = "no conflict"
except GG.Conflict as e:
    status = f"CONFLICT: {e}"
print(json.dumps({"seed": seed, "status": status, "elements": g.n, "products": len(g.T), **dict(res)}))
