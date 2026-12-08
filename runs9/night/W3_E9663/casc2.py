"""casc2.py: random-order drivers; cascade shape statistics."""
import sys, collections, random, argparse
from casc import G, drive
import casc
def rand_drive(g, steps, rnd, mode):
    for _ in range(steps):
        if mode == "uniform":
            a = rnd.randrange(g.n); b = rnd.randrange(g.n)
        elif mode == "small":
            m = max(2, int(g.n ** 0.5)); a = rnd.randrange(m); b = rnd.randrange(m)
        elif mode == "mix":
            # one small, one arbitrary; or instance completion
            r = rnd.random()
            m = max(2, int(g.n ** 0.5))
            if r < 0.3: a = rnd.randrange(m); b = rnd.randrange(g.n)
            elif r < 0.6: a = rnd.randrange(g.n); b = rnd.randrange(m)
            else:
                x, y, z = (rnd.randrange(m) for _ in range(3))
                g.step(z, y); p1 = g.T[(z, y)]
                g.step(x, y); p2 = g.T[(x, y)]
                g.step(x, p2); p3 = g.T[(x, p2)]
                g.step(p1, p3); continue
        g.step(a, b)
def report(g):
    print("elements", g.n, "products", len(g.T), "fresh", len(g.born))
    sizes = collections.Counter(c[4] for c in g.casc)
    print("cascade sizes:", sorted(sizes.items()))
    kinds = collections.Counter(); ex = {}
    for (a0, b0, w, lst, _) in g.casc:
        for (y, p4, x, why, isnew) in lst:
            key = ("NEW" if isnew else "already", "y=w" if y == w else "y old", "p4=w" if p4 == w else "p4 old", "x=w" if x == w else "x old")
            kinds[key] += 1
            ex.setdefault(key, (a0, b0, w, y, p4, x, why))
    for k, v in kinds.most_common(): print(v, k, ex.get(k))
if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--steps", type=int, default=5000); ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--gens", type=int, default=2); ap.add_argument("--mode", default="mix")
    a = ap.parse_args()
    g = G(a.gens); rand_drive(g, a.steps, random.Random(a.seed), a.mode)
    report(g)
    ok, n, bad = casc.G0.verify(g); print("verify", ok, n, bad)
