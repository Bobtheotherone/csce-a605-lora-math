"""casc.py (W3_E9663): instrumented greedy run for E9663; records the cascade of every fresh product.
agent-derived machinery; evidence only."""
import sys, collections, random, argparse
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import greedy9663 as G0

class G(G0.G):
    def __init__(self, gens=2):
        super().__init__(gens)
        self.born = {}
        self.casc = []        # list of cascades; each: (a,b,w,[(y,p4,x,(x,y,z))...])
        self.cur = None
    def require(self, y, p4, x, why):
        old = self.T.get((y, p4))
        if old is None:
            self.forced += 1
            self._work.append((y, p4, x, why))
        elif old != x:
            raise G0.Conflict(f"{y}*{p4} = {old} but law instance {why} needs {x}")
        if self.cur is not None:
            self.cur.append((y, p4, x, why, old is None))
    def step(self, a, b):
        if (a, b) in self.T:
            return
        xs = self.forced_value(a, b)
        assert not xs, "structure was not closed"
        w = self.new()
        self.born[w] = (a, b)
        self.cur = []
        n0 = len(self.T)
        self.define(a, b, w, "fresh")
        self.casc.append((a, b, w, self.cur, len(self.T) - n0 - 1))
        self.cur = None

def drive(g, kmax, seed=None, order="mixed"):
    rnd = random.Random(seed) if seed is not None else None
    for k in range(1, kmax + 1):
        pairs = [(a, k - 1) for a in range(k)] + [(k - 1, a) for a in range(k - 1)]
        if rnd: rnd.shuffle(pairs)
        for a, b in pairs:
            g.step(a, b)
        trip = [(x, y, z) for x in range(k) for y in range(k) for z in range(k) if max(x, y, z) == k - 1]
        if rnd: rnd.shuffle(trip)
        for x, y, z in trip:
            g.step(z, y); p1 = g.T[(z, y)]
            g.step(x, y); p2 = g.T[(x, y)]
            g.step(x, p2); p3 = g.T[(x, p2)]
            g.step(p1, p3); p4 = g.T[(p1, p3)]
            assert g.T.get((y, p4)) == x

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=20); ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--gens", type=int, default=2)
    a = ap.parse_args()
    g = G(a.gens); drive(g, a.kmax, a.seed)
    print("elements", g.n, "products", len(g.T), "fresh", len(g.born))
    sizes = collections.Counter(c[4] for c in g.casc)
    print("cascade sizes (number of forced NEW products):", sorted(sizes.items()))
    # classify forced products in cascades by old/new
    kinds = collections.Counter()
    ex = {}
    for (a0, b0, w, lst, _) in g.casc:
        for (y, p4, x, why, isnew) in lst:
            if not isnew: 
                kinds[("already",)] += 1; continue
            key = ("y=w" if y == w else "y old", "p4=w" if p4 == w else "p4 old", "x=w" if x == w else "x old")
            kinds[key] += 1
            ex.setdefault(key, (a0, b0, w, y, p4, x, why))
    for k, v in kinds.most_common(): print(v, k, ex.get(k))
