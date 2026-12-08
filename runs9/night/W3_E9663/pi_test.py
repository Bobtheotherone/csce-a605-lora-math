"""pi_test.py: does the nice (mixed) order ever create a LATE MEMBERSHIP c in M*y between two OLD elements?
(a forced product r*y = c, y != fresh w, with c not in M*y before the cascade)"""
import sys, collections, random, argparse
import casc
from casc import drive
class G(casc.G):
    def __init__(s, gens=2):
        super().__init__(gens); s.late = []; s.curw = None
    def define(self, a, b, v, why):
        work = [(a, b, v, why)]
        while work:
            a, b, v, why = work.pop()
            old = self.T.get((a, b))
            if old is not None:
                if old != v: raise casc.G0.Conflict(f"{a}*{b} = {old} but {why} forces {v}")
                continue
            # late membership test: v in M*b before?
            if why != "fresh" and b != self.curw:
                isnew = v not in self.right[b].values() if self.right[b] else True
                self.late.append((self.curw, a, b, v, why, isnew))
            self.T[(a, b)] = v; self.how[(a, b)] = why if why in ("fresh", "decode") else "law"
            self.clock += 1; self.when[(a, b)] = self.clock
            self.rev[v].append((a, b)); self.left[a][b] = v; self.right[b][a] = v
            self._work = work
            self.propagate(a, b, v)
    def step(self, a, b):
        if (a, b) in self.T: return
        self.curw = self.n
        super().step(a, b)
if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("--kmax", type=int, default=20); ap.add_argument("--seed", type=int, default=None); ap.add_argument("--gens", type=int, default=2)
    a = ap.parse_args()
    g = G(a.gens); drive(g, a.kmax, a.seed)
    c = collections.Counter((("y=w" if y == w else "y old"), ("r=w" if r == w else "r old"), "NEW membership" if isnew else "membership existed") for (w, r, y, v, why, isnew) in g.late)
    print(a, g.n, len(g.T)); 
    for k, v in c.most_common(): print("  ", v, k)
    ex = [t for t in g.late if t[5]][:5]; print("  examples of late NEW membership (w, r, y, c, why):", ex)
