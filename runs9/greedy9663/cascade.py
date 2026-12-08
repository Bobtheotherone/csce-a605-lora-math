"""Anatomy of the cascade after each fresh birth in the greedy E9663 construction."""
import collections, sys, argparse
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import greedy9663 as G
ap = argparse.ArgumentParser(); ap.add_argument("--kmax", type=int, default=30); ap.add_argument("--seed", type=int, default=None); a0 = ap.parse_args()

class G2(G.G):
    """records, for every fresh birth w, the products defined in the same cascade and their generation."""
    def define(self, a, b, v, why):
        if why != "fresh":
            return super().define(a, b, v, why)
        w = v
        gen = {(a, b): 0}
        work = [(a, b, v, why, 0)]
        rec = []
        while work:
            a1, b1, v1, why1, lev = work.pop(0)
            old = self.T.get((a1, b1))
            if old is not None:
                if old != v1:
                    raise G.Conflict(f"{a1}*{b1} = {old} but {why1} forces {v1}")
                continue
            self.T[(a1, b1)] = v1; self.how[(a1, b1)] = why1 if why1 in ("fresh", "decode") else "law"
            self.clock += 1; self.when[(a1, b1)] = self.clock
            self.rev[v1].append((a1, b1)); self.left[a1][b1] = v1; self.right[b1][a1] = v1
            if (a1, b1) != (a, b):
                side = "w*old" if a1 == w and b1 != w else ("old*w" if b1 == w and a1 != w else ("w*w" if a1 == b1 == w else "old*old"))
                rec.append((lev, side))
            self._work = []
            self.propagate(a1, b1, v1)
            for item in self._work:
                work.append(item + (lev + 1,))
        CASC.append(rec)

CASC = []
class A: pass
a = A(); a.kmax = a0.kmax; a.secs = 250; a.report = 10**9; a.order = "mixed"; a.seed = a0.seed
g = G2(2); G.run_instances(g, a)
ok, n, bad = G.verify(g)
print("verify:", ok, n)
sizes = collections.Counter(len(r) for r in CASC)
sides = collections.Counter(s for r in CASC for (_, s) in r)
levs = collections.Counter((l, s) for r in CASC for (l, s) in r)
print("fresh births:", len(CASC), "| cascade sizes (#forced products):", sorted(sizes.items())[:12], "max", max(sizes))
print("forced products by side:", dict(sides))
print("by (level, side):", sorted(levs.items()))
