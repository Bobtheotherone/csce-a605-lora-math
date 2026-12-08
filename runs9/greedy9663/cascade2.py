"""Requirements raised in each cascade, including those already satisfied, by level and side; plus how often step() decodes."""
import collections, sys, argparse
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import greedy9663 as G
ap = argparse.ArgumentParser(); ap.add_argument("--kmax", type=int, default=30); ap.add_argument("--seed", type=int, default=None); a0 = ap.parse_args()
HITS = collections.Counter()
class G3(G.G):
    lev = 0; w = None
    def require(self, y, p4, x, why):
        old = self.T.get((y, p4))
        w = self.w
        side = ("w*w" if y == p4 == w else "w*old" if y == w else "old*w" if p4 == w else "old*old")
        HITS[(self.lev + 1, side, "new" if old is None else ("same" if old == x else "CONFLICT"))] += 1
        return super().require(y, p4, x, why)
    def define(self, a, b, v, why):
        if why != "fresh":
            self.w = None
            return super().define(a, b, v, why)
        self.w = v
        work = [(a, b, v, why, 0)]
        while work:
            a1, b1, v1, why1, lev = work.pop(0)
            old = self.T.get((a1, b1))
            if old is not None:
                if old != v1: raise G.Conflict("conflict")
                continue
            self.T[(a1, b1)] = v1; self.how[(a1, b1)] = why1 if why1 in ("fresh", "decode") else "law"
            self.clock += 1; self.when[(a1, b1)] = self.clock
            self.rev[v1].append((a1, b1)); self.left[a1][b1] = v1; self.right[b1][a1] = v1
            self._work = []; self.lev = lev
            self.propagate(a1, b1, v1)
            for item in self._work: work.append(item + (lev + 1,))
class A: pass
a = A(); a.kmax = a0.kmax; a.secs = 250; a.report = 10**9; a.order = "mixed"; a.seed = a0.seed
g = G3(2); G.run_instances(g, a)
print("verify:", G.verify(g)[:2])
print("how products were defined:", dict(collections.Counter(g.how.values())))
for k, v in sorted(HITS.items()): print(f"  level {k[0]} {k[1]:8s} {k[2]:8s} {v}")
