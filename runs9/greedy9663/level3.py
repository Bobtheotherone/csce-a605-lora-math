"""For level-2 products w*u = y' and level-3 requirements u*u' = x'': is y' = y (diagonal)? which older witness r has r*u = y'?"""
import collections, sys, argparse
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import greedy9663 as G
ap = argparse.ArgumentParser(); ap.add_argument("--kmax", type=int, default=28); ap.add_argument("--seed", type=int, default=None); a0 = ap.parse_args()
L2, L3 = [], []
class G4(G.G):
    lev = 0; wcur = None
    def require(self, y, p4, x, why):
        if self.lev + 1 == 3:
            old = self.T.get((y, p4))
            L3.append((self.wcur, y, p4, x, "NEW" if old is None else ("already" if old == x else "CONFLICT")))
        return super().require(y, p4, x, why)
    def define(self, a, b, v, why):
        if why != "fresh":
            return super().define(a, b, v, why)
        w = v; self.wcur = w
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
            if lev == 2: L2.append((w, a1, b1, v1))
            self._work = []; self.lev = lev
            self.propagate(a1, b1, v1)
            for item in self._work: work.append(item + (lev + 1,))
        self.lev = 0
class A: pass
a = A(); a.kmax = a0.kmax; a.secs = 250; a.report = 10**9; a.order = "mixed"; a.seed = a0.seed
g = G4(2); G.run_instances(g, a)
T, W = g.T, g.when
birth = {T[k]: k for k, h in g.how.items() if h == "fresh"}
# level 2: w*u = y'.  u born (x_y, f') with f' = y'*(y'*w).  Which y in Y_w gives x_y = left factor of birth(u)?
diag = collections.Counter()
for (w, ww, u, yp) in L2:
    xy = birth[u][0]
    ys = [y for y in g.right[w] if g.T[(y, w)] == xy]          # y*w = x_y
    diag["y' in {y : y*w = left(birth u)}" if yp in ys else "y' different from every such y"] += 1
print("level-2 products:", len(L2), dict(diag))
# level 3: u*u' = x''. older witnesses r != w with r*u = y' (= left factor of birth u'), defined before w's birth
kinds = collections.Counter(); ex = {}
for (w, u, up, x2, st) in L3:
    yp = birth[up][0]
    tw = W[birth[w]]
    wit = [r for r, val in g.right[u].items() if val == yp and r != w]
    older = [r for r in wit if W[(r, u)] < tw]
    k = (st, "older witness exists" if older else ("only later witnesses" if wit else "w is the only witness"))
    if older:
        r = older[0]
        k = k + ("r born with the same right factor as w" if r in birth and birth[r][1] == birth[w][1] else "r's birth differs in the right factor",)
    kinds[k] += 1; ex.setdefault(k, (w, u, up, x2))
print("level-3 requirements:", len(L3))
for k, v in kinds.most_common(): print(f"  {v:6d} {k}  e.g. (w,u,u',x'')={ex[k]}")
