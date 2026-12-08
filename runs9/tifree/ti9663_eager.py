"""runs9/tifree/ti9663_eager.py (2026-12-03 14:2x): EAGER closure for the E9663 TI greedy (agent-derived, A1).
Adds DERIVED column elements before their witnesses exist.  Rule R2 (sound in every TI model):
  for every x:  n_x^-1 in Col,  where c_x = x^-1 f(x) and n_x = x f(c_x) = x*(e*x).
Proof: Col is nonempty (c_e); pick d0 in Col and W = d0 f(d0^-1 m_x), so f(W) = x by Psi and c_W = W^-1 x in Col.
Psi at (d, x') = (c_W, W^-1): m_{W^-1} = W^-1 f(x), q = c_W^-1 m_{W^-1} = c_x, point W' = c_W f(c_x) = W^-1 n_x,
value W^-1; hence c_{W'} = W'^-1 W^-1 = n_x^-1.
So a conflict of the eager greedy still means: NO TI model extends the current partial f."""
from collections import defaultdict
import ti9663 as T
from ti9663 import mul, inv


class Eager(T.TI9663):
    def __init__(self, rules=("R2",)):
        super().__init__()
        self.Cby = defaultdict(set)      # c -> {x : c_x = c}
        self.rules = set(rules)
        self.nvirt = 0

    def add_col(self, d, tag):
        if d in self.Col:
            return
        self.Col[d] = tag
        for m, x in list(self.M.items()):
            q = mul(inv(d), m)
            if q in self.F:
                self.force(d, x, q)

    def try_n(self, x):
        fx = self.F.get(x)
        if fx is None:
            return
        c = mul(inv(x), fx)
        fc = self.F.get(c)
        if fc is None:
            return
        d = inv(mul(x, fc))
        if d not in self.Col:
            self.nvirt += 1
            self.add_col(d, ("virt", x))

    def propagate(self):
        while self.ev:
            if self.conflicts:
                return
            p, v = self.ev.popleft()
            d = mul(inv(p), v)
            self.Cby[d].add(p)
            self.add_col(d, p)
            if "R2" in self.rules:
                self.try_n(p)
                for x in list(self.Cby.get(p, ())):
                    self.try_n(x)
            self.add_m(inv(p))
            for xi in list(self.Finv.get(p, ())):
                self.add_m(inv(xi))
            pi = inv(p)
            for m, x in list(self.M.items()):
                dd = mul(m, pi)
                if dd in self.Col:
                    self.force(dd, x, p)
