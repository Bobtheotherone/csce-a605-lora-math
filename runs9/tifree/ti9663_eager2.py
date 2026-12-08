"""runs9/tifree/ti9663_eager2.py (2026-12-03 15:4x): eager closure with R2 and the CROSS rule R2x (agent-derived).
R2x (sound in every TI model): let two configurations (d1, x1), (d2, x2) share q = d1^-1 m_x1 = d2^-1 m_x2
(d1, d2 in Col; q defined or not).  With u = b_x1 b_x2^-1 and q'' = u c_x2:  (x2 u^-1 f(q''))^-1 is in Col.
Proof: in a model let W_i = d_i f(q) -> x_i.  Psi at (c_W1, W2^-1): m_{W2^-1} = W2^-1 f(x2), the completion point is
c_W1^-1 m_{W2^-1} = x1^-1 d1 d2^-1 f(x2) = b_x1 b_x2^-1 c_x2 = q'' (d1 d2^-1 = m_x1 m_x2^-1), the forced point
W'' = c_W1 f(q'') has value W2^-1, so c_W'' = f(q'')^-1 c_W1^-1 W2^-1 = f(q'')^-1 b_x1 m_x2^-1 = (x2 u^-1 f(q''))^-1.
u = e is R2.  Configurations are stored for ALL q (|Col| x |M| entries): fuzz-scale states only."""
from collections import defaultdict
from ti9663 import mul, inv
import ti9663_eager as TE


class Eager2(TE.Eager):
    def __init__(self, rules=("R2", "R2x")):
        super().__init__(rules)
        self.cfg = {}                       # q -> (set of b, set of x)
        self.wait = defaultdict(list)       # point -> [(b1, x2)]
        self.nx = 0

    def bx(self, x):
        a = self.F.get(inv(x))
        return None if a is None else self.F.get(a)

    def r2x(self, b1, x2):
        fx2 = self.F.get(x2)
        if fx2 is None:
            self.wait[x2].append((b1, x2)); return
        b2 = self.bx(x2)
        u = mul(b1, inv(b2))
        q2 = mul(u, mul(inv(x2), fx2))
        fq = self.F.get(q2)
        if fq is None:
            self.wait[q2].append((b1, x2)); return
        d = inv(mul(mul(x2, inv(u)), fq))
        if d not in self.Col:
            self.nx += 1
            self.add_col(d, ("virt", ("x", b1, x2)))

    def add_cfg(self, q, x, b):
        e = self.cfg.get(q)
        if e is None:
            self.cfg[q] = ({b}, {x}); return
        bs, xs = e
        if x in xs and b in bs:
            return
        if "R2x" in self.rules:
            for b1 in list(bs):
                if b1 != b:
                    self.r2x(b1, x)
            for x2 in list(xs):
                b2 = self.bx(x2)
                if b2 != b:
                    self.r2x(b, x2)
        bs.add(b); xs.add(x)

    def add_col(self, d, tag):
        if d in self.Col:
            return
        self.Col[d] = tag
        for m, x in list(self.M.items()):
            q = mul(inv(d), m)
            self.add_cfg(q, x, mul(inv(x), m))
            if q in self.F:
                self.force(d, x, q)

    def add_m(self, x):
        a = self.F.get(inv(x))
        if a is None or a not in self.F:
            return
        m = mul(x, self.F[a])
        old = self.M.get(m)
        if old is not None:
            if old != x:
                self.conflicts.append({"m_collision": m, "x1": old, "x2": x})
            return
        self.M[m] = x
        b = self.F[a]
        for d in list(self.Col):
            q = mul(inv(d), m)
            self.add_cfg(q, x, b)
            if q in self.F:
                self.force(d, x, q)

    def propagate(self):
        while self.ev:
            if self.conflicts:
                return
            p, v = self.ev.popleft()
            for b1, x2 in self.wait.pop(p, ()):
                self.r2x(b1, x2)
            self.ev.appendleft(None)        # marker so the parent loop body runs for (p, v)
            self.ev.popleft()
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
