"""p9.gfq (2026-12-03 03:2x): GF(q) tables (q = p^k, built from a brute-force irreducible polynomial) and a one-hot
SAT arithmetic class FQ with the interface of p9.affstarp.FP (var, const, scale, add, mul, lin, eq_const, eq).
Elements are ints 0..q-1 = coefficient vectors base p (x^0 first).  Human-written (rule A1): Claude, lab agent."""
import itertools


def _polymulmod(a, b, mod, p, k):
    prod = [0] * (2 * k - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            prod[i + j] = (prod[i + j] + x * y) % p
    for t in range(len(prod) - 1, k - 1, -1):            # reduce by monic mod (degree k)
        c = prod[t]
        if c:
            for s in range(k + 1):
                prod[t - k + s] = (prod[t - k + s] - c * mod[s]) % p
    return prod[:k]


class GF:
    def __init__(self, p, k=1):
        self.p, self.k, self.q = p, k, p ** k
        q = self.q
        vec = lambda a: [(a // p ** i) % p for i in range(k)]
        num = lambda v: sum(c * p ** i for i, c in enumerate(v))
        if k == 1:
            self.mod = None
            self.add = [[(a + b) % p for b in range(q)] for a in range(q)]
            self.mul = [[(a * b) % p for b in range(q)] for a in range(q)]
        else:
            mod = None
            for tail in itertools.product(range(p), repeat=k):
                cand = list(tail) + [1]                      # monic, coefficients x^0..x^k
                if cand[0] == 0:
                    continue
                if all(sum(c * pow(x, i, p) for i, c in enumerate(cand)) % p for x in range(p)) and self._irreducible(cand, p, k):
                    mod = cand
                    break
            self.mod = mod
            self.add = [[num([(x + y) % p for x, y in zip(vec(a), vec(b))]) for b in range(q)] for a in range(q)]
            self.mul = [[num(_polymulmod(vec(a), vec(b), mod, p, k)) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]
        assert all(len(set(self.mul[a][1:])) == q - 1 for a in range(1, q)), "not a field"

    @staticmethod
    def _irreducible(cand, p, k):
        # brute force: no monic factor of degree 1..k//2
        for dgr in range(1, k // 2 + 1):
            for tail in itertools.product(range(p), repeat=dgr):
                f = list(tail) + [1]
                # polynomial long division cand / f
                r = cand[:]
                for t in range(len(r) - 1, dgr - 1, -1):
                    c = r[t]
                    if c:
                        for s in range(dgr + 1):
                            r[t - dgr + s] = (r[t - dgr + s] - c * f[s]) % p
                if not any(r[:dgr]):
                    return False
        return True

    def sub(self, a, b):
        return self.add[a][self.neg[b]]


class FQ:
    """one-hot SAT arithmetic over GF(q); same interface as p9.affstarp.FP (with .p replaced by the field)."""
    def __init__(self, G):
        self.G = G
        self.p = G.q                                         # number of values (FP compatibility)
        self.nv = 0
        self.cl = []

    def _new(self):
        self.nv += 1
        return self.nv

    def var(self):
        q = self.G.q
        x = [self._new() for _ in range(q)]
        self.cl.append(list(x))
        for a in range(q):
            for b in range(a + 1, q):
                self.cl.append([-x[a], -x[b]])
        return ("v", x)

    def const(self, a):
        return ("c", a)

    def scale(self, x, a):
        G = self.G
        if x[0] == "c":
            return ("c", G.mul[x[1]][a])
        if a == 0:
            return ("c", 0)
        ai = G.inv[a]
        return ("v", [x[1][G.mul[b][ai]] for b in range(G.q)])          # (a x)[b] = x[b a^-1]

    def add(self, x, y):
        G = self.G
        if x[0] == "c" and y[0] == "c":
            return ("c", G.add[x[1]][y[1]])
        if x[0] == "c":
            x, y = y, x
        if y[0] == "c":
            k = y[1]
            return ("v", [x[1][G.sub(b, k)] for b in range(G.q)])       # (x + k)[b] = x[b - k]
        z = self.var()
        for a in range(G.q):
            for b in range(G.q):
                self.cl.append([-x[1][a], -y[1][b], z[1][G.add[a][b]]])
        return z

    def mul(self, x, y):
        G = self.G
        if x[0] == "c":
            return self.scale(y, x[1])
        if y[0] == "c":
            return self.scale(x, y[1])
        z = self.var()
        for a in range(G.q):
            for b in range(G.q):
                self.cl.append([-x[1][a], -y[1][b], z[1][G.mul[a][b]]])
        return z

    def lin(self, terms):
        acc = ("c", 0)
        for t in terms:
            acc = self.add(acc, t)
        return acc

    def eq_const(self, x, a):
        if x[0] == "c":
            if x[1] != a:
                self.cl.append([])
            return
        self.cl.append([x[1][a]])

    def neq_const(self, x, a):
        if x[0] == "c":
            if x[1] == a:
                self.cl.append([])
            return
        self.cl.append([-x[1][a]])

    def eq(self, x, y):
        if x[0] == "c":
            return self.eq_const(y, x[1])
        if y[0] == "c":
            return self.eq_const(x, y[1])
        for a in range(self.G.q):
            self.cl.append([-x[1][a], y[1][a]])
            self.cl.append([x[1][a], -y[1][a]])


if __name__ == "__main__":
    for p, k in ((2, 2), (2, 3), (3, 2), (2, 4), (5, 2), (3, 3)):
        G = GF(p, k)
        q = G.q
        # field axioms by brute force
        ok = all(G.mul[a][G.add[b][c]] == G.add[G.mul[a][b]][G.mul[a][c]] for a in range(q) for b in range(q) for c in range(q))
        ok &= all(G.mul[G.mul[a][b]][c] == G.mul[a][G.mul[b][c]] for a in range(q) for b in range(q) for c in range(q))
        ok &= all(G.add[G.add[a][b]][c] == G.add[a][G.add[b][c]] for a in range(q) for b in range(q) for c in range(q))
        ok &= all(G.mul[a][b] == G.mul[b][a] and G.add[a][b] == G.add[b][a] for a in range(q) for b in range(q))
        print(p, k, q, "mod", G.mod, "field axioms", ok)
