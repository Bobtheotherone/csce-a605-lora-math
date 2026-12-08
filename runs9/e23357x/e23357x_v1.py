"""runs9/e23357x/e23357x.py (2026-12-03): an EXPLICIT recursive candidate model for E23357
    x = ((y*x)*y)*(x*(y*z))
on terms over infinitely many generators.  Agent-derived (rule A1); evidence only, not a proof, not Lean.

Elements are terms (hash-consed ints); a generator has L = R = -1.  N = the terms all of whose compound subterms are
formal products.  p*q = red(p, q) if a rule applies, else the formal term [p, q]:
  RA: p = [u, y], q = [x, c] compound, y*x = u and c in Im L_y          -> x
  RB: p = [[y, x], y] and q in Qred(x, y)                                -> x
where (hand derivation, exact if "fresh generator" witnesses exist; verify mode builds and checks every one):
  Im L_y     = {[y, w] in N}  U  {v : R(y)*v = L(y)}       (second part only for compound y)
  Qred(x, y) = the REDUCED values of x*w, w in Im L_y        (a finite set of subterms of x and y; see qred())
Every recursive call has a smaller total size, so the definition is well founded.

  python runs9/e23357x/e23357x.py law SEED N_TRIPLES [verify]
  python runs9/e23357x/e23357x.py greedy KMAX [verify]
  python runs9/e23357x/e23357x.py target SEED N [verify]
"""
import collections
import json
import random
import sys
import threading
import time


class IllDefined(Exception):
    pass


class WitnessFail(Exception):
    pass


class Model:
    def __init__(self, verify=False):
        self.L, self.R, self.S = [], [], []
        self.key = {}
        self.rmemo, self.qmemo = {}, {}
        self.verify = verify
        self.stats = collections.Counter()
        self.ngen = 0

    # ------------------------------------------------------------------ terms
    def gen(self):
        i = len(self.L)
        self.L.append(-1)
        self.R.append(-1)
        self.S.append(1)
        self.ngen += 1
        return i

    def mk(self, a, b):
        i = self.key.get((a, b))
        if i is None:
            i = len(self.L)
            self.L.append(a)
            self.R.append(b)
            self.S.append(self.S[a] + self.S[b] + 1)
            self.key[(a, b)] = i
        return i

    def show(self, t, depth=6):
        if self.L[t] < 0:
            return f"g{t}"
        if depth == 0:
            return "…"
        return "[" + self.show(self.L[t], depth - 1) + "," + self.show(self.R[t], depth - 1) + "]"

    # ------------------------------------------------------------------ operation
    def mul(self, p, q):
        r = self.red(p, q)
        return self.mk(p, q) if r is None else r

    def red(self, p, q):
        k = (p, q)
        if k in self.rmemo:
            return self.rmemo[k]
        L, R = self.L, self.R
        vals = set()
        if L[p] >= 0 and L[q] >= 0:
            u, y = L[p], R[p]
            x, c = L[q], R[q]
            if self.mul(y, x) == u and self.inim(c, y):
                vals.add(x)
                self.stats["RA"] += 1
        lp = L[p]
        if lp >= 0 and L[lp] >= 0 and L[lp] == R[p]:
            y, x = R[p], R[lp]
            if q in self.qred(x, y):
                vals.add(x)
                self.stats["RB"] += 1
        if len(vals) > 1:
            raise IllDefined(f"{self.show(p)} * {self.show(q)}: values {[self.show(v) for v in vals]}")
        r = vals.pop() if vals else None
        self.rmemo[k] = r
        return r

    def formal(self, p, q):
        """p*q, asserting it is formal (used only for witnesses)"""
        r = self.mul(p, q)
        if r != self.mk(p, q):
            raise WitnessFail(f"witness product {self.show(p)} * {self.show(q)} is not formal")
        return r

    def inim(self, c, y):
        """c in Im L_y"""
        L, R = self.L, self.R
        if L[c] >= 0 and L[c] == y:
            return True
        if L[y] >= 0 and self.mul(R[y], c) == L[y]:
            if self.verify:
                self.vw_inim(c, y)
            return True
        return False

    def vw_inim(self, c, y):
        """witness for c in Im L_y via RA: w = [c, [R(y), g]] with g fresh; checks y*w = c"""
        key = ("inim", c, y)
        if key in self.rmemo:
            return
        self.rmemo[key] = True
        g = self.gen()
        cp = self.formal(self.R[y], g)
        w = self.formal(c, cp)
        if self.mul(y, w) != c:
            raise WitnessFail(f"inim witness: {self.show(y)} * {self.show(w)} != {self.show(c)}")
        self.stats["witness inim"] += 1

    def qred(self, x, y):
        """the reduced values of x*w for w in Im L_y (a frozenset of elements)"""
        k = (x, y)
        if k in self.qmemo:
            return self.qmemo[k]
        L, R = self.L, self.R
        vals = set()
        if L[x] >= 0:
            s, b = L[x], R[x]
            # w = [y, c'] (formal type), c' = [b, g] fresh: x*w = y by RA iff b*y = s
            if self.mul(b, y) == s:
                vals.add(y)
                if self.verify:
                    self.vw_q1(x, y)
            if L[y] >= 0:
                a, t = R[y], L[y]
                # w with a*w = t (second part of Im L_y)
                if L[t] >= 0 and L[t] == a:                       # formal: t = [a, w]
                    w = R[t]
                    if L[w] >= 0 and self.mul(b, L[w]) == s and self.inim(R[w], b):
                        vals.add(L[w])
                if L[a] >= 0:
                    s2, b2 = L[a], R[a]
                    # RA preimage w = [t, c2], c2 in Im L_b2; x*w = t needs b*t = s and c2 in Im L_b too
                    if self.mul(b2, t) == s2 and self.mul(b, t) == s:
                        if self.inter(b, b2, lambda c2, t=t: self.red(t, c2) is None):
                            vals.add(t)
                    # RB preimage: a = [[b2, t], b2], w in Qred(t, b2)
                    if L[s2] >= 0 and L[s2] == b2 and R[s2] == t:
                        for w in self.qred(t, b2):
                            if L[w] >= 0 and self.mul(b, L[w]) == s and self.inim(R[w], b):
                                vals.add(L[w])
            # RB on x*w: x = [[b, v], b], w in Qred(v, b) and w in Im L_y
            if L[s] >= 0 and L[s] == b:
                v = R[s]
                for w in self.qred(v, b):
                    if self.inim(w, y):
                        vals.add(v)
                        break
        r = frozenset(vals)
        self.qmemo[k] = r
        return r

    def vw_q1(self, x, y):
        key = ("q1", x, y)
        if key in self.rmemo:
            return
        self.rmemo[key] = True
        g = self.gen()
        cp = self.formal(self.R[x], g)
        w = self.formal(y, cp)
        if self.mul(x, w) != y:
            raise WitnessFail(f"q1 witness: {self.show(x)} * {self.show(w)} != {self.show(y)}")
        self.stats["witness q1"] += 1

    def imparts(self, b):
        """Im L_b = [b, *]  U  [L(b), Im L_b3] (if R(b) = [s3, b3] with b3*L(b) = s3)  U  a finite set"""
        L, R = self.L, self.R
        fams = [(b, None)]
        fin = []
        if L[b] >= 0:
            a, t = R[b], L[b]
            if L[t] >= 0 and L[t] == a:
                fin.append(R[t])
            if L[a] >= 0:
                s3, b3 = L[a], R[a]
                if self.mul(b3, t) == s3:
                    fams.append((t, b3))
                if L[s3] >= 0 and L[s3] == b3 and R[s3] == t:
                    fin.extend(self.qred(t, b3))
        return fams, fin

    def inter(self, b1, b2, cond):
        """exists c in Im L_b1 ∩ Im L_b2 with cond(c)"""
        if b1 == b2:
            if self.verify:
                self.vw_inter_fresh(b1, b2, None, cond)
            return True
        f1, n1 = self.imparts(b1)
        f2, n2 = self.imparts(b2)
        for c in n1:
            if self.inim(c, b2) and self.inim(c, b1) and cond(c):
                return True
        for c in n2:
            if self.inim(c, b1) and self.inim(c, b2) and cond(c):
                return True
        for (l1, s1) in f1:
            for (l2, s2) in f2:
                if l1 != l2:
                    continue
                if s1 is None or s2 is None or s1 == s2:
                    if self.verify:
                        self.vw_inter_fresh(b1, b2, (l1, s1 if s1 is not None else s2), cond)
                    return True
                if self.inter(s1, s2, lambda w, l1=l1: self.red(l1, w) is None and cond(self.mk(l1, w))):
                    return True
        return False

    def vw_inter_fresh(self, b1, b2, fam, cond):
        g = self.gen()
        if fam is None:
            c = self.formal(b1, g)
        else:
            l, s = fam
            w = self.formal(s, g) if s is not None else g
            c = self.formal(l, w)
        if not (self.inim(c, b1) and self.inim(c, b2) and cond(c)):
            raise WitnessFail(f"inter witness {self.show(c)} for {self.show(b1)}, {self.show(b2)}")
        self.stats["witness inter"] += 1

    # ------------------------------------------------------------------ the law
    def law(self, x, y, z):
        a = self.mul(y, x)
        b = self.mul(a, y)
        c = self.mul(y, z)
        d = self.mul(x, c)
        r = self.mul(b, d)
        self.stats["L1 ok" if b == self.mk(a, y) else "L1 FAIL"] += 1
        if d != self.mk(x, c):
            self.stats["d reduced"] += 1
            self.stats["L2 ok" if a == self.mk(y, x) else "L2 FAIL"] += 1
        return r == x


def run_law(seed, ntrip, verify, gens=3, secs=600):
    rnd = random.Random(seed)
    M = Model(verify)
    E = [M.gen() for _ in range(gens)]
    seen = set(E)
    bad = []
    t0 = time.time()
    k = 0
    for k in range(ntrip):
        # grow: a few random products, biased to recent elements
        for _ in range(2):
            a = E[min(len(E) - 1, int(len(E) * (1 - rnd.random() ** 2)))] if rnd.random() < 0.5 else rnd.choice(E)
            b = rnd.choice(E)
            c = M.mul(a, b)
            if c not in seen and M.S[c] < 400:
                seen.add(c)
                E.append(c)
        x, y, z = rnd.choice(E), rnd.choice(E), rnd.choice(E)
        ok = M.law(x, y, z)
        for e in (M.mul(y, x), M.mul(M.mul(y, x), y), M.mul(y, z), M.mul(x, M.mul(y, z))):
            if e not in seen and M.S[e] < 400:
                seen.add(e)
                E.append(e)
        if not ok:
            bad.append((x, y, z))
            if len(bad) <= 5:
                print("LAW FAILS", M.show(x), M.show(y), M.show(z), flush=True)
        if time.time() - t0 > secs:
            break
    return {"mode": "law", "seed": seed, "triples": k + 1, "bad": len(bad), "elements": len(E),
            "terms": len(M.L), "gens_used": M.ngen, "secs": round(time.time() - t0, 1), "stats": dict(M.stats)}


def run_target(seed, n, verify, secs=600):
    """triples built to make x*(y*z) reduced (rule RB) and deeper shapes"""
    rnd = random.Random(seed)
    M = Model(verify)
    E = [M.gen() for _ in range(3)]
    bad = 0
    t0 = time.time()
    i = 0
    for i in range(n):
        pick = lambda: rnd.choice(E)
        mode = rnd.randrange(4)
        b, y = pick(), pick()
        if mode == 0:            # x = (b*y)*b, z in Im-shapes: x*(y*z) reduced via RA
            x = M.mul(M.mul(b, y), b)
            z = pick()
        elif mode == 1:          # y compound of the law's own shapes
            y0, x0 = pick(), pick()
            y = M.mul(M.mul(y0, x0), y0)
            x = M.mul(M.mul(b, y), b)
            z = pick()
        elif mode == 2:          # nested: x = (b*v)*b with v = (b'*y)*b'
            b2 = pick()
            v = M.mul(M.mul(b2, y), b2)
            x = M.mul(M.mul(b, v), b)
            z = pick()
        else:
            x, y, z = pick(), pick(), pick()
        if not M.law(x, y, z):
            bad += 1
            if bad <= 5:
                print("LAW FAILS", mode, M.show(x), M.show(y), M.show(z), flush=True)
        for e in (x, M.mul(y, x), M.mul(M.mul(y, x), y), M.mul(y, z), M.mul(x, M.mul(y, z))):
            if M.S[e] < 300:
                E.append(e)
        if time.time() - t0 > secs:
            break
    return {"mode": "target", "seed": seed, "triples": i + 1, "bad": bad, "terms": len(M.L), "gens_used": M.ngen,
            "secs": round(time.time() - t0, 1), "stats": dict(M.stats)}


def run_greedy(kmax, verify):
    sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e23357g")
    import g23357
    g, info = g23357.run(kmax, gens=2, secs=3000)
    M = Model(verify)
    term = {0: M.gen(), 1: M.gen()}
    nonformal_birth = 0
    for v in sorted(g.born):
        a, b = g.born[v]
        term[v] = M.mk(term[a], term[b])
        if M.mul(term[a], term[b]) != term[v]:
            nonformal_birth += 1
    agree = disagree = 0
    ex = []
    for (a, b), v in g.T.items():
        if M.mul(term[a], term[b]) == term[v]:
            agree += 1
        else:
            disagree += 1
            if len(ex) < 5:
                ex.append((M.show(term[a]), M.show(term[b]), M.show(term[v]), M.show(M.mul(term[a], term[b]))))
    return {"mode": "greedy", "kmax": kmax, "greedy": info["status"], "elements": g.n, "products": len(g.T),
            "nonformal_births": nonformal_birth, "agree": agree, "disagree": disagree, "examples": ex,
            "stats": dict(M.stats)}


def main():
    mode = sys.argv[1]
    verify = "verify" in sys.argv
    if mode == "law":
        r = run_law(int(sys.argv[2]), int(sys.argv[3]), verify)
    elif mode == "target":
        r = run_target(int(sys.argv[2]), int(sys.argv[3]), verify)
    else:
        r = run_greedy(int(sys.argv[2]), verify)
    print(json.dumps(r), flush=True)


if __name__ == "__main__":
    sys.setrecursionlimit(1000000)
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main)
    th.start()
    th.join()
