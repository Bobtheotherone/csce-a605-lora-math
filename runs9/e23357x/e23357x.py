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
                        if self.verify:
                            self.vw_q(x, y, w, L[w])
                if L[a] >= 0:
                    s2, b2 = L[a], R[a]
                    # RA preimage w = [t, c2], c2 in Im L_b2; x*w = t needs b*t = s and c2 in Im L_b too
                    if self.mul(b2, t) == s2 and self.mul(b, t) == s:
                        r3 = self.exists({b, b2}, set(), {t})
                        if r3 is not None:
                            vals.add(t)
                            if self.verify:
                                self.vw_q(x, y, self.formal(t, self.build(r3)), t)
                    # RB preimage: a = [[b2, t], b2], w in Qred(t, b2)
                    if L[s2] >= 0 and L[s2] == b2 and R[s2] == t:
                        for w in self.qred(t, b2):
                            if L[w] >= 0 and self.mul(b, L[w]) == s and self.inim(R[w], b):
                                vals.add(L[w])
                                if self.verify:
                                    self.vw_q(x, y, w, L[w])
            # RB on x*w: x = [[b, v], b], w in Qred(v, b) and w in Im L_y
            if L[s] >= 0 and L[s] == b:
                v = R[s]
                for w in self.qred(v, b):
                    if self.inim(w, y):
                        vals.add(v)
                        if self.verify:
                            self.vw_q(x, y, w, v)
                        break
        r = frozenset(vals)
        self.qmemo[k] = r
        return r

    def vw_q(self, x, y, w, v):
        """w is claimed to lie in Im L_y with x*w reduced to v: check both with the operation itself"""
        if not self.inim(w, y):
            raise WitnessFail(f"qred witness {self.show(w)} not in Im L_{self.show(y)}")
        if self.mul(x, w) != v:
            raise WitnessFail(f"qred witness: {self.show(x)} * {self.show(w)} != {self.show(v)}")
        self.stats["witness q"] += 1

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

    def fin_part(self, b):
        """the finite part of Im L_b: the formal preimage R(L(b)) and the RB preimages Qred(L(b), b3)"""
        L, R = self.L, self.R
        fin = []
        if L[b] >= 0:
            a, t = R[b], L[b]
            if L[t] >= 0 and L[t] == a:
                fin.append(R[t])
            if L[a] >= 0:
                s3, b3 = L[a], R[a]
                if L[s3] >= 0 and L[s3] == b3 and R[s3] == t:
                    fin.extend(self.qred(t, b3))
        return fin

    def fam2(self, b):
        """b3 if Im L_b contains the family [L(b), Im L_b3] (R(b) = [s3, b3], b3*L(b) = s3), else None"""
        L, R = self.L, self.R
        if L[b] >= 0:
            a, t = R[b], L[b]
            if L[a] >= 0 and self.mul(R[a], t) == L[a]:
                return R[a]
        return None

    def check(self, c, Pos, Neg, Ens):
        return (all(self.inim(c, p) for p in Pos) and not any(self.inim(c, n) for n in Neg)
                and all(self.red(e, c) is None for e in Ens))

    def wits(self, Pos, Neg, Ens, cap=50):
        """witnesses c with c in Im L_p (p in Pos), c not in Im L_n (n in Neg), red(e, c) = None (e in Ens).
        Yields ('F', chain) for the fresh-generator witness [l1, [l2, ... [lk, g]]] (valid by the fresh lemmas: it lies
        in no finite set and no image beyond those the chain forces) or ('C', c) for a concrete element."""
        L, R = self.L, self.R
        if not Pos:
            yield ("F", ())
            return
        seen = set()
        for p in Pos:
            for c in self.fin_part(p):
                if c not in seen:
                    seen.add(c)
                    if self.check(c, Pos, Neg, Ens):
                        yield ("C", c)
        lc = []
        for p in Pos:
            lc.append(p)
            if self.fam2(p) is not None:
                lc.append(L[p])
        for l in dict.fromkeys(lc):
            Pos2, Neg2, ok = set(), set(), True
            for p in Pos:
                if l == p:
                    continue
                f = self.fam2(p)
                if f is not None and l == L[p]:
                    Pos2.add(f)
                else:
                    ok = False
                    break
            if not ok:
                continue
            for n in Neg:
                if l == n:
                    ok = False
                    break
                f = self.fam2(n)
                if f is not None and l == L[n]:
                    Neg2.add(f)
            if not ok:
                continue
            for e in Ens:
                if L[e] >= 0 and self.mul(R[e], l) == L[e]:
                    Neg2.add(R[e])           # RA on e*[l, w] fires iff w in Im L_R(e)
            for kind, w in self.wits(frozenset(Pos2), frozenset(Neg2), frozenset({l}), cap):
                if kind == "F":
                    yield ("F", (l,) + w)
                    return
                c = self.mk(l, w)            # red(l, w) = None was checked (l in Ens2)
                if self.check(c, Pos, Neg, Ens):
                    yield ("C", c)

    def exists(self, Pos, Neg, Ens):
        key = ("ex", frozenset(Pos), frozenset(Neg), frozenset(Ens))
        if key in self.rmemo:
            return self.rmemo[key]
        r = None
        for kind, w in self.wits(frozenset(Pos), frozenset(Neg), frozenset(Ens)):
            r = (kind, w)
            break
        self.rmemo[key] = r
        if r is not None and self.verify:
            c = self.build(r)
            if not self.check(c, Pos, Neg, Ens):
                raise WitnessFail(f"exists witness {self.show(c)} fails Pos {Pos} Neg {Neg} Ens {Ens}")
            self.stats["witness exists " + r[0]] += 1
        return r

    def build(self, r):
        kind, w = r
        if kind == "C":
            return w
        c = self.gen()
        for l in reversed(w):
            c = self.formal(l, c)
        return c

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


def run_deep(seed, n, verify, secs=1200):
    """triples built to reach each deep branch of qred: QA2 (formal preimage), QA3 (RA preimage, exists()),
    QA4 (RB preimage), QB (RB on x); the base parts come from a growing pool of law-generated elements"""
    rnd = random.Random(seed)
    M = Model(verify)
    pool = [M.gen() for _ in range(3)]
    mul = M.mul
    bad = collections.Counter()
    hit = collections.Counter()
    t0 = time.time()
    i = 0
    for i in range(n):
        P = lambda: rnd.choice(pool)
        kind = rnd.choice(["QA2", "QA3", "QA3same", "QA4", "QB"])
        try:
            if kind == "QA2":
                v, b, r, a, r2 = P(), P(), P(), P(), P()
                w = mul(v, mul(b, r)); t = mul(a, w); y = mul(t, a); x = mul(mul(b, v), b)
                z = mul(w, mul(a, r2))
            elif kind in ("QA3", "QA3same"):
                t, b, r, r2 = P(), P(), P(), P()
                b2 = b if kind == "QA3same" else P()
                a = mul(mul(b2, t), b2); y = mul(t, a); x = mul(mul(b, t), b)
                if b2 == b:
                    c2 = mul(b, r)
                else:
                    ex = M.exists({b, b2}, set(), {t})
                    if ex is None:
                        hit[kind + " none"] += 1
                        continue
                    c2 = M.build(ex)
                z = mul(mul(t, c2), mul(a, r2))
            elif kind == "QA4":
                v, b, r, bp, r2 = P(), P(), P(), P(), P()
                b2 = mul(v, mul(b, r)); t = mul(mul(bp, b2), bp); a = mul(mul(b2, t), b2); y = mul(t, a)
                x = mul(mul(b, v), b); z = mul(b2, mul(a, r2))
            else:
                y, z, bp = P(), P(), P()
                b = mul(y, z); v = mul(mul(bp, b), bp); x = mul(mul(b, v), b)
            d = mul(x, mul(y, z))
            hit[kind + (" d-reduced" if d != M.mk(x, mul(y, z)) else " d-formal")] += 1
            if not M.law(x, y, z):
                bad[kind] += 1
                if sum(bad.values()) <= 5:
                    print("LAW FAILS", kind, M.show(x), M.show(y), M.show(z), flush=True)
            for e in (x, y, z, mul(y, x), mul(mul(y, x), y), mul(y, z), d):
                if M.S[e] < 200 and rnd.random() < 0.3:
                    pool.append(e)
        except (IllDefined, WitnessFail) as e:
            bad[kind + " " + type(e).__name__] += 1
            if sum(bad.values()) <= 5:
                print(type(e).__name__, kind, str(e)[:300], flush=True)
        if time.time() - t0 > secs:
            break
    return {"mode": "deep", "seed": seed, "triples": i + 1, "bad": dict(bad), "hits": dict(hit), "terms": len(M.L),
            "secs": round(time.time() - t0, 1), "stats": dict(M.stats)}


def run_complete(seed, nU, nsample, verify, secs=1800):
    """brute-force completeness of inim and qred on a finite universe U: every product y*w (w in U) must pass inim,
    and every reduced x*(y*w) value must lie in qred(x, y)"""
    rnd = random.Random(seed)
    M = Model(verify)
    U = [M.gen() for _ in range(3)]
    seen = set(U)
    while len(U) < nU:
        x, y, z = rnd.choice(U), rnd.choice(U), rnd.choice(U)
        for e in (M.mul(y, x), M.mul(M.mul(y, x), y), M.mul(y, z), M.mul(x, M.mul(y, z)), M.mul(x, y)):
            if e not in seen and M.S[e] < 80:
                seen.add(e)
                U.append(e)
    t0 = time.time()
    miss_im = miss_q = checked_im = checked_q = 0
    ex = []
    ys = [rnd.choice(U) for _ in range(nsample)]
    for y in ys:
        img = set(M.mul(y, w) for w in U)
        for c in img:
            checked_im += 1
            if not M.inim(c, y):
                miss_im += 1
                if len(ex) < 5:
                    ex.append(("inim", M.show(c), M.show(y)))
        for x in rnd.sample(U, min(len(U), 40)):
            q = M.qred(x, y)
            for c in img:
                r = M.red(x, c)
                if r is not None:
                    checked_q += 1
                    if r not in q:
                        miss_q += 1
                        if len(ex) < 5:
                            ex.append(("qred", M.show(x), M.show(y), M.show(c), M.show(r)))
        if time.time() - t0 > secs:
            break
    return {"mode": "complete", "seed": seed, "U": len(U), "checked_inim": checked_im, "miss_inim": miss_im,
            "checked_qred": checked_q, "miss_qred": miss_q, "examples": ex, "secs": round(time.time() - t0, 1),
            "stats": dict(M.stats)}


def deep_pool(M, rnd, n):
    """a pool of structured elements: everything the deep generators produce"""
    pool = [M.gen() for _ in range(3)]
    mul = M.mul
    while len(pool) < n:
        P = lambda: rnd.choice(pool)
        kind = rnd.choice(["QA2", "QA3same", "QA4", "QB", "rand"])
        if kind == "QA2":
            v, b, r, a, r2 = P(), P(), P(), P(), P()
            w = mul(v, mul(b, r)); t = mul(a, w); y = mul(t, a); x = mul(mul(b, v), b); z = mul(w, mul(a, r2))
        elif kind == "QA3same":
            t, b, r, r2 = P(), P(), P(), P()
            a = mul(mul(b, t), b); y = mul(t, a); x = mul(mul(b, t), b); z = mul(mul(t, mul(b, r)), mul(a, r2))
        elif kind == "QA4":
            v, b, r, bp, r2 = P(), P(), P(), P(), P()
            b2 = mul(v, mul(b, r)); t = mul(mul(bp, b2), bp); a = mul(mul(b2, t), b2); y = mul(t, a)
            x = mul(mul(b, v), b); z = mul(b2, mul(a, r2))
        elif kind == "QB":
            y, z, bp = P(), P(), P()
            b = mul(y, z); v = mul(mul(bp, b), bp); x = mul(mul(b, v), b)
        else:
            x, y, z = P(), P(), P()
        for e in (x, y, z, mul(y, x), mul(mul(y, x), y), mul(y, z), mul(x, mul(y, z))):
            if M.S[e] < 120 and e not in pool:
                pool.append(e)
    return pool[:n]


def run_alltrip(seed, m, verify, secs=3000):
    """the law on ALL triples of a structured pool of m elements"""
    rnd = random.Random(seed)
    M = Model(verify)
    U = deep_pool(M, rnd, m)
    t0 = time.time()
    bad = n = 0
    for x in U:
        for y in U:
            for z in U:
                n += 1
                if not M.law(x, y, z):
                    bad += 1
                    if bad <= 5:
                        print("LAW FAILS", M.show(x), M.show(y), M.show(z), flush=True)
        if time.time() - t0 > secs:
            break
    return {"mode": "alltrip", "seed": seed, "m": len(U), "triples": n, "bad": bad, "terms": len(M.L),
            "secs": round(time.time() - t0, 1), "stats": dict(M.stats)}


def run_complete2(seed, m, verify, secs=3000):
    """brute-force completeness of qred on a structured pool U: for y in U, img = {y*w : w in U}; every reduced
    x*c (x in U, c in img) must have its value in qred(x, y); also every c in img must pass inim(c, y)"""
    rnd = random.Random(seed)
    M = Model(verify)
    U = deep_pool(M, rnd, m)
    t0 = time.time()
    ci = mi = cq = mq = 0
    ex = []
    for y in U:
        img = set(M.mul(y, w) for w in U)
        for c in img:
            ci += 1
            if not M.inim(c, y):
                mi += 1
                if len(ex) < 5:
                    ex.append(("inim", M.show(c), M.show(y)))
        for x in U:
            q = None
            for c in img:
                r = M.red(x, c)
                if r is not None:
                    if q is None:
                        q = M.qred(x, y)
                    cq += 1
                    if r not in q:
                        mq += 1
                        if len(ex) < 5:
                            ex.append(("qred", M.show(x), M.show(y), M.show(c), M.show(r)))
        if time.time() - t0 > secs:
            break
    return {"mode": "complete2", "seed": seed, "m": len(U), "checked_inim": ci, "miss_inim": mi, "checked_qred": cq,
            "miss_qred": mq, "examples": ex, "terms": len(M.L), "secs": round(time.time() - t0, 1),
            "stats": dict(M.stats)}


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
    elif mode == "deep":
        r = run_deep(int(sys.argv[2]), int(sys.argv[3]), verify)
    elif mode == "alltrip":
        r = run_alltrip(int(sys.argv[2]), int(sys.argv[3]), verify)
    elif mode == "complete2":
        r = run_complete2(int(sys.argv[2]), int(sys.argv[3]), verify)
    elif mode == "complete":
        r = run_complete(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), verify)
    else:
        r = run_greedy(int(sys.argv[2]), verify)
    print(json.dumps(r), flush=True)


if __name__ == "__main__":
    sys.setrecursionlimit(1000000)
    threading.stack_size(1 << 29)
    th = threading.Thread(target=main)
    th.start()
    th.join()
