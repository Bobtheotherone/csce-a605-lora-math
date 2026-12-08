"""p9.gw_simple: group-word magmas x*y = w(x, y[, c]) on finite NON-ABELIAN SIMPLE groups, on the GPU (agent-derived
tool, 2026-12-02 night).

Completeness (NOTEBOOK, entry "REDUCTION LEMMA", 2026-12-02 23:5x): for E20911, E23337, E17260, E23357 and E9663 a
group-word model on a finite group G induces one, with the same word, on every quotient G/N; G/[G,G] would carry an
affine model, and none exists on Z_p for p <= 1000; so a maximal-normal quotient is a non-abelian simple group carrying
a model.  Searching simple groups therefore covers all group-word models (one constant) of these laws on finite groups
whose order has no prime factor above 1000.

Method: each group is a permutation group built from generators (BFS closure); an element is indexed by its images of
a base; the Cayley table T (identity = index 0) lives on the GPU.  All reduced words of one length are evaluated as one
batch at S random sample triples (no tables); survivors are re-tested on more samples and then exhaustively (orders
<= 2,500) or on 10^5 random triples (larger orders, then flagged as needing an exact check).
Controls: the group core yXy satisfies x = (x*y)*y in every group (must be found); E9663 (finite models are publicly
trivial) and E23357 without a constant (1*1 = 1 is an idempotent, Lemma I) must give no hit; GPU word values must
agree with an independent CPU evaluation on random words and points.

  python -m p9.gw_simple selftest
  python -m p9.gw_simple search --maxlen 12 [--const] --out runs9/groupword/simple_L12.jsonl
Host memory under systemd-run -p MemoryMax (ulimit -v breaks CUDA).  Human-written machinery (rule A1): Claude.
"""
from __future__ import annotations

import argparse
import itertools
import json
import sys
import time

import numpy as np
import torch

# ------------------------------------------------------------------------------------------------- groups


def closure(gens):
    d = len(gens[0])
    e = tuple(range(d))
    seen = {e}
    order = [e]
    frontier = [e]
    while frontier:
        nxt = []
        for g in frontier:
            for h in gens:
                k = tuple(g[i] for i in h)
                if k not in seen:
                    seen.add(k)
                    order.append(k)
                    nxt.append(k)
        frontier = nxt
    return order                                     # identity first


def psl2_prime(p):
    """PSL(2,p) on the projective line {0..p-1, inf = p}"""
    inf = p
    a = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0
                                             and all(q % r for r in range(2, q))))
    a2 = a * a % p
    t = tuple([(z + 1) % p for z in range(p)] + [inf])
    m = tuple([(a2 * z) % p for z in range(p)] + [inf])
    s = tuple([inf] + [(-pow(z, p - 2, p)) % p for z in range(1, p)] + [0])
    return closure([t, m, s])


def gf2k(k, poly):
    """multiplication table of GF(2^k) (elements 0..2^k-1 as bit vectors), poly = modulus bit mask incl. x^k"""
    q = 1 << k
    mul = np.zeros((q, q), dtype=np.int64)
    for a in range(q):
        for b in range(q):
            r, x, y = 0, a, b
            while y:
                if y & 1:
                    r ^= x
                y >>= 1
                x <<= 1
                if x & q:
                    x ^= poly
            mul[a, b] = r
    return mul


def psl2_2k(k, poly):
    """PSL(2,2^k) = SL(2,2^k) on the projective line {0..q-1, inf = q}"""
    q = 1 << k
    mul = gf2k(k, poly)
    inv = [0] * q
    for a in range(1, q):
        inv[a] = int(np.where(mul[a] == 1)[0][0])
    prim = next(g for g in range(2, q) if len(set(_powers(mul, g, q))) == q - 1)
    inf = q
    t = tuple([z ^ 1 for z in range(q)] + [inf])
    m = tuple([int(mul[prim, z]) for z in range(q)] + [inf])
    s = tuple([inf] + [inv[z] for z in range(1, q)] + [0])
    return closure([t, m, s])


def _powers(mul, g, q):
    out, x = [], 1
    for _ in range(q - 1):
        x = int(mul[x, g])
        out.append(x)
    return out


def alt(n):
    gens = []
    for i in range(2, n):
        p = list(range(n))
        p[0], p[1], p[i] = 1, i, 0
        gens.append(tuple(p))
    return closure(gens)


def psl3_3():
    """PSL(3,3) = SL(3,3) on the 13 points of the projective plane over F_3"""
    pts = []
    for v in itertools.product(range(3), repeat=3):
        if any(v):
            f = next(x for x in v if x)
            w = tuple((x * f) % 3 for x in v)          # f = 1 or 2; 2*2 = 1 mod 3: normalise first nonzero to 1
            if w not in pts:
                pts.append(w)
    ix = {w: i for i, w in enumerate(pts)}

    def norm(v):
        f = next(x for x in v if x)
        return tuple((x * f) % 3 for x in v)
    gens = []
    for (r, c) in ((0, 1), (1, 2), (2, 0), (1, 0)):
        M = np.eye(3, dtype=int)
        M[r, c] = 1
        gens.append(tuple(ix[norm(tuple(int(x) % 3 for x in M @ np.array(v)))] for v in pts))
    return closure(gens)


def m11():
    a = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]
    b = list(range(11))
    for cyc in ((2, 6, 10, 7), (3, 9, 4, 5)):          # (3,7,11,8)(4,10,5,6) in 1-based notation
        for i, x in enumerate(cyc):
            b[x] = cyc[(i + 1) % len(cyc)]
    return closure([tuple(a), tuple(b)])


# ---- general finite fields GF(p^k) (elements 0..q-1 = base-p digit vectors, multiplication mod a monic irreducible)
class GF:
    def __init__(self, p, k):
        self.p, self.k, self.q = p, k, p ** k
        q = self.q
        self.mod = None
        for c in itertools.product(range(p), repeat=k):       # monic x^k + c[k-1] x^(k-1) + ... + c[0]
            poly = list(c) + [1]
            if k == 1 or not any(sum(poly[i] * pow(r, i, p) for i in range(k + 1)) % p == 0 for r in range(p)):
                if k <= 3:                                      # degree <= 3: irreducible iff no root
                    self.mod = poly
                    break
        assert self.mod is not None
        dig = [[(e // p ** i) % p for i in range(k)] for e in range(q)]
        num = lambda v: sum(int(v[i]) * p ** i for i in range(k))
        self.add = np.array([[num([(dig[a][i] + dig[b][i]) % p for i in range(k)]) for b in range(q)]
                             for a in range(q)])
        mul = np.zeros((q, q), dtype=np.int64)
        for a in range(q):
            for b in range(q):
                prod = [0] * (2 * k - 1)
                for i in range(k):
                    for j in range(k):
                        prod[i + j] += dig[a][i] * dig[b][j]
                for d in range(2 * k - 2, k - 1, -1):          # reduce x^d = -sum mod[i] x^(d-k+i)
                    c = prod[d] % p
                    prod[d] = 0
                    for i in range(k):
                        prod[d - k + i] -= c * self.mod[i]
                mul[a, b] = num([x % p for x in prod[:k]])
        self.mul = mul
        self.neg = np.array([int(np.where(self.add[a] == 0)[0][0]) for a in range(q)])
        self.inv = np.zeros(q, dtype=np.int64)
        for a in range(1, q):
            self.inv[a] = int(np.where(mul[a] == 1)[0][0])
        self.one = 1
        self.prim = next(g for g in range(2, q) if len(set(self.powers(g))) == q - 1)

    def powers(self, g):
        out, x = [], 1
        for _ in range(self.q - 1):
            x = int(self.mul[x, g])
            out.append(x)
        return out


def psl2_q(p, k):
    """PSL(2, p^k), p odd, on the projective line {0..q-1, inf = q}: z+1, a^2 z, -1/z"""
    F = GF(p, k)
    q, inf = F.q, F.q
    a2 = int(F.mul[F.prim, F.prim])
    t = tuple([int(F.add[z, 1]) for z in range(q)] + [inf])
    m = tuple([int(F.mul[a2, z]) for z in range(q)] + [inf])
    s = tuple([inf] + [int(F.neg[F.inv[z]]) for z in range(1, q)] + [0])
    return closure([t, m, s])


def _proj_points(F, dim, keep=lambda v: True):
    pts, ix = [], {}
    for v in itertools.product(range(F.q), repeat=dim):
        if not any(v) or not keep(v):
            continue
        f = next(x for x in v if x)
        w = tuple(int(F.mul[F.inv[f], x]) for x in v)
        if w not in ix:
            ix[w] = len(pts)
            pts.append(w)
    return pts, ix


def _act(F, M, pts, ix):
    out = []
    for v in pts:
        w = [0] * len(v)
        for r in range(len(v)):
            acc = 0
            for c in range(len(v)):
                acc = int(F.add[acc, F.mul[M[r][c], v[c]]])
            w[r] = acc
        f = next(x for x in w if x)
        out.append(ix[tuple(int(F.mul[F.inv[f], x]) for x in w)])
    return tuple(out)


def psl3_4():
    """PSL(3,4) on the 21 points of PG(2,4), generated by the transvections I + a e_rc (a in GF(4)*, r != c)"""
    F = GF(2, 2)
    pts, ix = _proj_points(F, 3)
    gens = []
    for r in range(3):
        for c in range(3):
            if r != c:
                for a in (1, F.prim):
                    M = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
                    M[r][c] = a
                    gens.append(_act(F, M, pts, ix))
    return closure(gens)


def psu3_3():
    """PSU(3,3) = SU(3,3) on the 28 isotropic points of the Hermitian form h(x,y) = x1 y3^ + x2 y2^ + x3 y1^ over GF(9)
    (conjugation a^ = a^3); generated by the upper unitriangular unitary matrices [[1, a, b], [0, 1, -a^], [0, 0, 1]]
    with b + b^ = -a a^, and their conjugates by the antidiagonal J (lower unitriangular)."""
    F = GF(3, 2)
    conj = lambda a: int(F.mul[F.mul[a, a], a])
    herm = lambda v: int(F.add[F.add[F.mul[v[0], conj(v[2])], F.mul[v[1], conj(v[1])]], F.mul[v[2], conj(v[0])]])
    pts, ix = _proj_points(F, 3, keep=lambda v: herm(v) == 0)
    assert len(pts) == 28, len(pts)
    gens = []
    for a in range(F.q):
        for b in range(F.q):
            if int(F.add[b, conj(b)]) == int(F.neg[F.mul[a, conj(a)]]):
                U = [[1, a, b], [0, 1, int(F.neg[conj(a)])], [0, 0, 1]]
                Lw = [[U[2 - i][2 - j] for j in range(3)] for i in range(3)]       # J U J
                gens.append(_act(F, U, pts, ix))
                gens.append(_act(F, Lw, pts, ix))
    return closure(gens)


GROUPS = {
    "A5": lambda: psl2_prime(5), "PSL(2,7)": lambda: psl2_prime(7), "A6": lambda: alt(6),
    "PSL(2,8)": lambda: psl2_2k(3, 0b1011), "PSL(2,11)": lambda: psl2_prime(11), "PSL(2,13)": lambda: psl2_prime(13),
    "PSL(2,17)": lambda: psl2_prime(17), "A7": lambda: alt(7), "PSL(2,19)": lambda: psl2_prime(19),
    "PSL(2,16)": lambda: psl2_2k(4, 0b10011), "PSL(3,3)": psl3_3, "PSL(2,23)": lambda: psl2_prime(23),
    "M11": m11, "PSL(2,29)": lambda: psl2_prime(29), "PSL(2,31)": lambda: psl2_prime(31), "A8": lambda: alt(8),
    # added 00:1x (2026-12-03): the four simple groups of order <= 20160 missing from the first list
    "PSU(3,3)": psu3_3, "PSL(2,25)": lambda: psl2_q(5, 2), "PSL(2,27)": lambda: psl2_q(3, 3), "PSL(3,4)": psl3_4,
}
ORDERS = {"A5": 60, "PSL(2,7)": 168, "A6": 360, "PSL(2,8)": 504, "PSL(2,11)": 660, "PSL(2,13)": 1092,
          "PSL(2,17)": 2448, "A7": 2520, "PSL(2,19)": 3420, "PSL(2,16)": 4080, "PSL(3,3)": 5616, "PSL(2,23)": 6072,
          "M11": 7920, "PSL(2,29)": 12180, "PSL(2,31)": 14880, "A8": 20160,
          "PSU(3,3)": 6048, "PSL(2,25)": 7800, "PSL(2,27)": 9828, "PSL(3,4)": 20160}
# the non-abelian simple groups of order <= 20160 are exactly these 20 (A8 and PSL(3,4) both have order 20160)


class Group:
    def __init__(self, name, dev):
        els = GROUPS[name]()
        self.name = name
        self.n = n = len(els)
        P = np.array(els, dtype=np.int64)            # (n, d)
        d = P.shape[1]
        for b in range(1, d + 1):                    # smallest base (first b points) that identifies elements
            keys = (P[:, :b] * (d ** np.arange(b))).sum(1)
            if len(np.unique(keys)) == n:
                break
        self.base = b
        look = np.full(d ** b, -1, dtype=np.int64)
        look[keys] = np.arange(n)
        Pt = torch.tensor(P, device=dev)
        lk = torch.tensor(look, device=dev)
        pw = torch.tensor(d ** np.arange(b), device=dev)
        T = torch.empty((n, n), dtype=torch.int32, device=dev)
        ch = max(1, (1 << 26) // (n * d))
        for s in range(0, n, ch):
            A = Pt[s:s + ch]                          # (c, d): a
            comp = torch.gather(A.unsqueeze(1).expand(-1, n, -1), 2, Pt.unsqueeze(0).expand(A.shape[0], -1, -1))
            T[s:s + ch] = lk[(comp[:, :, :b] * pw).sum(2)].to(torch.int32)   # (a o b)(i) = a[b[i]]
        assert int((T < 0).sum()) == 0
        self.T = T
        self.Tf = T.reshape(-1).to(torch.int64)
        self.inv = torch.argmin(T.to(torch.int64), dim=1)                  # T[a, inv a] = 0 (identity index 0)
        assert bool((T[torch.arange(n, device=dev), self.inv] == 0).all())
        self.dev = dev

    def mul(self, a, b):
        return self.Tf[a * self.n + b]

    def classes(self):
        """conjugacy class representatives (indices) via the GPU table"""
        n = self.n
        seen = torch.zeros(n, dtype=torch.bool, device=self.dev)
        reps = []
        g = torch.arange(n, device=self.dev)
        for c in range(n):
            if bool(seen[c]):
                continue
            reps.append(c)
            conj = self.mul(self.mul(g, torch.full_like(g, c)), self.inv)
            seen[conj] = True
        return reps


# ---------------------------------------------------------------------------------------------------- laws

def full(s):
    s = s.replace(" ", "")
    pos = 0

    def atom():
        nonlocal pos
        if s[pos] == "(":
            pos += 1
            t = expr()
            pos += 1
            return t
        v = s[pos]
        pos += 1
        return v

    def expr():
        nonlocal pos
        a = atom()
        if pos < len(s) and s[pos] == "*":
            pos += 1
            return (a, atom())
        return a
    return expr()


def law(text):
    l, r = text.split("=")
    return full(l), full(r)


LAWS = {"E20911": "x = (y*y)*(((z*x)*x)*z)", "E23337": "x = ((y*x)*x)*(z*(x*z))",
        "E17260": "x = (y*x)*(z*(x*(z*z)))", "E23357": "x = ((y*x)*y)*(x*(y*z))", "E9663": "x = y*((z*y)*(x*(x*y)))"}

# ---------------------------------------------------------------------------------------------- word batches
# codes: 0 x, 1 X, 2 y, 3 Y, 4 c, 5 C
INV = [1, 0, 3, 2, 5, 4]


def words_of_length(L, const):
    """all reduced words of length L (numpy int8 array (B, L)); using both x and y letters (and c if const)"""
    alpha = 6 if const else 4
    W = np.arange(alpha, dtype=np.int8).reshape(-1, 1)
    for _ in range(L - 1):
        last = W[:, -1]
        nxt = []
        for c in range(alpha):
            keep = last != INV[c]
            nxt.append(np.concatenate([W[keep], np.full((int(keep.sum()), 1), c, dtype=np.int8)], 1))
        W = np.concatenate(nxt, 0)
    hasx = ((W == 0) | (W == 1)).any(1)
    hasy = ((W == 2) | (W == 3)).any(1)
    keep = hasx & hasy
    if const:
        keep &= ((W == 4) | (W == 5)).any(1)
    return W[keep]


def apply_words(G, codes, u, v, cc):
    """codes (B, L) int64 on device; u, v (B, S) element indices; cc (B,) constant index -> (B, S) values w(u, v, c)"""
    B, L = codes.shape
    S = u.shape[1]
    ccs = cc.view(B, 1).expand(B, S)
    cand = torch.stack([u, G.inv[u], v, G.inv[v], ccs, G.inv[ccs]])      # (6, B, S)
    r = torch.zeros((B, S), dtype=torch.int64, device=u.device)
    for j in range(L):
        sel = torch.gather(cand, 0, codes[:, j].view(1, B, 1).expand(1, B, S)).squeeze(0)
        r = G.Tf[r * G.n + sel]
    return r


def eval_term(G, t, codes, env, cc):
    if isinstance(t, str):
        return env[t]
    return apply_words(G, codes, eval_term(G, t[0], codes, env, cc), eval_term(G, t[1], codes, env, cc), cc)


def test_batch(G, lw, codes, cc, S, gen):
    """bool (B,): law holds at S random triples (independent triples per call)"""
    B = codes.shape[0]
    env = {v: torch.randint(0, G.n, (1, S), device=G.dev, generator=gen).expand(B, S) for v in "xyz"}
    lhs, rhs = lw
    return (eval_term(G, lhs, codes, env, cc) == eval_term(G, rhs, codes, env, cc)).all(1)


def exhaustive(G, lw, code, c, maxn=2500):
    """exact check of one word on all triples (orders <= maxn), else 10^5 random triples; returns (ok, exact)"""
    codes = torch.tensor(code, device=G.dev, dtype=torch.int64).view(1, -1)
    cc = torch.tensor([c], device=G.dev)
    n = G.n
    if n <= maxn:
        xs = torch.arange(n, device=G.dev)
        chunk = max(1, (1 << 22) // (n * n))
        for s in range(0, n, chunk):
            X = xs[s:s + chunk]
            xx, yy, zz = torch.meshgrid(X, xs, xs, indexing="ij")
            env = {"x": xx.reshape(1, -1), "y": yy.reshape(1, -1), "z": zz.reshape(1, -1)}
            lhs, rhs = lw
            if not bool((eval_term(G, lhs, codes, env, cc) == eval_term(G, rhs, codes, env, cc)).all()):
                return False, True
        return True, True
    gen = torch.Generator(device=G.dev)
    gen.manual_seed(12345)
    for _ in range(10):
        if not bool(test_batch(G, lw, codes, cc, 10000, gen).all()):
            return False, False
    return True, False


def word_str(code):
    return "".join("xXyYcC"[int(i)] for i in code)


def search_group(G, laws, maxlen, const, log, S=8, batch=1 << 19, minlen=1):
    gen = torch.Generator(device=G.dev)
    gen.manual_seed(7)
    reps = [c for c in G.classes() if c != 0] if const else [0]
    hits = 0
    tested = 0
    for L in range(minlen, maxlen + 1):
        W = words_of_length(L, const)
        if len(W) == 0:
            continue
        for c in reps:
            for s in range(0, len(W), batch):
                codes = torch.from_numpy(W[s:s + batch]).to(G.dev).to(torch.int64)   # per batch (int8 on the host)
                cc = torch.full((codes.shape[0],), c, dtype=torch.int64, device=G.dev)
                tested += codes.shape[0]
                for lname, lw in laws.items():
                    ok = test_batch(G, lw, codes, cc, S, gen)
                    idx = torch.nonzero(ok).flatten()
                    if idx.numel():
                        ok2 = test_batch(G, lw, codes[idx], cc[idx], 256, gen)
                        idx = idx[ok2]
                    for i in idx.tolist():
                        code = codes[i].tolist()
                        good, exact = exhaustive(G, lw, code, c)
                        if good:
                            hits += 1
                            log({"group": G.name, "order": G.n, "law": lname, "word": word_str(code), "const": c,
                                 "exact": exact})
        print(f"    {G.name} length {L}: {len(W)} words x {len(reps)} constants done, total {tested}, hits {hits}",
              flush=True)
    return hits, tested


# -------------------------------------------------------------------------------------------------- selftest

def cpu_word(Tn, invn, code, u, v, c):
    r = 0
    for ch in code:
        g = (u, int(invn[u]), v, int(invn[v]), c, int(invn[c]))[ch]
        r = int(Tn[r, g])
    return r


def selftest(dev):
    ok = True
    rng = np.random.default_rng(3)
    for name in ("A5", "PSL(2,7)", "A6", "PSL(2,8)", "PSL(2,11)", "A7", "PSL(3,3)", "M11", "PSU(3,3)", "PSL(2,25)",
                 "PSL(2,27)", "PSL(3,4)"):
        t0 = time.time()
        G = Group(name, dev)
        Tn = G.T.cpu().numpy()
        invn = G.inv.cpu().numpy()
        good = G.n == ORDERS[name]
        # associativity and inverses on random triples
        a, b, c = rng.integers(0, G.n, (3, 2000))
        good &= bool((Tn[Tn[a, b], c] == Tn[a, Tn[b, c]]).all()) and bool((Tn[a, invn[a]] == 0).all())
        # non-abelian and simple-looking: centre trivial (a necessary check)
        cen = [z for z in range(G.n) if (Tn[z] == Tn[:, z]).all()]
        good &= cen == [0]
        # GPU word evaluation agrees with the CPU on random words and points
        reps = G.classes()
        for _ in range(20):
            L = int(rng.integers(1, 12))
            code = [int(rng.integers(0, 6))]
            while len(code) < L:
                ch = int(rng.integers(0, 6))
                if ch != INV[code[-1]]:
                    code.append(ch)
            cst = int(rng.choice(reps))
            us, vs = rng.integers(0, G.n, (2, 64))
            gpu = apply_words(G, torch.tensor([code], device=dev), torch.tensor(us, device=dev).view(1, -1),
                              torch.tensor(vs, device=dev).view(1, -1), torch.tensor([cst], device=dev))
            cpu = [cpu_word(Tn, invn, code, int(u), int(v), cst) for u, v in zip(us, vs)]
            good &= gpu.view(-1).tolist() == cpu
        ok &= good
        print(("ok " if good else "BAD") + f" {name}: order {G.n} (want {ORDERS[name]}), base {G.base}, "
              f"{len(reps)} classes, assoc/inverse/centre/GPU-vs-CPU checks, {time.time() - t0:.1f} s", flush=True)
    # control: the core yXy satisfies x = (x*y)*y in every group; E9663 and constant-free E23357 must give no hit
    G = Group("PSL(2,7)", dev)
    found = []
    search_group(G, {"CTRL": law("x = (x*y)*y")}, 3, False, lambda r: found.append(r["word"]))
    good = "yXy" in found
    ok &= good
    print(("ok " if good else "BAD") + f" control: x = (x*y)*y on PSL(2,7) finds {sorted(found)}", flush=True)
    neg = []
    search_group(G, {"E9663": law(LAWS["E9663"]), "E23357": law(LAWS["E23357"])}, 7, False, lambda r: neg.append(r))
    good = not neg
    ok &= good
    print(("ok " if good else "BAD") + f" negative controls (E9663, E23357 without constant, words <= 7): "
          f"{len(neg)} hits", flush=True)
    print("SELFTEST", "PASSED" if ok else "FAILED", flush=True)
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["selftest", "search"])
    ap.add_argument("--maxlen", type=int, default=10)
    ap.add_argument("--minlen", type=int, default=1)
    ap.add_argument("--const", action="store_true")
    ap.add_argument("--groups", default=";".join(GROUPS))          # names contain commas
    ap.add_argument("--laws", default=",".join(LAWS))
    ap.add_argument("--out", default=None)
    ap.add_argument("--dev", default="cuda")
    a = ap.parse_args()
    if a.cmd == "selftest":
        sys.exit(0 if selftest(a.dev) else 1)
    out = open(a.out, "a") if a.out else None

    def log(rec):
        print("HIT", json.dumps(rec), flush=True)
        if out:
            out.write(json.dumps(rec) + "\n")
            out.flush()
    laws = {k: law(LAWS[k]) for k in a.laws.split(",")}
    if not a.const:
        laws.pop("E23357", None)           # plain words: 1*1 = 1 is an idempotent, impossible (Lemma I)
    for gname in a.groups.split(";"):
        t0 = time.time()
        G = Group(gname, a.dev)
        hits, tested = search_group(G, laws, a.maxlen, a.const, log, minlen=a.minlen)
        print(f"  {gname} (order {G.n}): {tested} word/constant pairs up to length {a.maxlen}"
              f"{' with a constant' if a.const else ''}, laws {list(laws)}, {time.time() - t0:.1f} s, hits {hits}",
              flush=True)
        del G
        torch.cuda.empty_cache()


if __name__ == "__main__":
    main()
