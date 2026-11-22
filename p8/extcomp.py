"""Phase 8 (2026-11-22): test of an outside model's "extension compiler" ('Model 1' of the user's request of 10:5x).

THE MATHEMATICS UNDER TEST (the model's A1-A3).  F = F_p, B a finite magma with n elements, V = F^d.  On B x V:
    (a,u) * (b,v) = (a o b,  Lam[a][b] u + Om[a][b] v + c[a][b]).                                             (A1)
A term t evaluates to (beta_t(b), sum_i U_{t,i}(b) u_i + F_t(b) c): affine in the fibre coordinates, linear in the
cocycle c.  A law s = t holds in M_c iff
    (1) beta_s = beta_t on B^k,   (2) U_{s,i} = U_{t,i} for all b, i,   (3) C_H c = 0,  C_H = [F_s(b) - F_t(b)]_b.   (A2)
`struct_eval` / `struct_holds` implement this literally; `selftest` compares it with a brute-force table check.

TWO ELEMENTARY FACTS THAT DECIDE WHAT THE FAMILY CAN DO FOR THE LAB'S OPEN ENTRIES (lab agent, 2026-11-22):
  (i)  c = 0 always solves (3): the cocycle never helps to SATISFY a law, it only separates models.
  (ii) (a,u) -> a is a homomorphism onto B, so B satisfies every law of M_c.  A law without a nontrivial model on n
       elements forces n = 1, and the family is the LINEAR one
           u * v = Lam u + Om v   on F_p^d   (Lam, Om d x d matrices),
       a nontrivial FINITE model with p^d elements.  A hard-tier law has no nontrivial finite model (ALPS, machine
       checked), so the family settles NO hard-tier entry.  It can settle the finite side of an ALPS-OPEN law: the
       law then has a nontrivial finite model and is not Austin.
For the linear family a law x = T holds iff for every variable v the sum over the leaves of T labelled v of the
path products (root to leaf, Lam for a left step, Om for a right step) equals I for v = x and 0 otherwise.

ARMS (settings frozen in SETTINGS before any target law is touched):
  M   the model's own family: F_2, every pair of matrices, d = 2, 3, 4 (d = 4: Lam runs over the 34 similarity
      classes, which loses nothing because simultaneous conjugation preserves the identities).
  C   control: scalars of a finite FIELD GF(q), every prime power q <= 256 (the lab's existing affine family,
      p8.finmodel, covers q <= 30 prime and GF(4), GF(8), GF(9)).  A commuting matrix pair over F_2^d always has a
      field quotient GF(2^e), e <= d, so M adds something of its own only where a law has matrix models and no
      model over GF(2), GF(4), GF(8), GF(16).
  X   the same matrix family in odd characteristic (not in the model's text): F_3 d = 2, 3; F_5, F_7 d = 2.
Acceptance of a hit (A2, two independent checkers): the matrix identities re-evaluated with exact Python integers
(different code from the torch search) AND p8.finmodel.check_table on the full p^d x p^d table (every assignment)
when p^(d k) <= TABLE_CAP; additionally the plain-Python check_table_slow when p^(d k) <= SLOW_CAP.
A law with a hit is "checker-accepted: nontrivial finite model of size p^d".  No hit is a bounded fact (I5).

Credit (A1): human-written general machinery (lab agent, 2026-11-22); the family and its linear-algebra reading are
the outside model's; nothing here was written for, or tuned on, a target law.

  python -m p8.extcomp selftest
  python -m p8.extcomp dev  --npos 300 --nneg 300
  python -m p8.extcomp run  --set open|e|hneg [--limit N]
  python -m p8.extcomp table
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
import sys
import time

import numpy as np

from protected.phase5 import record5
from protected.phase5.terms5 import is_var, parse_law, show_law, variables
from p8 import common as K

OUT = K.LAB / "runs8" / "extcomp"
TABLE_CAP = 70_000_000      # assignments for the numpy table checker
SLOW_CAP = 1_100_000        # assignments for the plain-Python table checker
MAX_Q = 256
_PRIMES = [q for q in range(2, MAX_Q + 1) if all(q % r for r in range(2, int(q ** 0.5) + 1))]
PRIME_POWERS = sorted(([p, m] for p in _PRIMES for m in range(1, 9) if p ** m <= MAX_Q), key=lambda t: t[0] ** t[1])
SETTINGS = {
    "version": "extcomp-1",
    "M": [[2, 2, "all"], [2, 3, "all"], [2, 4, "reps"]],
    "C": PRIME_POWERS,                      # every finite field with at most 256 elements (70 fields)
    "X": [[3, 2, "all"], [3, 3, "reps"], [5, 2, "all"], [7, 2, "reps"]],
    "chunk_pairs": 1 << 21,
    "keep_solutions": 8,
}


# ------------------------------------------------------------------------------------------------ terms

def n_vars(law) -> int:
    return len(variables(law[1], variables(law[0])))


def leaf_paths(t, pre=()):
    """[(variable, path)]: path = tuple of 0 (left) / 1 (right) steps from the root to the leaf."""
    if is_var(t):
        return [(t, pre)]
    return leaf_paths(t[0], pre + (0,)) + leaf_paths(t[1], pre + (1,))


_VARS = {}


def vars_of(t) -> frozenset:
    if t not in _VARS:
        _VARS[t] = frozenset([t]) if is_var(t) else vars_of(t[0]) | vars_of(t[1])
    return _VARS[t]


# ------------------------------------------------------------------------------------------------ matrices

def all_matrices(p: int, d: int) -> np.ndarray:
    m = d * d
    idx = np.arange(p ** m, dtype=np.int64)
    digs = np.stack([(idx // p ** i) % p for i in range(m)], axis=1)
    return digs.reshape(-1, d, d).astype(np.uint8)


def monic(p: int, m: int) -> list:
    """Monic polynomials of degree m as tuples of the low coefficients (c_0 .. c_{m-1})."""
    return list(itertools.product(range(p), repeat=m))


def poly_divides(f, g, p: int) -> bool:
    a, b = len(f), len(g)
    if a > b:
        return False
    r, ff = list(g) + [1], list(f) + [1]
    for i in range(b - a, -1, -1):
        q = r[i + a] % p
        if q:
            for j in range(a + 1):
                r[i + j] = (r[i + j] - q * ff[j]) % p
    return all(x % p == 0 for x in r[:a])


def companion(f, p: int) -> np.ndarray:
    m = len(f)
    C = np.zeros((m, m), dtype=np.uint8)
    for i in range(1, m):
        C[i, i - 1] = 1
    for i in range(m):
        C[i, m - 1] = (-f[i]) % p
    return C


def canonical_forms(p: int, d: int) -> np.ndarray:
    """One matrix per similarity class of d x d matrices over F_p (rational canonical form: block-diagonal
    companion matrices of a divisibility chain f_1 | f_2 | ... | f_r with degrees summing to d)."""
    chains = []

    def rec(rem, chain):                       # chain[0] is the largest invariant factor
        if rem == 0:
            chains.append(list(reversed(chain)))
            return
        top = min(rem, len(chain[-1]) if chain else rem)
        for m in range(1, top + 1):
            for f in monic(p, m):
                if chain and not poly_divides(f, chain[-1], p):
                    continue
                rec(rem - m, chain + [f])

    rec(d, [])
    mats = []
    for ch in chains:
        M, o = np.zeros((d, d), dtype=np.uint8), 0
        for f in ch:
            m = len(f)
            M[o:o + m, o:o + m] = companion(f, p)
            o += m
        mats.append(M)
    return np.stack(mats)


def irreducible(p: int, m: int):
    for f in monic(p, m):
        if all(not poly_divides(g, f, p) for a in range(1, m // 2 + 1) for g in monic(p, a)):
            return f
    raise ValueError((p, m))


def field_elements(p: int, m: int) -> np.ndarray:
    """GF(p^m) as the p^m matrices sum_i c_i C^i, C the companion matrix of an irreducible polynomial."""
    if m == 1:
        return np.arange(p, dtype=np.uint8).reshape(p, 1, 1)
    C = companion(irreducible(p, m), p).astype(np.int64)
    pw = [np.eye(m, dtype=np.int64)]
    for _ in range(m - 1):
        pw.append(pw[-1] @ C % p)
    els = [sum(c * P for c, P in zip(co, pw)) % p for co in itertools.product(range(p), repeat=m)]
    return np.stack(els).astype(np.uint8)


def families() -> list:
    """[(name, arm, p, d, Lam candidates, Om candidates)] in the frozen order of SETTINGS."""
    out = []
    for p, d, mode in SETTINGS["M"]:
        allm = all_matrices(p, d)
        out.append((f"M:F{p}^{d}", "M", p, d, allm if mode == "all" else canonical_forms(p, d), allm))
    for p, d in SETTINGS["C"]:
        els = field_elements(p, d)
        out.append((f"C:GF({p ** d})", "C", p, d, els, els))
    for p, d, mode in SETTINGS["X"]:
        allm = all_matrices(p, d)
        out.append((f"X:F{p}^{d}", "X", p, d, allm if mode == "all" else canonical_forms(p, d), allm))
    return out


# ------------------------------------------------------------------------------------------------ linear search

class Search:
    """Exact search of the linear family on torch (float32 holds the small integers exactly: every entry before
    reduction is at most d (p-1)^2 <= 62,500)."""

    def __init__(self, device=None):
        import torch
        self.torch = torch
        self.dev = device or ("cuda" if torch.cuda.is_available() else "cpu")
        self.fams = []
        for name, arm, p, d, lam, om in families():
            self.fams.append({"name": name, "arm": arm, "p": p, "d": d, "na": len(lam), "nb": len(om),
                              "lam": torch.tensor(lam, dtype=torch.float32, device=self.dev),
                              "om": torch.tensor(om, dtype=torch.float32, device=self.dev)})

    def _usum(self, t, v, L, O, P, p):
        """sum over the leaves of t labelled v of P . (path product); None if v does not occur; 'I' = identity."""
        torch = self.torch
        if is_var(t):
            return ("I" if P is None else P) if t == v else None
        acc = None
        for side, M in ((0, L), (1, O)):
            ch = t[side]
            if v not in vars_of(ch):
                continue
            P2 = M if P is None else torch.remainder(P @ M, p)
            r = self._usum(ch, v, L, O, P2, p)
            if isinstance(r, str):
                r = self._eye(L)
            acc = r if acc is None else acc + r
        return acc

    def _eye(self, L):
        return self.torch.eye(L.shape[-1], device=L.device).expand(L.shape[0], -1, -1)

    def _diff(self, law, v, L, O, p):
        torch = self.torch
        z = torch.zeros_like(L)
        sides = []
        for t in law:
            r = self._usum(t, v, L, O, None, p)
            sides.append(z if r is None else (self._eye(L) if isinstance(r, str) else r))
        return torch.remainder(sides[0] - sides[1], p)

    def solve(self, law, fam, keep=8):
        """All pairs (Lam, Om) of the family with the law's identities: (count, commuting count, first `keep`)."""
        torch = self.torch
        p, na, nb = fam["p"], fam["na"], fam["nb"]
        vs = sorted(vars_of(law[0]) | vars_of(law[1]),
                    key=lambda v: sum(len(pa) for t in law for (w, pa) in leaf_paths(t) if w == v))
        step = max(1, SETTINGS["chunk_pairs"] // nb)
        count, comm, first = 0, 0, []
        jb = torch.arange(nb, device=self.dev)
        for a0 in range(0, na, step):
            a1 = min(na, a0 + step)
            ia = torch.arange(a0, a1, device=self.dev).repeat_interleave(nb)
            ib = jb.repeat(a1 - a0)
            for v in vs:
                D = self._diff(law, v, fam["lam"][ia], fam["om"][ib], p)
                ok = (D == 0).flatten(1).all(1)
                ia, ib = ia[ok], ib[ok]
                if ia.numel() == 0:
                    break
            if ia.numel():
                L, O = fam["lam"][ia], fam["om"][ib]
                c = (torch.remainder(L @ O - O @ L, p) == 0).flatten(1).all(1)
                count += int(ia.numel())
                comm += int(c.sum())
                for i in range(min(keep - len(first), int(ia.numel()))):
                    first.append([L[i].to(torch.int64).tolist(), O[i].to(torch.int64).tolist(), bool(c[i])])
                nc = (~c).nonzero().flatten()
                if nc.numel() and all(f[2] for f in first):            # keep one non-commuting witness as well
                    i = int(nc[0])
                    first.append([L[i].to(torch.int64).tolist(), O[i].to(torch.int64).tolist(), False])
        return count, comm, first


# ------------------------------------------------------------------------------------------------ acceptance

def identities_int(law, Lam, Om, p: int) -> bool:
    """Second checker: the matrix identities with exact Python integers, leaf by leaf (no torch, no sharing)."""
    d = len(Lam)
    I = [[int(i == j) for j in range(d)] for i in range(d)]

    def mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(d)) % p for j in range(d)] for i in range(d)]

    mats = (Lam, Om)
    tot = {}
    for sign, t in ((1, law[0]), (-1, law[1])):
        for v, path in leaf_paths(t):
            P = I
            for s in path:
                P = mul(P, mats[s])
            cur = tot.setdefault(v, [[0] * d for _ in range(d)])
            for i in range(d):
                for j in range(d):
                    cur[i][j] = (cur[i][j] + sign * P[i][j]) % p
    return all(x == 0 for M in tot.values() for row in M for x in row)


def linear_table(Lam, Om, p: int) -> np.ndarray:
    """Multiplication table of u * v = Lam u + Om v on F_p^d; the vector with digits (u_0..u_{d-1}) has index
    sum u_i p^i."""
    d = len(Lam)
    q = p ** d
    vec = np.stack([(np.arange(q) // p ** i) % p for i in range(d)], axis=1)          # [q, d]
    w = p ** np.arange(d)
    LA = (vec @ np.array(Lam, dtype=np.int64).T) % p
    OB = (vec @ np.array(Om, dtype=np.int64).T) % p
    return (((LA[:, None, :] + OB[None, :, :]) % p) @ w).astype(np.intp)


def accept(law, Lam, Om, p: int) -> dict:
    from p8 import finmodel as F
    d, k = len(Lam), n_vars(law)
    q = p ** d
    rec = {"n": q, "identities_int": identities_int(law, Lam, Om, p), "table": None, "slow": None}
    if q ** k <= TABLE_CAP:
        tab = linear_table(Lam, Om, p)
        rec["table"] = bool(F.check_table(tab, law)["model"])
        if q ** k <= SLOW_CAP:
            rec["slow"] = int(F.check_table_slow(tab.tolist(), law)) == 0
    rec["accepted"] = bool(rec["identities_int"] and rec["table"] is not False and rec["slow"] is not False)
    rec["level"] = ("identities + table (2 table checkers)" if rec["slow"] else
                    "identities + table" if rec["table"] else "identities only (table too large)")
    return rec


# ------------------------------------------------------------------------------------------------ the general structure (A1-A3)

def struct_eval(t, base, Lam, Om, k: int, p: int):
    """(beta, U, F) of the model's formulas for a structure with base table `base` [n,n], Lam, Om [n,n,d,d].
    beta: int array of shape (n,)*k; U: (n,)*k + (k,d,d); F: (n,)*k + (d, m), m = d n^2 (cocycle coordinates:
    c[a][b] occupies columns (a n + b) d .. +d)."""
    n, d = base.shape[0], Lam.shape[-1]
    m = d * n * n
    shape = (n,) * k
    if is_var(t):
        sh = [1] * k
        sh[t] = n
        beta = np.broadcast_to(np.arange(n).reshape(sh), shape).copy()
        U = np.zeros(shape + (k, d, d), dtype=np.int64)
        U[..., t, :, :] = np.eye(d, dtype=np.int64)
        return beta, U, np.zeros(shape + (d, m), dtype=np.int64)
    bs, Us, Fs = struct_eval(t[0], base, Lam, Om, k, p)
    br, Ur, Fr = struct_eval(t[1], base, Lam, Om, k, p)
    L, O = Lam[bs, br].astype(np.int64), Om[bs, br].astype(np.int64)            # (n,)*k + (d,d)
    U = (np.einsum("...ij,...vjk->...vik", L, Us) + np.einsum("...ij,...vjk->...vik", O, Ur)) % p
    E = np.zeros(shape + (d, m), dtype=np.int64)
    col = (bs * n + br) * d
    for idx in np.ndindex(*shape):
        for i in range(d):
            E[idx + (i, col[idx] + i)] = 1
    Fm = (np.einsum("...ij,...jk->...ik", L, Fs) + np.einsum("...ij,...jk->...ik", O, Fr) + E) % p
    return base[bs, br], U, Fm


def struct_holds(law, base, Lam, Om, c, p: int) -> dict:
    """The model's criterion (A2) for one structure and cocycle c [n,n,d]."""
    k = n_vars(law)
    b0, U0, F0 = struct_eval(law[0], base, Lam, Om, k, p)
    b1, U1, F1 = struct_eval(law[1], base, Lam, Om, k, p)
    cv = np.asarray(c, dtype=np.int64).reshape(-1)
    c1, c2 = bool((b0 == b1).all()), bool(((U0 - U1) % p == 0).all())
    c3 = bool((((F0 - F1) @ cv) % p == 0).all())
    return {"base": c1, "U": c2, "cocycle": c3, "holds": c1 and c2 and c3}


def struct_table(base, Lam, Om, c, p: int) -> np.ndarray:
    """Full table of the extension: element (a, u) has index a p^d + idx(u)."""
    n, d = base.shape[0], Lam.shape[-1]
    q = p ** d
    vec = np.stack([(np.arange(q) // p ** i) % p for i in range(d)], axis=1)
    w = p ** np.arange(d)
    T = np.zeros((n * q, n * q), dtype=np.intp)
    for a in range(n):
        for b in range(n):
            LA = (vec @ Lam[a, b].astype(np.int64).T) % p
            OB = (vec @ Om[a, b].astype(np.int64).T) % p
            val = ((LA[:, None, :] + OB[None, :, :] + np.asarray(c[a][b], dtype=np.int64)) % p) @ w
            T[a * q:(a + 1) * q, b * q:(b + 1) * q] = base[a, b] * q + val
    return T


# ------------------------------------------------------------------------------------------------ law sets

def alps_rows() -> list:
    return json.loads((K.LAB / "runs8" / "alps_status.json").read_text(encoding="utf-8"))["rows"]


def dev_sets(npos: int, nneg: int) -> dict:
    """Non-target laws: ALPS HAS_FINITE_MODEL (positives) and TRIVIAL (negatives) outside p8.finmodel.excluded_keys()
    (the firewall plus every ALPS NO_FINITE_MODEL and OPEN class), one law per class, in sha256(key) order; and the
    ten public Austin laws (negatives)."""
    from p8 import finmodel as F
    bad = F.excluded_keys()
    pools = {"HAS_FINITE_MODEL": {}, "TRIVIAL": {}}
    for r in alps_rows():
        if r["status"] in pools:
            k = K.key(parse_law(r["law"]))
            if k not in bad:
                pools[r["status"]].setdefault(k, r["law"])
    out = {}
    for st, n, tag in (("HAS_FINITE_MODEL", npos, "pos"), ("TRIVIAL", nneg, "neg")):
        ks = sorted(pools[st], key=lambda k: hashlib.sha256(k.encode()).hexdigest())[:n]
        out.update({f"{tag}{i:04d}": pools[st][k] for i, k in enumerate(ks)})
    out.update({f"aus{n}": t for n, t in record5.KNOWN_AUSTIN_10.items()})
    return out


def target_set(name: str) -> dict:
    if name == "open":
        return json.loads((K.LAB / "runs8" / "sets" / "open_all.json").read_text(encoding="utf-8"))["laws"]
    es = K.open_list()["entries"]
    if name == "e":
        return {e["id"]: e["law"] for e in es if e["id"].startswith("E")}
    if name == "hneg":
        hs = sorted((e for e in es if e["id"].startswith("H")), key=lambda e: hashlib.sha256(e["id"].encode()).hexdigest())
        return {e["id"]: e["law"] for e in hs[:300]}
    raise ValueError(name)


# ------------------------------------------------------------------------------------------------ commands

def run_laws(laws: dict, of, S: Search, arms=("M", "C", "X")):
    done = set()
    if of.exists():
        done = {json.loads(l)["id"] for l in of.read_text(encoding="utf-8").splitlines() if l.strip()}
    todo = [i for i in laws if i not in done]
    K.log(f"{of.name}: {len(todo)} laws to run ({len(done)} done), device {S.dev}")
    t00 = time.time()
    with of.open("a", encoding="utf-8") as fh:
        for n, i in enumerate(todo):
            law = parse_law(laws[i])
            t0 = time.time()
            rec = {"id": i, "law": show_law(law), "nvars": n_vars(law), "hits": {}}
            for fam in S.fams:
                if fam["arm"] not in arms:
                    continue
                cnt, comm, first = S.solve(law, fam, SETTINGS["keep_solutions"])
                if cnt:
                    acc = accept(law, first[0][0], first[0][1], fam["p"])
                    h = {"count": cnt, "commuting": comm, "first": first[0][:2], "accept": acc}
                    nc = next((f for f in first if not f[2]), None)
                    if nc is not None:
                        h["noncommuting"] = nc[:2]
                        h["noncommuting_accept"] = accept(law, nc[0], nc[1], fam["p"])
                    rec["hits"][fam["name"]] = h
            rec["secs"] = round(time.time() - t0, 3)
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            if (n + 1) % 50 == 0:
                K.log(f"  {n + 1}/{len(todo)} laws, {time.time() - t00:.0f} s")
                if not K.on_ac():
                    K.log("on battery: stopping (resumable)")
                    return 2
    return 0


def cmd_selftest(a):
    rng = random.Random(0)
    ok = True
    # (a) similarity classes: the count, and for small cases pairwise non-similarity and coverage by brute force
    for p, d, want in ((2, 1, 2), (2, 2, 6), (2, 3, 14), (2, 4, 34), (3, 2, 12)):
        got = len(canonical_forms(p, d))
        print(f"canonical forms F{p}^{d}: {got} (expected {want})")
        ok &= got == want
    for p, d in ((2, 2), (2, 3), (3, 2)):
        allm = all_matrices(p, d).astype(np.int64)
        key = {m.tobytes(): i for i, m in enumerate(allm)}
        gl = [g for g in allm if round(np.linalg.det(g)) % p != 0]
        inv = []
        for g in gl:
            for h in gl:
                if ((g @ h) % p == np.eye(d, dtype=np.int64)).all():
                    inv.append(h)
                    break
        orbit = {}
        for i, m in enumerate(allm):
            if i in orbit:
                continue
            for g, h in zip(gl, inv):
                orbit.setdefault(key[((g @ m @ h) % p).tobytes()], i)
        reps = {orbit[key[m.astype(np.int64).tobytes()]] for m in canonical_forms(p, d)}
        n_orb = len(set(orbit.values()))
        print(f"  brute force F{p}^{d}: {n_orb} orbits; canonical forms hit {len(reps)} distinct orbits")
        ok &= len(reps) == n_orb
    # (b) the model's criterion (A2) against the brute-force table on random twisted structures
    laws = ["x = x*x", "x*y = y*x", "x*(y*z) = (x*y)*z", "x = (x*y)*y", "x = x*y", "x*y = x*z",
            "(x*y)*(z*w) = (x*z)*(y*w)", "x = y*(y*x)", "x = (y*x)*y", "x*x = y*y"]
    laws += [t for _, t in K.dev_laws("train", ("HARD",))[:6]]
    agree = tot = pos = 0
    for trial in range(1500):
        p = 2
        n, d = rng.choice([(1, 1), (1, 2), (2, 1), (2, 2), (3, 1)])
        kind = rng.choice(["proj", "add", "const", "rand"])
        base = np.array([[{"proj": i, "add": (i + j) % n, "const": 0, "rand": rng.randrange(n)}[kind]
                          for j in range(n)] for i in range(n)])
        pool = [np.zeros((d, d), dtype=np.int64), np.eye(d, dtype=np.int64)]
        style = rng.choice(["01", "rand", "const"])

        def mat():
            if style == "01":
                return pool[rng.randrange(2)]
            return np.array([[rng.randrange(p) for _ in range(d)] for _ in range(d)])

        if style == "const":
            l0, o0 = mat(), mat()
            Lam = np.array([[l0] * n] * n)
            Om = np.array([[o0] * n] * n)
        else:
            Lam = np.array([[mat() for _ in range(n)] for _ in range(n)])
            Om = np.array([[mat() for _ in range(n)] for _ in range(n)])
        c = np.array([[[rng.randrange(p) if rng.random() < 0.5 else 0 for _ in range(d)] for _ in range(n)]
                      for _ in range(n)])
        if rng.random() < 0.4:
            c[:] = 0
        law = parse_law(rng.choice(laws))
        if (n * p ** d) ** n_vars(law) > 300_000:
            continue
        got = struct_holds(law, base, Lam, Om, c, p)["holds"]
        from p8 import finmodel as F
        want = bool(F.check_table(struct_table(base, Lam, Om, c, p), law)["ok"])
        tot += 1
        agree += got == want
        pos += want
    print(f"criterion (A2) vs brute-force table on random extensions: {agree} of {tot} agree ({pos} structures satisfy "
          f"their law)")
    ok &= agree == tot and pos > 20
    # (c) the torch search against the table checker, exhaustively for F_2^2, and the integer checker
    S = Search(a.device)
    fam = next(f for f in S.fams if f["name"] == "M:F2^2")
    from p8 import finmodel as F
    allm = all_matrices(2, 2)
    bad = n_sol = 0
    for text in laws[:8] + ["x = (y*x)*(x*(z*y))", "x = y*((x*y)*x)"]:
        law = parse_law(text)
        cnt, comm, first = S.solve(law, fam, keep=1000)
        sols = {(json.dumps(f[0]), json.dumps(f[1])) for f in first}
        for A in allm:
            for B in allm:
                t = bool(F.check_table(linear_table(A.tolist(), B.tolist(), 2), law)["ok"])
                s = (json.dumps(A.tolist()), json.dumps(B.tolist())) in sols
                i = identities_int(law, A.tolist(), B.tolist(), 2)
                bad += (t != s) or (t != i)
                n_sol += t
    print(f"torch search vs table checker vs integer checker, all 256 pairs of F_2^2 on 10 laws: {bad} disagreements "
          f"({n_sol} solutions)")
    ok &= bad == 0 and n_sol > 0
    print("families:", [(f["name"], f["na"] * f["nb"]) for f in S.fams if f["arm"] != "C"],
          "C:", len([f for f in S.fams if f["arm"] == "C"]), "fields,",
          sum(f["na"] * f["nb"] for f in S.fams if f["arm"] == "C"), "pairs")
    print("SELFTEST", "PASS" if ok else "FAIL")
    return 0 if ok else 1


def freeze():
    OUT.mkdir(parents=True, exist_ok=True)
    f = OUT / "settings.json"
    cur = {"settings": SETTINGS, "code_sha256": K.sha_file(K.LAB / "p8" / "extcomp.py")}
    if f.exists():
        old = json.loads(f.read_text())
        if old["settings"] != SETTINGS or old["code_sha256"] != cur["code_sha256"]:
            raise SystemExit("extcomp settings or code changed after the freeze: " + str(f))
        return old
    cur["frozen"] = K.now()
    f.write_text(json.dumps(cur, indent=1))
    return cur


def cmd_dev(a):
    if not K.on_ac():
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    return run_laws(dev_sets(a.npos, a.nneg), OUT / "dev.jsonl", Search(a.device))


def cmd_run(a):
    if not K.on_ac():
        return 2
    fz = freeze()
    K.log("frozen settings", fz["frozen"], fz["code_sha256"][:16])
    laws = target_set(a.set)
    if a.limit:
        laws = dict(list(laws.items())[:a.limit])
    return run_laws(laws, OUT / f"{a.set}.jsonl", Search(a.device))


def rows(name):
    f = OUT / f"{name}.jsonl"
    return [json.loads(l) for l in f.read_text(encoding="utf-8").splitlines() if l.strip()] if f.exists() else []


def arm_hit(r, arm, char=None):
    """Accepted hit of the law in an arm (optionally only in characteristic `char`)."""
    for name, h in r["hits"].items():
        if name[0] == arm and h["accept"]["accepted"]:
            if char is None or name.startswith(f"{arm}:F{char}^") or (arm == "C" and _char(name) == char):
                return True
    return False


def _char(name):
    q = int(name[name.index("(") + 1:name.index(")")])
    return next(p for p in range(2, q + 1) if q % p == 0)


def cmd_table(a):
    for name in ("dev", "open", "e", "hneg"):
        rs = rows(name)
        if not rs:
            continue
        print(f"\n== {name}: {len(rs)} laws, {sum(r['secs'] for r in rs):.0f} s")
        groups = {}
        if name == "dev":
            for r in rs:
                groups.setdefault(r["id"][:3], []).append(r)
        elif name == "open":
            sw = {json.loads(l)["id"]: json.loads(l) for l in
                  (K.LAB / "runs8" / "fin" / "open_all.jsonl").read_text().splitlines() if l.strip()}
            for r in rs:
                groups.setdefault("O, model in the 2026-11-17 sweep" if sw[r["id"]]["found"]
                                  else "O, NO model in the 2026-11-17 sweep", []).append(r)
        else:
            groups[name] = rs
        for g, gr in sorted(groups.items()):
            m, c, x = [sum(arm_hit(r, arm) for r in gr) for arm in "MCX"]
            anyh = sum(any(h["accept"]["accepted"] for h in r["hits"].values()) for r in gr)
            m_only = sum(arm_hit(r, "M") and not arm_hit(r, "C", 2) for r in gr)
            rej = sum(not h["accept"]["accepted"] for r in gr for h in r["hits"].values())
            nonc = sum(any(n[0] == "M" and h["count"] > h["commuting"] for n, h in r["hits"].items()) for r in gr)
            print(f"  {g}: laws {len(gr)} | any arm {anyh} | M (F_2 matrices, d<=4) {m} | C (fields) {c} | "
                  f"X (odd matrices) {x} | M and no char-2 field among C {m_only} | M with a non-commuting pair {nonc} "
                  f"| hits refused by acceptance {rej}")
        if name in ("open", "e", "hneg"):
            lv = {}
            for r in rs:
                for n, h in r["hits"].items():
                    lv[h["accept"]["level"]] = lv.get(h["accept"]["level"], 0) + 1
            print("  acceptance levels of the stored first hits:", lv)
            sizes = {}
            for r in rs:
                acc = [h["accept"]["n"] for h in r["hits"].values() if h["accept"]["accepted"]]
                if acc:
                    sizes[min(acc)] = sizes.get(min(acc), 0) + 1
            print("  smallest accepted model size per law:", dict(sorted(sizes.items())))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["selftest", "dev", "run", "table"])
    ap.add_argument("--set", default="open")
    ap.add_argument("--npos", type=int, default=300)
    ap.add_argument("--nneg", type=int, default=300)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--device", default=None)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
