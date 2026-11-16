"""Phase 8, Austin side: LINEAR magma models  x*y = a.x + b.y  over small noncommutative rings.

Human-written general machinery (credit it next to any result: INVARIANTS A1).  Nothing here is tailored to a law.

Rings (one implementation, a dict  monomial -> nonzero integer coefficient):
  'P1'  Z[B], B = <S, T | T S = 1> the bicyclic monoid.  Monomial (alpha, beta) = S^len(alpha) T^len(beta).
  'P2'  the contracted ring of the polycyclic monoid P_2 = <X1, X2, Y1, Y2 | Yi Xj = delta_ij> (the integral Cohn /
        Toeplitz-Cuntz ring).  Monomial (alpha, beta) = X_alpha Y_beta with alpha, beta words over {0, 1}.
  'Zt'  the commutative control Z[t]; monomial = exponent.
SOUNDNESS (what a hit means): if the coefficients agree in the RING, the law holds in EVERY module over it, in
particular on finitely supported integer sequences (P1: S = shift right, T = shift left, T S = 1; P2: the Fock
representation on finitely supported functions of binary words, X_i = prepend letter i, Y_i = remove a leading
letter i or give 0; tests8/test_bicyclic_linear.py checks both actions against the ring product).  That module has
more than one element, so a hit is a NONTRIVIAL model, infinite because it has an injective non-surjective
endomorphism.  Only this direction is used.  (Review note 2026-11-16: the converse needs a faithful module; the Fock
representation is the one to use for P2.  The representation on N by n -> 2n, n -> 2n+1 named in an earlier version
of this docstring satisfies X1 Y1 + X2 Y2 = 1, which is false in the ring, so it is NOT faithful.)

OBSTRUCTION (proved in REPORT.md, checked by int_pairs / shadow below): a ring homomorphism R -> F to a finite
nonzero ring carries a linear model over R to a linear model on F, a nontrivial FINITE model.  Z[B] has the
augmentation S, T -> 1 onto Z (hence onto Z/2), so a law without nontrivial finite models has NO linear model over
Z[B], whatever a and b are.  P2 has no nonzero finite quotient (Y1 X1 = 1 makes X1 a unit in a finite ring, then
Y1 X2 = 0 gives X2 = 0, contradicting Y2 X2 = 1), so it is the smallest relative of the family that is not excluded.

CLI:  python -m p8.linmodel --group known|masked|unsolved|trivial|controls|small --ring P1|P2|Zt --level 1|2
          --maxlen 3 --out runs8/agents/bicyclic-linear/<name>.json [--nofilter] [--limit-laws N] [--budget 100]
"""
from __future__ import annotations

import argparse
import itertools
import json
import time
from pathlib import Path

from protected.phase5.terms5 import is_var, parse_law, show_law

LAB = Path(__file__).resolve().parents[1]


# ------------------------------------------------------------------ rings ---
def pmul(m1, m2):
    """Product of two monomials of P_n in normal form; None is the zero of the monoid.
    (X_a1 Y_b1)(X_a2 Y_b2): the last letter of b1 meets the first letter of a2; equal letters cancel (Y_i X_i = 1),
    different letters give zero (never happens when n = 1)."""
    a1, b1 = m1
    a2, b2 = m2
    i, j, n2 = len(b1), 0, len(a2)
    while i > 0 and j < n2:
        if b1[i - 1] != a2[j]:
            return None
        i -= 1
        j += 1
    return (a1 + a2[j:], b1[:i] + b2)


class Ring:
    def __init__(self, kind: str):
        assert kind in ("P1", "P2", "Zt"), kind
        self.kind = kind
        if kind == "Zt":
            self.one_m = 0
            self.mmul = lambda p, q: p + q
        else:
            self.n = int(kind[1:])
            self.one_m = ((), ())
            self.mmul = pmul
        self.one = {self.one_m: 1}

    def monomials(self, maxlen: int) -> list:
        if self.kind == "Zt":
            return list(range(maxlen + 1))
        out = []
        for k in range(maxlen + 1):
            for i in range(k + 1):
                for al in itertools.product(range(self.n), repeat=i):
                    for be in itertools.product(range(self.n), repeat=k - i):
                        out.append((al, be))
        return out

    def mul(self, u: dict, v: dict) -> dict:
        out, mm = {}, self.mmul
        for m1, c1 in u.items():
            for m2, c2 in v.items():
                m = mm(m1, m2)
                if m is None:
                    continue
                c = out.get(m, 0) + c1 * c2
                if c:
                    out[m] = c
                else:
                    del out[m]
        return out

    @staticmethod
    def add(u: dict, v: dict, sign: int = 1) -> dict:
        out = dict(u)
        for m, c in v.items():
            c = out.get(m, 0) + sign * c
            if c:
                out[m] = c
            else:
                del out[m]
        return out

    def show_m(self, m) -> str:
        if self.kind == "Zt":
            return "1" if m == 0 else ("t" if m == 1 else f"t^{m}")
        al, be = m
        if not al and not be:
            return "1"
        if self.kind == "P1":
            s = ("S" if len(al) == 1 else f"S^{len(al)}") if al else ""
            t = ("T" if len(be) == 1 else f"T^{len(be)}") if be else ""
            return s + t
        return "".join(f"X{i + 1}" for i in al) + "".join(f"Y{i + 1}" for i in be)

    def show(self, u: dict) -> str:
        if not u:
            return "0"
        parts = []
        for m, c in sorted(u.items(), key=lambda kv: repr(kv[0])):
            mono = self.show_m(m)
            if mono == "1":
                parts.append(f"{c:+d}")
            else:
                parts.append(("+" if c > 0 else "-") + ("" if abs(c) == 1 else str(abs(c))) + mono)
        s = " ".join(parts)
        return s[1:] if s.startswith("+") else s


def augment(u: dict) -> int:
    """Sum of the coefficients: the ring homomorphism S, T, t -> 1 (valid for P1 and Zt, NOT for P2)."""
    return sum(u.values())


# ----------------------------------------------- coefficient extraction ---
def term_coeffs(t, a: dict, b: dict, R: Ring) -> dict:
    """{variable: ring element}: the value of term t in the linear magma x*y = a.x + b.y is sum coeff[v].v ."""
    if is_var(t):
        return {t: dict(R.one)}
    out = {}
    for v, c in term_coeffs(t[0], a, b, R).items():
        p = R.mul(a, c)
        if p:
            out[v] = p
    for v, c in term_coeffs(t[1], a, b, R).items():
        p = R.mul(b, c)
        if p:
            s = R.add(out.get(v, {}), p)
            if s:
                out[v] = s
            else:
                out.pop(v, None)
    return out


def law_holds(law, a: dict, b: dict, R: Ring) -> bool:
    """Exact: the law holds identically in the linear magma over R (and, R acting faithfully, on the module)."""
    return term_coeffs(law[0], a, b, R) == term_coeffs(law[1], a, b, R)


def leaves(t, path=()) -> list:
    """[(variable, path)]; path = tuple of 0 (left factor, multiplies by a) / 1 (right factor, by b), root first."""
    if is_var(t):
        return [(t, path)]
    return leaves(t[0], path + (0,)) + leaves(t[1], path + (1,))


def law_leaves(law) -> list:
    """[(variable, path, sign)] with sign +1 for the left side and -1 for the right side."""
    return [(v, p, 1) for v, p in leaves(law[0])] + [(v, p, -1) for v, p in leaves(law[1])]


def holds_mono(lv, sa, ma, sb, mb, R: Ring) -> bool:
    """Fast path of law_holds for signed monomials a = sa*ma, b = sb*mb (same answer; tested against it)."""
    mm = R.mmul
    memo = {(): (1, R.one_m)}
    acc = {}
    for v, path, sg in lv:
        e = memo.get(path)
        if e is None:
            k = len(path) - 1                       # longest known prefix
            while path[:k] not in memo:
                k -= 1
            e = memo[path[:k]]
            for d in range(k, len(path)):
                if e is not None:
                    m = mm(e[1], mb if path[d] else ma)
                    e = None if m is None else (e[0] * (sb if path[d] else sa), m)
                memo[path[:d + 1]] = e
        if e is None:
            continue
        key = (v, e[1])
        c = acc.get(key, 0) + sg * e[0]
        if c:
            acc[key] = c
        else:
            del acc[key]
    return not acc


def int_pairs(law, vals=(-2, -1, 0, 1, 2)) -> list:
    """All integer pairs (p, q) for which the law holds in the linear magma x*y = p x + q y over Z."""
    lv = law_leaves(law)
    out = []
    for p in vals:
        for q in vals:
            acc = {}
            for v, path, sg in lv:
                c = sg
                for d in path:
                    c *= q if d else p
                acc[v] = acc.get(v, 0) + c
            if not any(acc.values()):
                out.append((p, q))
    return out


def shadow(law, primes=(2, 3, 5)) -> dict:
    """{prime: [(p, q)]}: the linear models x*y = p x + q y of the law on Z/prime (finite, nontrivial)."""
    lv = law_leaves(law)
    res = {}
    for pr in primes:
        ok = []
        for p in range(pr):
            for q in range(pr):
                acc = {}
                for v, path, sg in lv:
                    c = sg
                    for d in path:
                        c = (c * (q if d else p)) % pr
                    acc[v] = (acc.get(v, 0) + c) % pr
                if not any(acc.values()):
                    ok.append((p, q))
        res[pr] = ok
    return res


# ----------------------------------------------------------------- search ---
def candidates(R: Ring, maxlen: int, level: int) -> list:
    """Level 1: signed monomials of length <= maxlen.  Level 2: these and the sums of two distinct ones."""
    mons = R.monomials(maxlen)
    out = [{m: s} for m in mons for s in (1, -1)]
    if level >= 2:
        for m1, m2 in itertools.combinations(mons, 2):
            for s1 in (1, -1):
                for s2 in (1, -1):
                    out.append({m1: s1, m2: s2})
    return out


def search(law, R: Ring, maxlen=3, level=1, limit=8, prefilter=True, deadline=None) -> dict:
    """Search a, b among candidates(R, maxlen, level).  Returns {'n_hits', 'hits', 'tested', 'complete', ...}.
    prefilter (exact, P1 and Zt only): the image under S, T, t -> 1 must be an integer linear model."""
    lv = law_leaves(law)
    hits, n_hits, tested, complete = [], 0, 0, True
    use_aug = prefilter and R.kind in ("P1", "Zt")
    ip = set(int_pairs(law)) if use_aug else None
    if level == 1:
        mons = R.monomials(maxlen)
        for ma in mons:
            if deadline and time.time() > deadline:
                complete = False
                break
            for sa in (1, -1):
                for mb in mons:
                    for sb in (1, -1):
                        if use_aug and (sa, sb) not in ip:
                            continue
                        tested += 1
                        if holds_mono(lv, sa, ma, sb, mb, R):
                            n_hits += 1
                            if len(hits) < limit:
                                hits.append((R.show({ma: sa}), R.show({mb: sb})))
    else:
        cands = candidates(R, maxlen, level)
        augs = [augment(c) for c in cands] if use_aug else None
        for i, a in enumerate(cands):
            if deadline and time.time() > deadline:
                complete = False
                break
            for j, b in enumerate(cands):
                if use_aug and (augs[i], augs[j]) not in ip:
                    continue
                tested += 1
                if law_holds(law, a, b, R):
                    n_hits += 1
                    if len(hits) < limit:
                        hits.append((R.show(a), R.show(b)))
    return {"n_hits": n_hits, "hits": hits, "tested": tested, "complete": complete,
            "int_pairs": sorted(ip) if ip is not None else None}


# ----------------------------------------------------------------- groups ---
CONTROLS = {  # laws WITH finite models, with hand-derived solution counts (tests8/test_bicyclic_linear.py)
    "C1": "x = (x*y)*y",      # a^2 = 1, (a+1) b = 0  ->  a = -1, b free
    "C2": "x = y*(y*x)",      # b^2 = 1, (1+b) a = 0  ->  b = -1, a free
    "C3": "x = (y*x)*y",      # a b = 1, a^2 + b = 0  ->  a = b = -1
    "C4": "x = x*x",          # a + b = 1
}


def small_laws(max_ops=3, nvars=3) -> dict:
    """Every law x = T with 1..max_ops products over at most nvars variables, canonical, one per text."""
    def terms(k):
        if k == 0:
            return list(range(nvars))
        out = []
        for i in range(k):
            for l in terms(i):
                for r in terms(k - 1 - i):
                    out.append((l, r))
        return out
    seen, out = set(), {}
    for k in range(1, max_ops + 1):
        for t in terms(k):
            s = show_law(parse_law(show_law((0, t))))
            if s not in seen:
                seen.add(s)
                out[f"S{len(out):04d}"] = s
    return out


def _dev_rows() -> dict:
    d = json.loads((LAB / "runs8/sets/dev.json").read_text())["laws"]
    if isinstance(d, dict):
        rows = {k: (v if isinstance(v, str) else v.get("law")) for k, v in d.items()}
    else:
        rows = {r["id"]: r["law"] for r in d}
    return {k: v for k, v in rows.items() if k < "L0300"}        # ids L0300 and up stay untouched


def group_laws(group: str) -> dict:
    """{id: law text}.  Only non-target sources (see the phase-8 task sheet); the caller applies the firewall."""
    if group == "known":
        from protected.phase5 import record5
        return {f"E{k}": v for k, v in record5.KNOWN_AUSTIN_10.items()}
    if group == "controls":
        return dict(CONTROLS)
    if group == "small":
        return small_laws()
    dev = _dev_rows()
    masks = json.loads((LAB / "runs8/probe/triv_masks.json").read_text())
    proved = set()
    for f in ("triv_tier1.jsonl", "triv_tier2.jsonl"):
        p = LAB / "runs8/probe" / f
        if p.exists():
            for line in p.read_text().splitlines():
                if line.strip():
                    r = json.loads(line)
                    if r.get("status") == "Theorem" or r.get("proof"):
                        proved.add(r.get("id"))
    if group == "masked":   # the 108 development laws with a certified mask program (they are not in dev.json)
        return {f"M{i:03d}": s for i, s in enumerate(sorted(k for k, v in masks.items() if v))}
    if group == "trivial":
        return {k: v for k, v in dev.items() if k in proved}
    if group == "unsolved":
        return {k: v for k, v in dev.items() if not masks.get(v) and k not in proved}
    raise SystemExit(f"unknown group {group}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", required=True)
    ap.add_argument("--ring", default="P1")
    ap.add_argument("--level", type=int, default=1)
    ap.add_argument("--maxlen", type=int, default=3)
    ap.add_argument("--nofilter", action="store_true")
    ap.add_argument("--limit-laws", type=int, default=0)
    ap.add_argument("--part", default="0/1", help="i/n: take the laws with index = i mod n")
    ap.add_argument("--budget", type=float, default=100.0, help="wall seconds for the whole run")
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    from p8.common import key, now
    from p8.finmodel import excluded_keys
    t0 = time.time()
    bad = excluded_keys()            # firewall_keys() + ALPS NO_FINITE_MODEL / OPEN classes (review fix 2026-11-16)
    laws = group_laws(a.group)
    R = Ring(a.ring)
    pi, pn = (int(s) for s in a.part.split("/"))
    ids = [k for i, k in enumerate(sorted(laws)) if i % pn == pi]
    if a.limit_laws:
        ids = ids[:a.limit_laws]
    rows, skipped, not_run = [], [], []
    for lid in ids:
        law = parse_law(laws[lid])
        if key(law) in bad:
            skipped.append(lid)                     # firewall: never evaluate a listed class
            continue
        left = a.budget - (time.time() - t0)
        if left <= 0:
            not_run.append(lid)
            continue
        r = search(law, R, a.maxlen, a.level, prefilter=not a.nofilter, deadline=time.time() + left)
        sh = shadow(law)
        rows.append({"id": lid, "law": laws[lid], **r, "shadow_counts": {str(p): len(v) for p, v in sh.items()}})
    out = {"written": now(), "group": a.group, "ring": a.ring, "level": a.level, "maxlen": a.maxlen,
           "prefilter": not a.nofilter, "part": a.part, "n_candidates": len(candidates(R, a.maxlen, a.level)),
           "n_laws": len(rows), "n_complete": sum(r["complete"] for r in rows),
           "n_with_hit": sum(1 for r in rows if r["n_hits"]), "n_with_finite_shadow": sum(
               1 for r in rows if any(r["shadow_counts"].values())),
           "tested_pairs": sum(r["tested"] for r in rows), "firewall_skipped": skipped, "not_run": not_run,
           "exclusion": "p8.common.firewall_keys() + classes of ALPS NO_FINITE_MODEL and OPEN rows",
           "seconds": round(time.time() - t0, 1), "rows": rows}
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps(out, indent=1))
    print(json.dumps({k: v for k, v in out.items() if k != "rows"}))
    for r in rows:
        if r["n_hits"]:
            print("HIT", r["id"], r["law"], r["n_hits"], r["hits"][:3])


if __name__ == "__main__":
    main()
