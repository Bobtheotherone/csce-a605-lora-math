"""p9.hpl: INFINITE models on the rationals that are homogeneous, continuous and piecewise linear (agent-derived tool).

    a * b = f(a, b),   f : Q^2 -> Q,   f(t a, t b) = t f(a, b) for t > 0,   continuous,
    linear on each sector between consecutive rays of a fixed fan (the rays of a few lines through the origin).

f is fixed by its values v_i = f(d_i) on the ray vectors d_i (integer vectors).  Bruno Le Floch's rational model of
E13102 (2025) is in this family: lines a = 0, b = 0, b = a; rays (1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1);
values -1/2, 0, 1, 1, 0, -1 (positive control).  Every member is an infinite magma; a member that satisfies a law
whose finite models are all trivial (E9663) would be a nontrivial infinite model of it.

Search: every value tuple from a small value set (vectorised numpy, float64), filtered on random integer points, the
survivors re-checked in EXACT rational arithmetic on many random points.  A survivor is a CANDIDATE only: an exact
proof (cell decomposition of Q^3) is needed before any claim (rule A2: Lean for "Verified").

  python3 -m p9.hpl control                       # Le Floch's model satisfies E13102 (exact, random points)
  python3 -m p9.hpl search "<law>" --lines "0,inf,1" --vals std --out runs9/hpl/X.jsonl
  python3 -m p9.hpl sweep "<law>" --nlines 3 --out ...     # all line sets of that size from the slope pool
Memory: chunks of CHUNK candidates; about 60 bytes x CHUNK x points x term size. Run under ulimit -v.
Human-written machinery (rule A1): Claude, lab agent, 2026-12-02.  Symbolic/numeric; no model weights.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

import numpy as np

SLOPES = {"0": (1, 0), "inf": (0, 1), "1": (1, 1), "-1": (1, -1), "2": (1, 2), "1/2": (2, 1), "-2": (1, -2),
          "-1/2": (2, -1), "3": (1, 3), "1/3": (3, 1), "-3": (1, -3), "-1/3": (3, -1)}
VALSETS = {
    "tiny": ["0", "1", "-1", "1/2", "-1/2"],
    "mid": ["0", "1", "-1", "2", "-2", "1/2", "-1/2", "1/4", "-1/4"],
    "std": ["0", "1", "-1", "2", "-2", "1/2", "-1/2", "3/2", "-3/2", "1/3", "-1/3", "2/3", "-2/3", "3", "-3"],
    "wide": ["0", "1", "-1", "2", "-2", "1/2", "-1/2", "3/2", "-3/2", "1/3", "-1/3", "2/3", "-2/3", "3", "-3",
             "1/4", "-1/4", "3/4", "-3/4", "4", "-4"],
}


# ---------------------------------------------------------------- laws
def parse_term(s):
    s = s.replace(" ", "")
    pos = 0

    def atom():
        nonlocal pos
        if s[pos] == "(":
            pos += 1
            t = expr()
            assert s[pos] == ")", s
            pos += 1
            return t
        v = s[pos]
        pos += 1
        return v

    def expr():
        nonlocal pos
        t = atom()
        while pos < len(s) and s[pos] in "*◇":
            pos += 1
            t = (t, atom())
        return t

    t = expr()
    assert pos == len(s), s
    return t


def parse_law(law):
    l, r = law.split("=")
    return parse_term(l), parse_term(r)


def tvars(t, acc=None):
    acc = [] if acc is None else acc
    if isinstance(t, str):
        if t not in acc:
            acc.append(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


# ---------------------------------------------------------------- fans
def fan(line_keys):
    """rays (integer vectors, sorted by angle in [-pi, pi)) of the given lines"""
    rays = []
    for k in line_keys:
        a, b = SLOPES[k]
        rays += [(a, b), (-a, -b)]
    rays = sorted(set(rays), key=lambda d: math.atan2(d[1], d[0]))
    return rays


def sector_coefs(rays, vals):
    """vals: array (N, m) of ray values -> coefA, coefB (N, m): f = coefA[i] a + coefB[i] b on sector i
    (sector i is the cone between rays i and i+1 mod m)"""
    m = len(rays)
    N = vals.shape[0]
    cA = np.empty((N, m))
    cB = np.empty((N, m))
    for i in range(m):
        d1, d2 = rays[i], rays[(i + 1) % m]
        M = np.array([[d1[0], d2[0]], [d1[1], d2[1]]], dtype=float)   # (a,b) = s d1 + t d2
        Mi = np.linalg.inv(M)                                           # (s,t) = Mi (a,b)
        # f = s v1 + t v2 = (v1 Mi[0,0] + v2 Mi[1,0]) a + (v1 Mi[0,1] + v2 Mi[1,1]) b
        v1, v2 = vals[:, i], vals[:, (i + 1) % m]
        cA[:, i] = v1 * Mi[0, 0] + v2 * Mi[1, 0]
        cB[:, i] = v1 * Mi[0, 1] + v2 * Mi[1, 1]
    return cA, cB


def make_op(rays, cA, cB):
    angles = np.array([math.atan2(d[1], d[0]) for d in rays])
    m = len(rays)

    def op(A, B):
        th = np.arctan2(B, A)
        sec = np.searchsorted(angles, th, side="right") - 1
        sec[sec < 0] = m - 1
        a = np.take_along_axis(cA, sec, axis=1) if sec.ndim == 2 else cA[:, sec]
        b = np.take_along_axis(cB, sec, axis=1) if sec.ndim == 2 else cB[:, sec]
        return a * A + b * B
    return op


def evaluate(t, env, op):
    if isinstance(t, str):
        return env[t]
    return op(evaluate(t[0], env, op), evaluate(t[1], env, op))


# ---------------------------------------------------------------- exact
def exact_f(rays, vals_frac):
    m = len(rays)
    angles = [math.atan2(d[1], d[0]) for d in rays]
    coefs = []
    for i in range(m):
        d1, d2 = rays[i], rays[(i + 1) % m]
        det = d1[0] * d2[1] - d2[0] * d1[1]
        # inverse of [[d1x, d2x],[d1y, d2y]] = 1/det [[d2y, -d2x],[-d1y, d1x]]
        mi = [[Fraction(d2[1], det), Fraction(-d2[0], det)], [Fraction(-d1[1], det), Fraction(d1[0], det)]]
        v1, v2 = vals_frac[i], vals_frac[(i + 1) % m]
        coefs.append((v1 * mi[0][0] + v2 * mi[1][0], v1 * mi[0][1] + v2 * mi[1][1]))

    def in_sector(i, a, b):
        d1, d2 = rays[i], rays[(i + 1) % m]
        # (a,b) in cone(d1, d2): cross(d1, p) >= 0 and cross(p, d2) >= 0 (cone angle < pi)
        return d1[0] * b - d1[1] * a >= 0 and a * d2[1] - b * d2[0] >= 0

    def f(a, b):
        if a == 0 and b == 0:
            return Fraction(0)
        for i in range(m):
            if in_sector(i, a, b):
                ca, cb = coefs[i]
                return ca * a + cb * b
        raise AssertionError("no sector")
    return f


def exact_check(law, rays, vals_frac, npts=400, seed=1, box=60):
    lt, rt = law
    f = exact_f(rays, vals_frac)

    def ev(t, env):
        if isinstance(t, str):
            return env[t]
        return f(ev(t[0], env), ev(t[1], env))
    vs = sorted(set(tvars(lt) + tvars(rt)))
    rnd = random.Random(seed)
    bad = 0
    for k in range(npts):
        env = {v: Fraction(rnd.randint(-box, box), rnd.randint(1, 7)) for v in vs}
        if k < 3 ** len(vs):                       # also the small lattice points (boundaries!)
            idx = k
            for v in vs:
                env[v] = Fraction(idx % 3 - 1)
                idx //= 3
        if ev(lt, env) != ev(rt, env):
            bad += 1
            if bad >= 1:
                return False, env
    return True, None


# ---------------------------------------------------------------- search
def parse_fix(spec):
    """'1,0:1;-1,0:-1' -> {(1,0): Fraction(1), (-1,0): Fraction(-1)}"""
    out = {}
    for item in (spec or "").split(";"):
        if item.strip():
            d, v = item.split(":")
            a, b = (int(z) for z in d.split(","))
            out[(a, b)] = Fraction(v)
    return out


def search(law_text, line_keys, valset, chunk=400000, npts1=2, npts2=40, seed=7, log=None, limit_s=None, fix=None,
           extra=None):
    """fix: {ray: value} for rays whose value is forced (the other rays are enumerated); extra: list of
    (name, law_text) checked exactly on every hit (reported, not filtered)"""
    law = parse_law(law_text)
    lt, rt = law
    vs = sorted(set(tvars(lt) + tvars(rt)))
    rays = fan(line_keys)
    m = len(rays)
    fix = {d: v for d, v in (fix or {}).items() if d in rays}
    free = [i for i, d in enumerate(rays) if d not in fix]
    V = [Fraction(x) for x in VALSETS[valset]]
    Vf = np.array([float(x) for x in V])
    total = len(V) ** len(free)
    rng = np.random.default_rng(seed)
    P1 = {v: rng.integers(-1000, 1000, size=npts1).astype(float) for v in vs}
    P2 = {v: rng.integers(-1000, 1000, size=npts2).astype(float) for v in vs}
    found = []
    t0 = time.time()
    done = 0
    # enumerate value tuples as mixed-radix integers
    for start in range(0, total, chunk):
        idx = np.arange(start, min(total, start + chunk), dtype=np.int64)
        digits = np.empty((len(idx), len(free)), dtype=np.int64)
        r = idx.copy()
        for j in range(len(free)):
            digits[:, j] = r % len(V)
            r //= len(V)
        vals = np.empty((len(idx), m))
        for i, d in enumerate(rays):
            if d in fix:
                vals[:, i] = float(fix[d])
        vals[:, free] = Vf[digits]
        cA, cB = sector_coefs(rays, vals)
        op = make_op(rays, cA, cB)
        env = {v: np.broadcast_to(P1[v], (len(idx), npts1)).copy() for v in vs}
        L = evaluate(lt, env, op)
        R = evaluate(rt, env, op)
        ok = np.all(np.abs(L - R) <= 1e-7 * (1 + np.abs(L) + np.abs(R)), axis=1)
        sel = np.nonzero(ok)[0]
        if len(sel):
            vals2 = vals[sel]
            cA2, cB2 = sector_coefs(rays, vals2)
            op2 = make_op(rays, cA2, cB2)
            env2 = {v: np.broadcast_to(P2[v], (len(sel), npts2)).copy() for v in vs}
            L2 = evaluate(lt, env2, op2)
            R2 = evaluate(rt, env2, op2)
            ok2 = np.all(np.abs(L2 - R2) <= 1e-7 * (1 + np.abs(L2) + np.abs(R2)), axis=1)
            for s in sel[ok2]:
                vf = [fix[d] if d in fix else None for d in rays]
                for j, i in enumerate(free):
                    vf[i] = V[digits[s][j]]
                good, cex = exact_check(law, rays, vf)
                if good:
                    trivial = all(x == 0 for x in vf)
                    found.append({"vals": [str(x) for x in vf], "trivial_zero": trivial})
                    rec = {"law": law_text, "lines": line_keys, "rays": rays, "vals": [str(x) for x in vf],
                           "zero": trivial}
                    for nm, lx in (extra or []):
                        rec[nm] = exact_check(parse_law(lx), rays, vf, npts=200)[0]
                    if log:
                        log(json.dumps(rec))
        done = min(total, start + chunk)
        if limit_s and time.time() - t0 > limit_s:
            break
    return {"law": law_text, "lines": line_keys, "m": m, "valset": valset, "total": total, "done": done,
            "found": len(found), "nonzero": sum(1 for x in found if not x["trivial_zero"]),
            "secs": round(time.time() - t0, 1)}


def is_projection_like(law_text, rays, vals):
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("law", nargs="?")
    ap.add_argument("--lines", default="0,inf,1")
    ap.add_argument("--vals", default="std")
    ap.add_argument("--nlines", type=int, default=3)
    ap.add_argument("--pool", default="0,inf,1,-1,2,1/2,-2,-1/2")
    ap.add_argument("--slice", default="0/1")
    ap.add_argument("--chunk", type=int, default=400000)
    ap.add_argument("--out", default=None)
    ap.add_argument("--fix", default="")
    ap.add_argument("--must", default="", help="lines every fan of a sweep must contain")
    ap.add_argument("--extra", default="", help="name=law;name=law checked on every hit")
    a = ap.parse_args()
    out = open(a.out, "a") if a.out else None

    def log(s):
        print(s, flush=True)
        if out:
            out.write(s + "\n")
            out.flush()

    if a.cmd == "control":
        law = parse_law("x = y*((z*(x*(x*z)))*y)")
        rays = fan(["0", "inf", "1"])
        want = {(1, 0): "-1/2", (1, 1): "0", (0, 1): "1", (-1, 0): "1", (-1, -1): "0", (0, -1): "-1"}
        vals = [Fraction(want[d]) for d in rays]
        print("rays", rays, "vals", [str(v) for v in vals])
        print("E13102 exact check:", exact_check(law, rays, vals, npts=3000))
        print("E9663 exact check (expect False):", exact_check(parse_law("x = y*((z*y)*(x*(x*y)))"), rays, vals)[0])
        return
    if a.cmd == "search":
        r = search(a.law, a.lines.split(","), a.vals, chunk=a.chunk, log=log, fix=parse_fix(a.fix),
                   extra=[tuple(x.split("=", 1)) for x in a.extra.split(";") if x])
        log(json.dumps({"summary": r}))
        return
    if a.cmd == "sweep":
        must = [x for x in a.must.split(",") if x]
        pool = [x for x in a.pool.split(",") if x not in must]
        k, n = (int(x) for x in a.slice.split("/"))
        sets = [tuple(must) + c for c in itertools.combinations(pool, a.nlines - len(must))]
        for i, ls in enumerate(sets):
            if i % n != k:
                continue
            r = search(a.law, list(ls), a.vals, chunk=a.chunk, log=log, fix=parse_fix(a.fix),
                       extra=[tuple(x.split("=", 1)) for x in a.extra.split(";") if x])
            log(json.dumps({"summary": r}))
        return


if __name__ == "__main__":
    main()
