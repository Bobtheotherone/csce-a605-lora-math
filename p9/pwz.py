"""p9.pwz: INFINITE models on the integers: translation-invariant magmas with a piecewise-affine function.

    a * b  =  a + f(b - a)      on Z,       f(n) = (alpha_r n + beta_r) / delta_r   for n = r mod m   (integer-valued)

Maps such as n -> 2n (injective, not surjective) and n -> floor(n/2) (surjective, not injective) are in the family,
so it can hold models of laws whose finite models are all trivial; the purely affine case m = 1 is the linear family
that p9.nclin closes.  Translations are automorphisms, so  x = t  holds iff it holds at x = 0.

Search: every f with modulus m <= M and small coefficients; a candidate is tested on a few points (most fail on the
first), survivors on a box, and what remains is PROVED by a finite case analysis: with y = L*k + s (L a power of the
moduli, k any integer, s a residue) every application of f in the law sees an argument that is affine in the k's with
all coefficients divisible by m, so its residue, hence its affine piece, is known; the law's value is then one affine
expression per case, and it must be the constant 0.  (verify; an independent re-implementation is owed before a
claim.)

  python -m p9.pwz one "<law>" [--m 3]
  python -m p9.pwz dev --out runs9/pwz/dev.jsonl
  python -m p9.pwz run --laws <file.json> --out <file.jsonl>
  python -m p9.pwz table --out <file.jsonl>
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.  Symbolic; no model weights.
"""
from __future__ import annotations

import argparse
import collections
import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
ALPHAS = (-2, -1, 0, 1, 2, 3, 4)
DELTAS = (1, 2, 3, 4)
BETAS = (-2, -1, 0, 1, 2)


def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


def pieces(r, m):
    """Affine maps n -> (alpha n + beta)/delta that are integer-valued on r + mZ, each function once."""
    out, seen = [], set()
    for d in DELTAS:
        for a in ALPHAS:
            if (a * m) % d:
                continue
            for b in BETAS:
                if (a * r + b) % d:
                    continue
                g = math.gcd(math.gcd(a, b), d)
                key = (a // g, b // g, d // g)
                if key not in seen:
                    seen.add(key)
                    out.append(key)
    return out


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


def make_eval(t, x, others):
    """A function (f pieces, m, values of the other variables) -> the value of t at x = 0."""
    def ev(u, env, P, m):
        if isinstance(u, int):
            return env[u]
        a = ev(u[0], env, P, m)
        b = ev(u[1], env, P, m)
        n = b - a
        al, be, de = P[n % m]
        return a + (al * n + be) // de
    return ev


def points(k, small=True):
    base = [0, 1, -1, 2, 3, -2, 5, -3, 4, 7, -5, 6, 11, -7]
    pts = list(itertools.product(base[:6 if small else 14], repeat=k))
    pts.sort(key=lambda p: sum(abs(z) for z in p))
    return pts


def search(law, M=3, secs=60.0, limit=3):
    """Candidates that pass the box test: [(m, pieces)]; and the number of candidates tried."""
    x, t = law
    others = sorted(tvars(t) - {x})
    ev = make_eval(t, x, others)
    quick = points(len(others))
    box = points(len(others), small=False)
    t_end = time.time() + secs
    found, tried = [], 0
    for m in range(1, M + 1):
        choices = [pieces(r, m) for r in range(m)]
        for P in itertools.product(*choices):
            tried += 1
            if tried % 4096 == 0 and time.time() > t_end:
                return found, tried, False
            env = {x: 0}
            ok = True
            for p in quick:
                for v, z in zip(others, p):
                    env[v] = z
                if ev(t, env, P, m) != 0:
                    ok = False
                    break
            if not ok:
                continue
            for p in box:
                for v, z in zip(others, p):
                    env[v] = z
                if ev(t, env, P, m) != 0:
                    ok = False
                    break
            if ok:
                found.append((m, P))
                if len(found) >= limit:
                    return found, tried, True
    return found, tried, True


def verify(law, m, P, max_cases=2_000_000):
    """Exact proof by residue cases.  (ok, number of cases)   Every variable is  L*k + s  with L a power of m times the
    denominators; an expression is a dict {variable: coefficient, None: constant} (integers)."""
    x, t = law
    others = sorted(tvars(t) - {x})
    depth = _depth(t)
    lcm = 1
    for (al, be, de) in P:
        lcm = lcm * de // math.gcd(lcm, de)
    L = (m * lcm) ** depth
    if L ** len(others) > max_cases:
        return None, L ** len(others)
    n = 0
    for res in itertools.product(range(L), repeat=len(others)):
        n += 1
        env = {v: ({v: L, None: s}) for v, s in zip(others, res)}
        env[x] = {None: 0}
        val = _sym(t, env, P, m)
        if val is None:
            return None, n                                # a residue was not determined: the modulus is too small
        if any(c != 0 for c in val.values()):
            return False, n
    return True, n


def _depth(t):
    return 0 if isinstance(t, int) else 1 + max(_depth(t[0]), _depth(t[1]))


def _sym(u, env, P, m):
    if isinstance(u, int):
        return env[u]
    a = _sym(u[0], env, P, m)
    b = _sym(u[1], env, P, m)
    if a is None or b is None:
        return None
    nexp = {k: b.get(k, 0) - a.get(k, 0) for k in set(a) | set(b)}
    if any(c % m for k, c in nexp.items() if k is not None):
        return None
    al, be, de = P[nexp.get(None, 0) % m]
    out = {}
    for k in set(a) | set(nexp):
        num = al * nexp.get(k, 0) + (be if k is None else 0)
        if num % de:
            return None
        out[k] = a.get(k, 0) + num // de
    return out


def show_f(m, P):
    return "; ".join(f"n={r} mod {m}: ({al}n{be:+d})/{de}" if de != 1 else f"n={r} mod {m}: {al}n{be:+d}" for r, (al, be, de) in enumerate(P))


def is_affine(m, P):
    return len({(Fraction(al, de), Fraction(be, de)) for al, be, de in P}) == 1


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from protected.phase5.terms5 import parse_law
    law = parse_law(it["law"])
    c0 = time.time()
    found, tried, complete = search(law, _G["M"], _G["secs"])
    rec = {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect"), "tried": tried, "complete": complete, "models": []}
    for m, P in found:
        ok, cases = verify(law, m, P)
        rec["models"].append({"m": m, "pieces": [list(p) for p in P], "f": show_f(m, P), "affine": is_affine(m, P), "proved": ok, "cases": cases})
    rec["wall"] = round(time.time() - c0, 1)
    return rec


def _run(a, items):
    from p9 import pool9
    _G.update(M=a.m, secs=a.secs)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {r["id"] for r in rj(out) if "id" in r}
    todo = [it for it in items if it["id"] not in done]
    print(f"{len(items)} laws, {len(done)} done, {len(todo)} to do; modulus up to {a.m}", flush=True)
    fh = out.open("a")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"), "models": [], "tried": 0, "complete": False, **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.secs + 90, on_result=on_result, mem_gb=2.0)
    fh.close()
    cmd_table(a)


def cmd_dev(a):
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect, n in (("KNOWN_AUSTIN_10", None, 10), ("SATISFIABLE_ONLY", None, 38), ("NO_FINITE_MODEL", None, a.n), ("TRIVIAL", "none", a.n),
                            ("HAS_FINITE_MODEL", None, a.n)):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name, "expect": expect} for k, d in enumerate(ds["sets"][name])]
        random.Random(0).shuffle(rows)
        items += rows[:n]
    _run(a, items)


def cmd_run(a):
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    _run(a, laws)


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    by = collections.defaultdict(list)
    for r in rows:
        by[r.get("set") or "?"].append(r)
    for name, rs in sorted(by.items()):
        any_m = [r for r in rs if r["models"]]
        proved = [r for r in rs if any(mm["proved"] for mm in r["models"])]
        nonaff = [r for r in rs if any(mm["proved"] and not mm["affine"] for mm in r["models"])]
        print(f"  {name[:40]:40} laws {len(rs):4d} | a candidate passes the box {len(any_m):4d} | proved by cases {len(proved):4d} | "
              f"proved and not affine {len(nonaff):4d} | search complete {sum(1 for r in rs if r.get('complete')):4d}")
    al = [r for r in rows if r.get("expect") == "none"]
    if al:
        print(f"ALARM SET (a proved model of a law whose models are all trivial): {sum(1 for r in al if any(mm['proved'] for mm in r['models']))} of {len(al)}")


def cmd_one(a):
    from protected.phase5.terms5 import parse_law
    law = parse_law(a.law_text[0])
    found, tried, complete = search(law, a.m, a.secs)
    print("tried", tried, "complete", complete, "| candidates:", len(found))
    for m, P in found:
        print("  ", show_f(m, P), "| affine:", is_affine(m, P), "| proved:", verify(law, m, P))


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.pwz")
    ap.add_argument("cmd", choices=["dev", "run", "table", "one"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--out", default="runs9/pwz/dev.jsonl")
    ap.add_argument("--m", type=int, default=3)
    ap.add_argument("--secs", type=float, default=120.0)
    ap.add_argument("--n", type=int, default=40)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--wall", type=float, default=275.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
