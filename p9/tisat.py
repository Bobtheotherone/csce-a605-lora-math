"""p9.tisat: nontrivial FINITE models by SAT, in two structured families on a finite group G (written multiplicatively).

  ti    translation-invariant:   a * b = a . f(a^-1 b)         f : G -> G any function          (unknown: f)
        Left translations are automorphisms, so a law  x = t  holds iff it holds at x = 1.
  iso   group isotope shape:     a * b = phi(a) . psi(b)        phi, psi : G -> G any functions  (unknowns: phi, psi)
        Contains every linear model (phi, psi endomorphisms) and every quasigroup that is a principal isotope of G.

p9.timod enumerates all f for groups of order at most 8 (n^n candidates).  Here the unknown functions are Boolean
variables (one-hot), every product node of the law gets a one-hot value per assignment of its own variables, and a SAT
solver searches; orders of several dozen are in reach for three-variable laws (about 2 n^4 clauses for family ti).
A model found is a table; it is checked by p8.finmodel.check_table and check_table_slow (two independent checkers,
all assignments).  A law with a nontrivial finite model is not an Austin law.  UNSAT for a group says only that this
family on this group has no model.

Groups:  Zn, products "Z2xZ6", and metacyclic  "Zm:q:k"  = Z_m semidirect Z_q with action a -> k a (k^q = 1 mod m);
         the dihedral group of order 2m is "Zm:2:-1".
ALARM SETS: laws certified to have no nontrivial finite model must never get a model.

  python -m p9.tisat selftest
  python -m p9.tisat one "<law>" --groups Z5,Z7 [--family ti]
  python -m p9.tisat dev --out runs9/tisat/dev.jsonl
  python -m p9.tisat run --laws <file.json> --out <file.jsonl> --groups Z9,Z10,.. --secs 60
  python -m p9.tisat table --out <file.jsonl>
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.  Symbolic; no model weights.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import os
import sys
import threading
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.setrecursionlimit(10000)


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()] if p.exists() else []


# ------------------------------------------------------------------------------------------------------ groups
def group(name):
    """(n, MUL, INV) with identity 0."""
    if ":" in name:                                        # Zm:q:k  metacyclic
        m, q, k = name.split(":")
        m, q, k = int(m[1:]), int(q), int(k) % int(m[1:])
        if pow(k, q, m) != 1 % m:
            raise ValueError(f"{name}: k^q is not 1 mod m")
        els = [(a, b) for b in range(q) for a in range(m)]
        idx = {e: i for i, e in enumerate(els)}

        def mul(e1, e2):
            return ((e1[0] + pow(k, e1[1], m) * e2[0]) % m, (e1[1] + e2[1]) % q)
    else:
        mods = [int(part[1:]) for part in name.split("x")]
        els = list(itertools.product(*[range(mm) for mm in mods]))
        idx = {e: i for i, e in enumerate(els)}

        def mul(e1, e2):
            return tuple((u + v) % mm for u, v, mm in zip(e1, e2, mods))
    n = len(els)
    MUL = [[idx[mul(a, b)] for b in els] for a in els]
    assert all(MUL[0][i] == i == MUL[i][0] for i in range(n))
    INV = [next(j for j in range(n) if MUL[i][j] == 0) for i in range(n)]
    for a, b, c in itertools.islice(itertools.product(range(n), repeat=3), 4000):
        assert MUL[MUL[a][b]][c] == MUL[a][MUL[b][c]]
    return n, MUL, INV


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


# ---------------------------------------------------------------------------------------------------- encoding
class Enc:
    def __init__(self, n, max_clauses=40_000_000):
        self.n, self.nv, self.cnf, self.max_clauses = n, 0, [], max_clauses

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, c):
        self.cnf.append(c)
        if len(self.cnf) > self.max_clauses:
            raise MemoryError("too many clauses")

    def onehot(self, lits):
        self.add(list(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                self.add([-lits[i], -lits[j]])

    def fresh_vector(self):
        U = [self.new() for _ in range(self.n)]
        for i in range(self.n):                            # at most one (the value is functionally determined)
            for j in range(i + 1, self.n):
                self.add([-U[i], -U[j]])
        return U


def encode_ti(law, n, MUL, INV):
    """CNF for: exists f with  a*b = a.f(a^-1 b)  a model of the law.  Returns (Enc, F)."""
    x, t = law
    E = Enc(n)
    F = [[E.new() for _ in range(n)] for _ in range(n)]
    for h in range(n):
        E.onehot(F[h])
    vs_cache, memo = {}, {}

    def vs(u):
        k = id(u)
        if k not in vs_cache:
            vs_cache[k] = tuple(sorted(tvars(u)))
        return vs_cache[k]

    def val(u, env):
        if isinstance(u, int):
            return ("c", env[u])
        key = (id(u), tuple(env[v] for v in vs(u)))
        hit = memo.get(key)
        if hit is not None:
            return hit
        A, B = val(u[0], env), val(u[1], env)
        if A[0] == "c" and B[0] == "c":
            a, b = A[1], B[1]
            h = MUL[INV[a]][b]
            lits = [0] * n
            for v in range(n):
                lits[MUL[a][v]] = F[h][v]
            res = ("v", lits)
        else:
            U = E.fresh_vector()
            ra = [A[1]] if A[0] == "c" else range(n)
            rb = [B[1]] if B[0] == "c" else range(n)
            for a in ra:
                for b in rb:
                    pre = ([] if A[0] == "c" else [-A[1][a]]) + ([] if B[0] == "c" else [-B[1][b]])
                    h = MUL[INV[a]][b]
                    for v in range(n):
                        E.add(pre + [-F[h][v], U[MUL[a][v]]])
            res = ("v", U)
        memo[key] = res
        return res
    others = sorted(tvars(t) - {x})
    done = set()
    for vals in itertools.product(range(n), repeat=len(others)):
        env = dict(zip(others, vals))
        env[x] = 0
        if isinstance(t, int):
            if env[t] != 0:
                E.add([])
            continue
        A, B = val(t[0], env), val(t[1], env)
        key = (A[1] if A[0] == "c" else id(A[1]), B[1] if B[0] == "c" else id(B[1]), A[0], B[0])
        if key in done:
            continue
        done.add(key)
        ra = [A[1]] if A[0] == "c" else range(n)
        rb = [B[1]] if B[0] == "c" else range(n)
        for a in ra:                                       # a . f(a^-1 b) = 1   iff   f(a^-1 b) = a^-1
            for b in rb:
                pre = ([] if A[0] == "c" else [-A[1][a]]) + ([] if B[0] == "c" else [-B[1][b]])
                E.add(pre + [F[MUL[INV[a]][b]][INV[a]]])
    return E, F


def encode_iso(law, n, MUL, INV):
    """CNF for: exists phi, psi with  a*b = phi(a).psi(b)  a model of the law.  Returns (Enc, (PHI, PSI))."""
    x, t = law
    E = Enc(n)
    PHI = [[E.new() for _ in range(n)] for _ in range(n)]
    PSI = [[E.new() for _ in range(n)] for _ in range(n)]
    for h in range(n):
        E.onehot(PHI[h])
        E.onehot(PSI[h])
    E.add([PSI[0][0]])                                    # (phi, psi) and (phi.c, c^-1.psi) give the same magma: fix psi(1) = 1
    vs_cache, memo = {}, {}

    def vs(u):
        k = id(u)
        if k not in vs_cache:
            vs_cache[k] = tuple(sorted(tvars(u)))
        return vs_cache[k]

    def image(X, G_):
        """One-hot vector of g(X) for a function g given by G_[a][v], X a constant or a one-hot vector."""
        if X[0] == "c":
            return G_[X[1]]
        key = ("img", id(X[1]), id(G_))
        if key in memo:
            return memo[key]
        U = E.fresh_vector()
        for a in range(n):
            for v in range(n):
                E.add([-X[1][a], -G_[a][v], U[v]])
        memo[key] = U
        return U

    def val(u, env):
        if isinstance(u, int):
            return ("c", env[u])
        key = (id(u), tuple(env[v] for v in vs(u)))
        hit = memo.get(key)
        if hit is not None:
            return hit
        A, B = val(u[0], env), val(u[1], env)
        P, Q = image(A, PHI), image(B, PSI)
        U = E.fresh_vector()
        for p in range(n):
            for q in range(n):
                E.add([-P[p], -Q[q], U[MUL[p][q]]])
        res = ("v", U)
        memo[key] = res
        return res
    allv = sorted(tvars(t) | {x})
    for vals in itertools.product(range(n), repeat=len(allv)):
        env = dict(zip(allv, vals))
        if isinstance(t, int):
            if env[t] != env[x]:
                E.add([])
            continue
        A, B = val(t[0], env), val(t[1], env)
        P, Q = image(A, PHI), image(B, PSI)
        for p in range(n):                                 # phi(A).psi(B) = x   iff   psi(B) = phi(A)^-1 . x
            for q in range(n):
                if MUL[p][q] != env[x]:
                    E.add([-P[p], -Q[q]])
    return E, (PHI, PSI)


def solve(E, secs):
    """('sat', model set) | ('unsat', None) | ('unknown', None)"""
    from pysat.solvers import Glucose4
    s = Glucose4(bootstrap_with=E.cnf)
    timer = threading.Timer(secs, lambda: s.interrupt())
    timer.start()
    try:
        r = s.solve_limited(expect_interrupt=True)
        if r is True:
            return "sat", set(v for v in s.get_model() if v > 0)
        return ("unsat", None) if r is False else ("unknown", None)
    finally:
        timer.cancel()
        s.delete()


def search(law, gname, family="ti", secs=60.0):
    """{'status', 'table', ...} for one group."""
    n, MUL, INV = group(gname)
    t0 = time.time()
    try:
        E, X = (encode_ti if family == "ti" else encode_iso)(law, n, MUL, INV)
    except MemoryError:
        return {"group": gname, "n": n, "status": "too large"}
    enc = time.time() - t0
    st, model = solve(E, secs)
    out = {"group": gname, "n": n, "family": family, "status": st, "vars": E.nv, "clauses": len(E.cnf), "encode_s": round(enc, 1),
           "solve_s": round(time.time() - t0 - enc, 1)}
    if st == "sat":
        if family == "ti":
            f = [next(v for v in range(n) if X[h][v] in model) for h in range(n)]
            T = [[MUL[a][f[MUL[INV[a]][b]]] for b in range(n)] for a in range(n)]
            out["f"] = f
        else:
            phi = [next(v for v in range(n) if X[0][h][v] in model) for h in range(n)]
            psi = [next(v for v in range(n) if X[1][h][v] in model) for h in range(n)]
            T = [[MUL[phi[a]][psi[b]] for b in range(n)] for a in range(n)]
            out["phi"], out["psi"] = phi, psi
        out["table"] = T
    return out


def find(law, law_text, groups, family="ti", secs=60.0, total=None):
    from p8 import finmodel as FM
    tried = []
    t_end = time.time() + (total or 10 ** 9)
    for g in groups:
        if time.time() > t_end:
            break
        r = search(law, g, family, secs)
        tried.append({k: r[k] for k in ("group", "n", "status", "clauses", "solve_s") if k in r})
        if r["status"] == "sat":
            a = FM.check_table(r["table"], law)
            slow = int(FM.check_table_slow(r["table"], law))
            r.update(check_table_model=bool(a.get("model")), check_table_slow_violations=slow)
            return r, tried
    return None, tried


# ---------------------------------------------------------------------------------------------------- commands
_G = {}


def _task(it):
    from protected.phase5.terms5 import parse_law
    c0 = time.time()
    try:
        m, tried = find(parse_law(it["law"]), it["law"], _G["groups"], _G["family"], _G["secs"], _G["total"])
    except MemoryError:
        m, tried = None, [{"status": "memory"}]
    return {"id": it["id"], "law": it["law"], "set": it.get("set"), "expect": it.get("expect"), "family": _G["family"], "model": m,
            "tried": tried, "wall": round(time.time() - c0, 1)}


def _run(a, items, head):
    from p9 import pool9
    _G.update(groups=a.groups.split(","), family=a.family, secs=a.secs, total=a.total)
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    prev = rj(out)
    done = {r["id"] for r in prev if "id" in r}
    if not prev:
        with out.open("a") as fh:
            fh.write(json.dumps({"header": True, "time": now(), **head, "n": len(items), "groups": a.groups, "family": a.family, "secs": a.secs,
                                 "total": a.total, "sha256": hashlib.sha256((LAB / "p9/tisat.py").read_bytes()).hexdigest()}) + "\n")
    todo = [it for it in items if it["id"] not in done]
    print(f"{now()} {len(items)} laws, {len(done)} done, {len(todo)} to do; family {a.family}; groups {a.groups}", flush=True)
    fh = out.open("a")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"id": item["id"], "law": item["law"], "set": item.get("set"), "expect": item.get("expect"), "model": None, "tried": [], **res}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
    dn, k, st = pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=(a.total or a.secs * len(_G["groups"])) + 120,
                          on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    print(f"{now()} this call: {dn} laws, {k} killed, {'stopped at the wall limit' if st else 'complete'}", flush=True)
    cmd_table(a)


def cmd_dev(a):
    import random
    ds = json.loads((LAB / "runs8/swarm/A4/devsets.json").read_text())
    items = []
    for name, expect in (("HAS_FINITE_MODEL", None), ("NO_FINITE_MODEL", "none"), ("KNOWN_AUSTIN_10", "none"), ("TRIVIAL", "none")):
        rows = [{"id": f"{name}:{k}", "law": d["law"], "set": name, "expect": expect} for k, d in enumerate(ds["sets"][name])]
        random.Random(0).shuffle(rows)
        items += rows[:a.n]
    _run(a, items, {"dev": True})


def cmd_run(a):
    laws = json.loads((LAB / a.laws).read_text())
    laws = laws["laws"] if isinstance(laws, dict) else laws
    _run(a, laws, {"laws_file": a.laws})


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "id" in r]
    head = next((r for r in rj(LAB / a.out) if r.get("header")), {})
    print(f"file {a.out}: laws {len(rows)} of {head.get('n')}; family {head.get('family')}; killed or crashed {sum(1 for r in rows if r.get('killed') or r.get('crashed'))}")
    by = collections.defaultdict(list)
    for r in rows:
        by[r.get("set") or "?"].append(r)
    for name, rs in sorted(by.items()):
        ms = [r for r in rs if r["model"]]
        ok = [r for r in ms if r["model"]["check_table_model"] and r["model"]["check_table_slow_violations"] == 0]
        st = collections.Counter(t["status"] for r in rs for t in r["tried"])
        print(f"  {name[:44]:44} laws {len(rs):4d} | with a model {len(ms):4d} | both table checkers accept {len(ok):4d} | "
              f"groups {dict(sorted(collections.Counter(r['model']['group'] for r in ok).items()))} | solver answers {dict(st)}")
    al = [r for r in rows if r.get("expect") == "none"]
    if al:
        print(f"ALARM SET (a model where none can exist): {sum(1 for r in al if r['model'])} of {len(al)}")


def cmd_one(a):
    from protected.phase5.terms5 import parse_law
    m, tried = find(parse_law(a.law_text[0]), a.law_text[0], a.groups.split(","), a.family, a.secs)
    print(json.dumps({"tried": tried, "model": {k: v for k, v in (m or {}).items() if k != "table"} or None}))


def cmd_selftest(a):
    from protected.phase5.terms5 import parse_law
    from p9 import timod
    ok = True
    n, MUL, INV = group("Z5:4:2")                          # the Frobenius group of order 20
    ok &= n == 20 and any(MUL[a][b] != MUL[b][a] for a in range(n) for b in range(n))
    n, MUL, INV = group("Z7:2:-1")                         # dihedral of order 14
    ok &= n == 14
    # agreement with the exhaustive search of p9.timod on small groups, random laws
    import random
    rng = random.Random(3)

    def rterm(k, vs_):
        if k == 0:
            return rng.choice(vs_)
        i = rng.randint(0, k - 1)
        return (rterm(i, vs_), rterm(k - 1 - i, vs_))
    agree = with_model = 0
    for _ in range(40):
        law = (0, rterm(rng.randint(2, 4), [0, 0, 1, 1, 2]))
        for g in ("Z3", "Z4", "Z2xZ2", "Z5"):
            ex = bool(timod.search(law, g, limit=1)[0])
            r = search(law, g, "ti", 20.0)
            agree += (r["status"] == "sat") == ex
            with_model += ex
            if r["status"] == "sat":
                from p8 import finmodel as FM
                ok &= FM.check_table_slow(r["table"], law) == 0
    ok &= agree == 160
    print("selftest", "PASSED" if ok else "FAILED", "| agreement with exhaustive search:", agree, "of 160 | cases with a model:", with_model)
    # the isotope family contains the translation-invariant linear ones: x = y*x has psi = id, phi constant 1
    r = search(parse_law("x = y*x"), "Z3", "iso", 10.0)
    print("iso family on x = y*x over Z3:", r["status"])
    return ok


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.tisat")
    ap.add_argument("cmd", choices=["dev", "run", "table", "one", "selftest"])
    ap.add_argument("law_text", nargs="*")
    ap.add_argument("--laws", default="")
    ap.add_argument("--out", default="runs9/tisat/dev.jsonl")
    ap.add_argument("--groups", default="Z2,Z3,Z4,Z2xZ2,Z5,Z6,Z7,Z8,Z2xZ4,Z2xZ2xZ2,Z9,Z3xZ3,Z10,Z11")
    ap.add_argument("--family", default="ti")
    ap.add_argument("--secs", type=float, default=30.0)
    ap.add_argument("--total", type=float, default=None)
    ap.add_argument("--n", type=int, default=60)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--wall", type=float, default=275.0)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=4.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
