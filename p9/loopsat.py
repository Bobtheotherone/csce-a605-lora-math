"""p9.loopsat: finite models of E20911 (x = (y*y)*(((z*x)*x)*z)) through its LOOP form, by SAT.

Reduction (Claude, 2026-12-01; runs9/night/CONTEXT.md): every finite model of E20911 is a quasigroup with a unique square
e, and x∘y := x*(e\\y) is a loop with identity e satisfying
    (★)  ((z∘u)∘u)∘ρ(z) = λ(λ(u))           ρ = right inverse, λ = left inverse, ρ = λ⁻¹
Conversely every loop with (★) gives a model of E20911 by x*y := x∘ρ(y).  Consequences used here (each derived from ★):
    u∘u = λ²(u)                     (★ at z = e)
    λ³(u)∘u = λ(u)                  (★ at z = λ(u²): ((z∘u)∘u)∘u² = u² ⇒ (z∘u)∘u = e ⇒ z∘u = λ(u))
    λ fixes only e and has no cycle of length 2 or 3 (otherwise u∘u = u, or λ(u) = λ²(u)), and none of length 4:
    row v holds λ²(v) on the diagonal and λ⁻²(v) at column λ⁻³(v) (from λ³(u)∘u = λ(u) with u = λ⁻³(v)), and these
    coincide exactly when λ⁴(v) = v.  So every non-identity cycle of λ has length at least 5.
Relabelling the elements conjugates λ, so WITHOUT LOSS OF GENERALITY λ is the canonical permutation of its cycle type
(cycles (1..k1)(k1+1..), all lengths ≥ 5, on the elements 1..n-1; 0 = e).  With λ fixed, ρ and the squares are known,
and (★) is the clause set   z∘u = a ∧ a∘u = w  ⇒  w∘ρ(z) = λ²(u)   (n⁴ clauses), plus a Latin square with 4 fixed
cells per column.  A model found is decoded to the magma x*y = x∘ρ(y) and checked against E20911 by the lab's two
independent table checkers (p8.finmodel.check_table, check_table_slow).

  python -m p9.loopsat selftest
  python -m p9.loopsat one --n 13 --cycles 4,4,4 [--secs 300]
  python -m p9.loopsat run --nmin 11 --nmax 24 --secs 600 --out runs9/loopsat/e20911.jsonl [--workers 6]
  python -m p9.loopsat table --out runs9/loopsat/e20911.jsonl
Human-written machinery; the reduction is the agent's own mathematics (provenance: Claude, 2026-12-01).
"""
from __future__ import annotations

import argparse
import collections
import itertools
import json
import os
import sys
import threading
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
LAW = "x = (y*y)*(((z*x)*x)*z)"


def partitions(m, least=5):
    """Partitions of m into parts >= least, parts in non-increasing order."""
    def rec(m, maxp):
        if m == 0:
            yield ()
            return
        for p in range(min(m, maxp), least - 1, -1):
            for rest in rec(m - p, p):
                yield (p,) + rest
    return list(rec(m, m))


def canonical_lambda(n, cycles):
    lam = list(range(n))
    start = 1
    for k in cycles:
        idx = list(range(start, start + k))
        for i, a in enumerate(idx):
            lam[a] = idx[(i + 1) % k]
        start += k
    assert start == n, (n, cycles)
    return lam


class CNF:
    def __init__(self, n):
        self.n = n
        self.clauses = []
        self.nv = n * n * n

    def X(self, a, b, c):
        return 1 + (a * self.n + b) * self.n + c


def encode(n, lam, star=True):
    """CNF for a loop of order n with left-inverse map lam and (★).  Returns (cnf, fixed cells)."""
    C = CNF(n)
    X = C.X
    rho = [0] * n
    for u in range(n):
        rho[lam[u]] = u
    sq = [lam[lam[u]] for u in range(n)]
    fixed = {}

    def fix(a, b, c):
        if (a, b) in fixed and fixed[(a, b)] != c:
            raise ValueError(f"conflicting fixed cells at {(a, b)}")
        fixed[(a, b)] = c
    for b in range(n):
        fix(0, b, b)
    for a in range(n):
        fix(a, 0, a)
    for u in range(1, n):
        fix(u, u, sq[u])                    # u∘u = λ²(u)
        fix(lam[u], u, 0)                   # λ(u)∘u = e
        fix(lam[lam[lam[u]]], u, lam[u])     # λ³(u)∘u = λ(u)
    cl = C.clauses
    # Latin square: every cell exactly one value; every row and every column contains every value once
    for a in range(n):
        for b in range(n):
            cl.append([X(a, b, c) for c in range(n)])
            for c1 in range(n):
                for c2 in range(c1 + 1, n):
                    cl.append([-X(a, b, c1), -X(a, b, c2)])
    for a in range(n):
        for c in range(n):
            cl.append([X(a, b, c) for b in range(n)])
            for b1 in range(n):
                for b2 in range(b1 + 1, n):
                    cl.append([-X(a, b1, c), -X(a, b2, c)])
    for b in range(n):
        for c in range(n):
            cl.append([X(a, b, c) for a in range(n)])
            for a1 in range(n):
                for a2 in range(a1 + 1, n):
                    cl.append([-X(a1, b, c), -X(a2, b, c)])
    for (a, b), c in fixed.items():
        cl.append([X(a, b, c)])
    if star:                                # z∘u = a ∧ a∘u = w ⇒ w∘ρ(z) = λ²(u)
        for z in range(n):
            rz = rho[z]
            for u in range(n):
                s = sq[u]
                for a in range(n):
                    xa = -X(z, u, a)
                    for w in range(n):
                        cl.append([xa, -X(a, u, w), X(w, rz, s)])
    return C, fixed


def solve(C, secs, solver_name="cadical153"):
    from pysat.solvers import Solver
    s = Solver(name=solver_name, bootstrap_with=C.clauses)
    timer = threading.Timer(secs, lambda: s.interrupt())
    timer.start()
    try:
        r = s.solve_limited(expect_interrupt=True)
        if r is True:
            model = set(v for v in s.get_model() if v > 0)
            return "sat", model
        return ("unsat", None) if r is False else ("unknown", None)
    finally:
        timer.cancel()
        s.delete()


def decode(C, model):
    n = C.n
    T = [[None] * n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            vals = [c for c in range(n) if C.X(a, b, c) in model]
            assert len(vals) == 1
            T[a][b] = vals[0]
    return T


def magma_of_loop(T):
    """x*y = x∘ρ(y)."""
    n = len(T)
    rho = [next(r for r in range(n) if T[u][r] == 0) for u in range(n)]
    return [[T[x][rho[y]] for y in range(n)] for x in range(n)]


def check_loop_star(T):
    """Independent direct check of (★) on a loop table (plain Python)."""
    n = len(T)
    rho = [next(r for r in range(n) if T[u][r] == 0) for u in range(n)]
    lam = [next(l for l in range(n) if T[l][u] == 0) for u in range(n)]
    bad = 0
    for z in range(n):
        for u in range(n):
            if T[T[T[z][u]][u]][rho[z]] != lam[lam[u]]:
                bad += 1
    return bad


def one(n, cycles, secs):
    from p8 import finmodel as FM
    lam = canonical_lambda(n, cycles)
    t0 = time.time()
    C, fixed = encode(n, lam)
    enc = time.time() - t0
    st, model = solve(C, secs)
    rec = {"n": n, "cycles": list(cycles), "status": st, "clauses": len(C.clauses), "encode_s": round(enc, 1),
           "solve_s": round(time.time() - t0 - enc, 1)}
    if st == "sat":
        T = decode(C, model)
        M = magma_of_loop(T)
        a = FM.check_table(M, LAW)
        rec.update(loop=T, magma=M, star_violations=check_loop_star(T), check_table_model=bool(a.get("model")),
                   check_table_violations=int(a.get("violations", -1)), check_table_slow_violations=int(FM.check_table_slow(M, LAW)))
    return rec


# ------------------------------------------------------------------------------------------------- commands
def rj(p):
    p = Path(p)
    return [json.loads(l) for l in p.read_text().splitlines() if l.strip()] if p.exists() else []


_G = {}


def _task(it):
    try:
        return one(it["n"], tuple(it["cycles"]), _G["secs"])
    except MemoryError:
        return {"n": it["n"], "cycles": it["cycles"], "status": "memory"}


def cmd_run(a):
    from p9 import pool9
    items = [{"id": f"{n}:{','.join(map(str, p))}", "n": n, "cycles": list(p)} for n in range(a.nmin, a.nmax + 1) for p in partitions(n - 1)]
    out = LAB / a.out
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {f"{r['n']}:{','.join(map(str, r['cycles']))}" for r in rj(out) if "n" in r}
    todo = [it for it in items if it["id"] not in done]
    print(f"{len(items)} (order, cycle type) instances, {len(done)} done, {len(todo)} to do; {a.secs} s each", flush=True)
    _G["secs"] = a.secs
    fh = out.open("a")

    def on_result(item, res):
        if res.get("killed") or res.get("crashed"):
            res = {"n": item["n"], "cycles": item["cycles"], "status": "killed" if res.get("killed") else "crashed", "info": str(res)[:200]}
        fh.write(json.dumps(res) + "\n")
        fh.flush()
        if res.get("status") == "sat":
            print("*** MODEL FOUND", res["n"], res["cycles"], "checkers:", res.get("check_table_model"), res.get("check_table_slow_violations"), flush=True)
    pool9.run(_task, todo, workers=a.workers, wall=a.wall, per_task=a.secs + 120, on_result=on_result, mem_gb=a.mem_gb)
    fh.close()
    cmd_table(a)


def cmd_table(a):
    rows = [r for r in rj(LAB / a.out) if "n" in r]
    by = collections.defaultdict(collections.Counter)
    for r in rows:
        by[r["n"]][r["status"]] += 1
    for n in sorted(by):
        print(f"  order {n:3d}: " + ", ".join(f"{k} {v}" for k, v in sorted(by[n].items())) + f"   (cycle types {len(partitions(n - 1))})")
    sats = [r for r in rows if r["status"] == "sat"]
    print(f"models found: {len(sats)}" + "".join(f"\n   order {r['n']} cycles {r['cycles']}: star violations {r['star_violations']}, check_table {r['check_table_model']}, slow violations {r['check_table_slow_violations']}" for r in sats))


def cmd_one(a):
    r = one(a.n, tuple(int(c) for c in a.cycles.split(",")), a.secs)
    print(json.dumps({k: v for k, v in r.items() if k not in ("loop", "magma")}))


def cmd_selftest(a):
    from p8 import finmodel as FM
    ok = True
    # 1. partitions and canonical λ
    ok &= partitions(10) == [(10,), (5, 5)] and partitions(10, 4) == [(10,), (6, 4), (5, 5)]
    lam = canonical_lambda(11, (6, 4))
    ok &= lam[0] == 0 and sorted(lam) == list(range(11)) and all(lam[u] != u for u in range(1, 11))
    # 2. the Latin part alone (no ★) is satisfiable and decodes to a loop with the fixed cells
    n = 11
    lam = canonical_lambda(n, (10,))
    C, fixed = encode(n, lam, star=False)
    st, model = solve(C, 60)
    ok &= st == "sat"
    if st == "sat":
        T = decode(C, model)
        latin = all(sorted(row) == list(range(n)) for row in T) and all(sorted(T[a][b] for a in range(n)) == list(range(n)) for b in range(n))
        ok &= latin and all(T[a][b] == c for (a, b), c in fixed.items())
        # the decoded loop's left inverse is the fixed λ
        lam2 = [next(l for l in range(n) if T[l][u] == 0) for u in range(n)]
        ok &= lam2 == lam
    # 3. direct check function agrees with the law checker on a loop built by hand from Z_n (a group, so ★ must FAIL)
    n = 5
    Z = [[(a + b) % n for b in range(n)] for a in range(n)]
    ok &= check_loop_star(Z) > 0
    M = magma_of_loop(Z)
    ok &= not FM.check_table(M, LAW).get("model")
    # 4. small orders: no model (agrees with finite model building, which found none up to size 10)
    small = []
    for n in range(6, 11):
        for p in partitions(n - 1):
            r = one(n, p, 60)
            small.append((n, p, r["status"]))
    ok &= all(s == "unsat" for _, _, s in small)
    print("selftest", "PASSED" if ok else "FAILED", "| orders 6-10:", small)
    return ok


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.loopsat")
    ap.add_argument("cmd", choices=["selftest", "one", "run", "table"])
    ap.add_argument("--n", type=int, default=13)
    ap.add_argument("--cycles", default="4,4,4")
    ap.add_argument("--nmin", type=int, default=11)
    ap.add_argument("--nmax", type=int, default=24)
    ap.add_argument("--secs", type=float, default=600)
    ap.add_argument("--out", default="runs9/loopsat/e20911.jsonl")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--wall", type=float, default=280)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.0)
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
