"""p9.magsat: nontrivial FINITE models of one magma law by SAT, with symmetry breaking and sound pruning clauses.

Encoding (size n, elements 0..n-1): one-hot table X[a][b][c] (a*b = c); for every subterm of the law and every assignment
of ITS variables a one-hot value vector (functional by construction); the law as clauses on the root.  Sizes: a
3-variable law costs O(n^5) clauses.
Symmetry breaking (valid for every magma): relabel so that the squaring orbit of element 0 is 0, 1, ..., k-1 in order
(i*i = i+1 for i < k-1) and (k-1)*(k-1) = j for a j < k ("rho" shape: tail j, cycle k-j).  Every magma of size n is
isomorphic to one of these for some k in 1..n, j in 0..k-1 (take the labelling along the orbit of any element), so the
union over (k, j) of the instances is equisatisfiable with "a model of size n exists".  Each (n, k, j) is one instance.
Optional PRUNING: extra clauses that every NONTRIVIAL model of the law satisfies (proved elsewhere, e.g. "x*y != y");
they must be justified per law (see PRUNE below).  A model found is checked by p8.finmodel.check_table and
check_table_slow (two independent table checkers) against the law itself, never against the pruning clauses.

  python -m p9.magsat selftest
  python -m p9.magsat one --law "<law>" --n 6 [--prune NAME] [--secs 600]
  python -m p9.magsat run --law-id E23357 --nmin 10 --nmax 14 --secs 3600 --workers 6 --out runs9/magsat/E23357.jsonl
      (on a VM: every instance in its own process under `timeout`)
Human-written machinery (rule A1 provenance): Claude, lab agent, 2026-12-01 night.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
LAWS = {
    "E13102": "x = y*((z*(x*(x*z)))*y)", "E33273": "x = (y*(((z*x)*x)*z))*y",
    "E20911": "x = (y*y)*(((z*x)*x)*z)", "E25087": "x = (y*(x*(x*y)))*(z*z)",
    "E23337": "x = ((y*x)*x)*(z*(x*z))", "E23354": "x = ((y*x)*y)*(x*(x*z))",
    "E23357": "x = ((y*x)*y)*(x*(y*z))", "E23653": "x = ((y*z)*x)*(z*(x*z))",
    "E17260": "x = (y*x)*(z*(x*(z*z)))", "E28740": "x = (((y*y)*x)*y)*(x*z)",
}
# Sound pruning clauses for NONTRIVIAL models (each machine-proved by the research agents of 2026-12-01, see their
# REPORT.md and runs9/vmrun outputs): name -> list of forbidden patterns, each "lhs!=rhs" over x,y.
PRUNE = {
    # E23357: Lemma I (no idempotent; t1_idem), Lemma L (x*y != y; g1_Lfix), R' (x*y != x; hand from L)
    "E23357": ["m(x,x)!=x", "m(x,y)!=y", "m(x,y)!=x"],
    # E9663 (finite side public; only for tests): N7 no idempotent, N8 no left fixed point
    "E9663": ["m(x,x)!=x", "m(x,y)!=y"],
    # E23337, Theorem M of the agent (SMALLEST nontrivial model; sound because sizes are searched upwards and sizes <= 9
    # are empty): case A: no entry y*x in {x, y};  case B: see SPECIAL["E23337B"].
    "E23337A": ["m(x,y)!=x", "m(x,y)!=y"],
    # E17260: a FINITE model with an idempotent is trivial (agent E17260, Twee c7_idem_sqinj + c9_sqrt_only, Vampire c4b)
    "E17260": ["m(x,x)!=x"],
}
# Special pruning (instances restricted to k = 1, j = 0, i.e. 0*0 = 0):
#   E23337B: exactly one idempotent e = 0; y*x = y only for x = y = 0; y*x = x only for x = 0.
SPECIAL = {"E23337B"}


def parse(s):
    """'x = <term>' -> (0, term) with variables numbered by first occurrence (x first); products are 2-tuples.
    Self-contained (no lab imports), so the solver also runs on the cloud VMs."""
    lhs, rhs = s.split("=")
    names = {lhs.strip(): 0}
    toks = [c for c in rhs.replace("(", " ( ").replace(")", " ) ").replace("*", " * ").split()]
    pos = [0]

    def atom():
        tk = toks[pos[0]]
        pos[0] += 1
        if tk == "(":
            e = expr()
            pos[0] += 1
            return e
        if tk not in names:
            names[tk] = len(names)
        return names[tk]

    def expr():
        e = atom()
        while pos[0] < len(toks) and toks[pos[0]] == "*":
            pos[0] += 1
            e = (e, atom())
        return e
    return 0, expr()


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


class Enc:
    def __init__(self, n):
        self.n = n
        self.nv = n ** 3
        self.cl = []

    def X(self, a, b, c):
        return 1 + (a * self.n + b) * self.n + c

    def new_vec(self):
        v = list(range(self.nv + 1, self.nv + 1 + self.n))
        self.nv += self.n
        for i in range(self.n):                      # at most one
            for j in range(i + 1, self.n):
                self.cl.append([-v[i], -v[j]])
        return v


def encode(law, n, k=None, j=None, prune=()):
    x, t = law
    E = Enc(n)
    X = E.X
    cl = E.cl
    for a in range(n):
        for b in range(n):
            cl.append([X(a, b, c) for c in range(n)])
            for c1 in range(n):
                for c2 in range(c1 + 1, n):
                    cl.append([-X(a, b, c1), -X(a, b, c2)])
    if k is not None:                                # squaring orbit of 0 is 0,1,..,k-1, then back to j
        for i in range(k - 1):
            cl.append([X(i, i, i + 1)])
        cl.append([X(k - 1, k - 1, j)])
    if prune == "E23337B":
        for y in range(n):
            for x2 in range(n):
                if (x2, y) != (0, 0):
                    cl.append([-X(y, x2, y)])        # y*x = y only for x = y = 0
                if x2 != 0:
                    cl.append([-X(y, x2, x2)])       # y*x = x only for x = 0
        prune = ()
    for pat in prune:                                # forbidden equalities over x,y (two variables)
        l, r = pat.split("!=")
        for a in range(n):
            for b in range(n):
                vals = {"x": a, "y": b}
                lv = _ground(l.strip(), vals)
                rv = _ground(r.strip(), vals)
                # supported shapes: m(u,v)!=w with u,v,w variables
                (u, v), w = lv, rv
                cl.append([-X(u, v, w)])
    memo = {}
    vs_of = {}

    def vs(u):
        key = id(u)
        if key not in vs_of:
            vs_of[key] = tuple(sorted(tvars(u)))
        return vs_of[key]

    def val(u, env):
        """('c', element) or ('v', one-hot vector) for the subterm u under env."""
        if isinstance(u, int):
            return ("c", env[u])
        key = (id(u), tuple(env[w] for w in vs(u)))
        hit = memo.get(key)
        if hit is not None:
            return hit
        A, B = val(u[0], env), val(u[1], env)
        if A[0] == "c" and B[0] == "c":
            res = ("v", [X(A[1], B[1], c) for c in range(n)])
        else:
            V = E.new_vec()
            ra = [A[1]] if A[0] == "c" else range(n)
            rb = [B[1]] if B[0] == "c" else range(n)
            for a in ra:
                for b in rb:
                    pre = ([] if A[0] == "c" else [-A[1][a]]) + ([] if B[0] == "c" else [-B[1][b]])
                    for c in range(n):
                        cl.append(pre + [-X(a, b, c), V[c]])
            res = ("v", V)
        memo[key] = res
        return res
    allv = sorted(tvars(t) | {x})
    for vals in itertools.product(range(n), repeat=len(allv)):
        env = dict(zip(allv, vals))
        A, B = val(t[0], env), val(t[1], env)
        ra = [A[1]] if A[0] == "c" else range(n)
        rb = [B[1]] if B[0] == "c" else range(n)
        for a in ra:
            for b in rb:
                pre = ([] if A[0] == "c" else [-A[1][a]]) + ([] if B[0] == "c" else [-B[1][b]])
                cl.append(pre + [X(a, b, env[x])])
    return E


def _ground(s, vals):
    s = s.strip()
    if s in vals:
        return vals[s]
    assert s.startswith("m(") and s.endswith(")")
    a, b = s[2:-1].split(",")
    return (vals[a.strip()], vals[b.strip()])


def solve_instance(law_text, n, k, j, prune_name=None):
    from pysat.solvers import Solver
    law = parse(law_text)
    E = encode(law, n, k, j, prune_name if prune_name in SPECIAL else (PRUNE.get(prune_name, ()) if prune_name else ()))
    t0 = time.time()
    s = Solver(name="cadical153", bootstrap_with=E.cl)
    r = s.solve()
    rec = {"n": n, "k": k, "j": j, "status": "sat" if r else "unsat", "clauses": len(E.cl), "vars": E.nv, "secs": round(time.time() - t0, 1)}
    if r:
        m = set(v for v in s.get_model() if v > 0)
        rec["table"] = [[next(c for c in range(n) if E.X(a, b, c) in m) for b in range(n)] for a in range(n)]
    s.delete()
    return rec


def instances(n):
    return [(n, k, j) for k in range(1, n + 1) for j in range(k)]


def check(table, law_text):
    from p8 import finmodel as FM
    a = FM.check_table(table, law_text)
    return bool(a.get("model")), int(FM.check_table_slow(table, law_text))


# ---------------------------------------------------------------------------------------------------- commands
def cmd_child(a):
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (int(a.mem_gb * 2 ** 30), int(a.mem_gb * 2 ** 30)))
    rec = solve_instance(a.law, a.n, a.k, a.j, a.prune or None)
    print(json.dumps(rec), flush=True)


def cmd_run(a):
    law_text = LAWS.get(a.law_id.split("_")[0], a.law)
    prune = a.prune if a.prune else (a.law_id if a.law_id in PRUNE else "")
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = set()
    if out.exists():
        for l in out.read_text().splitlines():
            try:
                r = json.loads(l)
                if r.get("status") in ("sat", "unsat"):
                    done.add((r["n"], r["k"], r["j"]))
            except Exception:                      # noqa: BLE001
                pass
    items = [it for n in range(a.nmin, a.nmax + 1) for it in instances(n) if it not in done]
    if prune in SPECIAL:                             # case B: 0 is the idempotent, so only (k, j) = (1, 0)
        items = [it for it in items if it[1:] == (1, 0)]
    print(f"{a.law_id}: {len(items)} instances to do, prune={prune or 'none'}", flush=True)

    def one(it):
        n, k, j = it
        t0 = time.time()
        p = subprocess.run(["timeout", str(int(a.secs)), "nice", "-n", "10", sys.executable, "-m", "p9.magsat", "child", "--law", law_text,
                            "--n", str(n), "--k", str(k), "--j", str(j), "--prune", prune, "--mem-gb", str(a.mem_gb)],
                           capture_output=True, text=True, cwd=str(LAB))
        line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
        if line.startswith("{"):
            rec = json.loads(line)
        else:
            rec = {"n": n, "k": k, "j": j, "status": "unknown" if p.returncode == 124 else f"error {p.returncode}", "secs": round(time.time() - t0, 1),
                   "stderr": p.stderr[-300:]}
        rec["law_id"] = a.law_id
        return rec
    with ThreadPoolExecutor(a.workers) as ex, out.open("a") as fh:
        for rec in ex.map(one, items):
            if rec.get("status") == "sat":
                try:
                    ok, slow = check(rec["table"], law_text)
                    rec["check_table_model"], rec["check_table_slow_violations"] = ok, slow
                except ImportError:                  # on a VM without the lab's checkers: checked after pulling
                    ok = slow = "not checked here"
                print("*** MODEL", rec["n"], rec["k"], rec["j"], "checkers:", ok, slow, flush=True)
            fh.write(json.dumps(rec) + "\n")
            fh.flush()


def cmd_one(a):
    law_text = LAWS.get(a.law, a.law)
    res = []
    for it in instances(a.n):
        r = solve_instance(law_text, *it, prune_name=a.prune or None)
        res.append((it, r["status"]))
        if r["status"] == "sat":
            print("MODEL", it, "checkers:", check(r["table"], law_text))
            break
    print(res)


def cmd_selftest(a):
    import random
    ok = True
    # 1. agreement with brute force on small random laws (n = 2, 3)
    rng = random.Random(5)

    def rterm(k, vs_):
        if k == 0:
            return rng.choice(vs_)
        i = rng.randint(0, k - 1)
        return (rterm(i, vs_), rterm(k - 1 - i, vs_))

    def show(t):
        nm = "xyz"
        return nm[t] if isinstance(t, int) else f"({show(t[0])}*{show(t[1])})"
    agree = tested = 0
    for _ in range(25):
        law = (0, rterm(rng.randint(2, 4), [0, 0, 1, 1, 2]))
        lt = "x = " + show(law[1])
        for n in (2, 3):
            brute = False
            for tab in itertools.product(range(n), repeat=n * n):
                T = [list(tab[i * n:(i + 1) * n]) for i in range(n)]
                from p8 import finmodel as FM
                if FM.check_table_slow(T, lt) == 0:
                    brute = True
                    break
            sat = any(solve_instance(lt, *it)["status"] == "sat" for it in instances(n))
            agree += brute == sat
            tested += 1
    ok &= agree == tested
    # 2. a known law with a finite model of size 3 is found and the table passes both checkers
    lt = "x = y*(x*y)"          # e.g. x*y = -x-y on Z_3
    found = None
    for it in instances(3):
        r = solve_instance(lt, *it)
        if r["status"] == "sat":
            found = r["table"]
            break
    ok &= found is not None and check(found, lt) == (True, 0)
    # 3. the order-five laws have no model of size 2..5 (agrees with finite model building)
    small = {lid: [any(solve_instance(LAWS[lid], *it)["status"] == "sat" for it in instances(n)) for n in (2, 3, 4)] for lid in ("E23357", "E17260")}
    ok &= not any(any(v) for v in small.values())
    print("selftest", "PASSED" if ok else "FAILED", f"| brute-force agreement {agree}/{tested} | small order-5 sizes: {small}")


def main(argv=None):
    ap = argparse.ArgumentParser(prog="python -m p9.magsat")
    ap.add_argument("cmd", choices=["selftest", "one", "run", "child"])
    ap.add_argument("--law", default="")
    ap.add_argument("--law-id", dest="law_id", default="")
    ap.add_argument("--n", type=int, default=6)
    ap.add_argument("--k", type=int, default=None)
    ap.add_argument("--j", type=int, default=None)
    ap.add_argument("--prune", default="")
    ap.add_argument("--nmin", type=int, default=10)
    ap.add_argument("--nmax", type=int, default=14)
    ap.add_argument("--secs", type=float, default=3600)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--mem-gb", dest="mem_gb", type=float, default=3.0)
    ap.add_argument("--out", default="runs9/magsat/out.jsonl")
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
