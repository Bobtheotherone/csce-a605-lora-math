"""p9.tisat2 (2026-12-03 04:1x): finite TRANSLATION-INVARIANT models  a*b = a + f(b - a)  on Z/N (f ANY function) for the
two laws of the finite-side list for which this family is not empty by necessity: E23337 and E23357 (see p9.tipa.FUTILE
for E17260 and E20911).  p9.tisat (P114, 2026-12-01, Glucose, 60 s per group) decided these laws only up to N = 22
(E23357: 23); N = 23, 24 and 33..36 were 'unknown' and 25..32 were never reached.

Changes against p9.tisat (same CNF from p9.tisat.encode_ti, re-used verbatim):
  (1) symmetry breaking by the automorphisms x -> u x (u a unit): the magma with f is isomorphic to the one with
      f_u(t) = u^-1 f(u t), and f_u(0) = u^-1 f(0); so WLOG f(0) = gcd(f(0), N), a divisor d of N with d < N (f(0) != 0:
      an idempotent forces triviality for E23357 (Lemma I) and makes EVERY element idempotent in a TI magma, which E23337
      forbids (at most one idempotent, Vampire, law alone));
  (2) law lemmas as unit clauses: x*y != x and x*y != y, i.e. f(t) != 0, f(t) != t (E23357: Lemmas I, L, Twee proofs;
      E23337 since 05:3x: Theorem F plus "no idempotent in a TI model", see build());
  (3) CaDiCaL, cube-and-conquer: cubes f(0) = d, split on f(1) when a cube is OPEN after `secs`; one incremental solver
      per (worker, N) so learned clauses are kept across cubes.
A SAT answer is decoded, checked on the full table (all N^3 triples) by an independent evaluator, and reported as a
CANDIDATE only (rules A2/A7: then tools.tt_check, then Lean).
Human-written machinery (rule A1): Claude, lab agent.  No model weights."""
import json
import math
import sys
import time

from p9 import tisat as T1
from protected.phase5.terms5 import parse_law

LAWS = {"E23337": "x = ((y*x)*x)*(z*(x*z))", "E23357": "x = ((y*x)*y)*(x*(y*z))",
        "CTRL": "x = y*(y*x)", "E9663": "x = y*((z*y)*(x*(x*y)))"}


def build(law_key, N):
    law = parse_law(LAWS[law_key])
    n, MUL, INV = T1.group(f"Z{N}")
    E, F = T1.encode_ti(law, n, MUL, INV)
    if law_key in ("E23357", "E23337"):
        # E23357: Lemmas I, L (Twee). E23337 (added 05:3x): Theorem F (Vampire, law alone, every model): at most one
        # idempotent; y*x = y <=> x = y = e; y*x = x => x = e. In a TI magma f(0) = 0 would make EVERY element
        # idempotent, so there is none; hence y*x != y and y*x != x for all x, y, i.e. f(t) != 0 and f(t) != t.
        for t in range(N):
            E.add([-F[t][0]])
            E.add([-F[t][t]])
    if law_key in ("E23337", "E23357", "E9663"):
        E.add([-F[0][0]])
    return E, F, law


def full_check(law_text, f, N):
    x, t = parse_law(law_text)
    tab = [[(a + f[(b - a) % N]) % N for b in range(N)] for a in range(N)]
    def ev(u, env):
        if isinstance(u, int):
            return env[u]
        return tab[ev(u[0], env)][ev(u[1], env)]
    vs = sorted(T1.tvars(t) | {x})
    import itertools
    for vals in itertools.product(range(N), repeat=len(vs)):
        env = dict(zip(vs, vals))
        if ev(t, env) != env[x]:
            return False
    return True


def divisors(N):
    return [d for d in range(1, N) if N % d == 0]


def run_N(law_key, N, secs, out, split_secs=None, log=print):
    from pysat.solvers import Solver
    t0 = time.time()
    E, F, law = build(law_key, N)
    S = Solver(name="cadical195", bootstrap_with=E.cnf)
    enc = time.time() - t0
    res = {"law": law_key, "N": N, "clauses": len(E.cnf), "encode_s": round(enc, 1), "cubes": {}}

    def solve(assum, lim):
        t1 = time.time()
        r = None
        while True:
            S.conf_budget(20000)
            r = S.solve_limited(assumptions=assum)
            if r is not None or time.time() - t1 > lim:
                break
        return r, round(time.time() - t1, 1)
    status = "UNSAT"
    for d in divisors(N):
        r, dt = solve([F[0][d]], secs)
        if r is None and split_secs:
            sub = {"UNSAT": 0, "OPEN": 0}
            for v in range(N):
                r2, dt2 = solve([F[0][d], F[1][v]], split_secs)
                if r2 is True:
                    r = True
                    break
                sub["UNSAT" if r2 is False else "OPEN"] += 1
            if r is not True:
                r = False if sub["OPEN"] == 0 else None
            res["cubes"][d] = {"status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r], "secs": dt, "split": sub}
        else:
            res["cubes"][d] = {"status": {True: "SAT", False: "UNSAT", None: "OPEN"}[r], "secs": dt}
        if r is True:
            model = set(v for v in S.get_model() if v > 0)
            f = [next(v for v in range(N) if F[h][v] in model) for h in range(N)]
            res["f"] = f
            res["full_check"] = full_check(LAWS[law_key], f, N)
            status = "SAT"
            break
        if r is None:
            status = "OPEN"
    S.delete()
    res["status"] = status
    res["secs"] = round(time.time() - t0, 1)
    if out:
        with open(out, "a") as fo:
            fo.write(json.dumps(res) + "\n")
    log(json.dumps({k: res[k] for k in ("law", "N", "status", "secs", "clauses")} | ({"f": res["f"], "full_check": res["full_check"]} if status == "SAT" else {})))
    return res


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "control":
        # positive: x = y*(y*x) has TI models (f(t) = -t + c); negatives: E9663 (finite models trivial), and
        # agreement with p9.tisat's UNSAT for E23337/E23357 at small N
        for key, Ns in (("CTRL", (9, 12)), ("E9663", (9, 12, 16)), ("E23337", (12, 16)), ("E23357", (12, 16))):
            for N in Ns:
                run_N(key, N, 60, None)
    elif cmd == "range":
        key, n0, n1, secs, out = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), sys.argv[6]
        split = float(sys.argv[7]) if len(sys.argv) > 7 else None
        for N in range(n0, n1 + 1):
            run_N(key, N, secs, out, split)
