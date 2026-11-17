"""Phase 8, cone calculus: expected search effort with certified cones (research/PHASE8_CONE_CALCULUS.md, E5).

Menu: a finite poset (A, <=).  V: certified elements.  Z: certified failures whose failure is inherited upwards
(an up-set, disjoint from V; on the proof side: generalisations that collapse).  U = A \\ (V u Z): undecided.
Protocol 'cone search': draw a ~ q independently; a draw that was checked before, or lies above a checked element of
Z, is skipped at no checker cost; every other draw is one checker call; stop at the first element of V.

  E5   E[calls | cones]  = 1 + sum_{a in U} q(a)/(q(a)+q(V)) + sum_{a in Z} q(a)/(q(V)+q(Z n down(a)))
       E[calls | points] = 1 + sum_{a not in V} q(a)/(q(a)+q(V))          (memory of tried candidates, no inference)
       E[calls | none]   = 1/q(V)                                         (no memory: sampling with replacement)
Proof sketch (exponential clocks): give every a an independent clock of rate q(a); the order of first rings is the
order of first draws.  An element a of Z is checked iff its clock rings before those of V and of every element of Z
strictly below a (the first of those to ring is itself checked, because anything that could have pruned it is also
below a).  An element of U is checked iff it rings before V.

  python -m p8.effort9 check        random posets: closed forms against simulation
  python -m p8.effort9 stored       the stored one-step menus of the pool, proposer = uniform over the menu
"""
from __future__ import annotations

import argparse
import json
import math
import random
import sys


def closed_forms(q: list, V: set, Z: set, below: dict) -> dict:
    """q: masses of the menu elements 0..n-1 (sum <= 1); below[a]: the elements b <= a (including a)."""
    qV = sum(q[a] for a in V)
    if qV <= 0:
        return {"cones": math.inf, "points": math.inf, "none": math.inf}
    n = len(q)
    U = [a for a in range(n) if a not in V and a not in Z]
    cones = 1 + sum(q[a] / (q[a] + qV) for a in U if q[a] > 0) \
        + sum(q[a] / (qV + sum(q[b] for b in below[a] if b in Z)) for a in Z if q[a] > 0)
    points = 1 + sum(q[a] / (q[a] + qV) for a in range(n) if a not in V and q[a] > 0)
    return {"cones": cones, "points": points, "none": 1 / qV}


def simulate(q: list, V: set, Z: set, below: dict, trials: int, rng, mode: str = "cones") -> tuple:
    """(mean, standard error) of the number of checker calls."""
    n = len(q)
    above = {a: [c for c in range(n) if a in below[c]] for a in range(n)}
    items = list(range(n)) + [None]                       # None: an unparsable draw (mass 1 - sum q)
    w = list(q) + [max(0.0, 1 - sum(q))]
    cw, acc = [], 0.0
    for x in w:
        acc += x
        cw.append(acc)
    tot = tot2 = 0.0
    buf = []
    for _ in range(trials):
        pruned, calls = set(), 0
        while True:
            if not buf:
                buf = rng.choices(items, cum_weights=cw, k=512)
            a = buf.pop()
            if a is None or (mode != "none" and a in pruned):
                continue
            calls += 1
            if a in V:
                break
            if mode == "cones" and a in Z:
                pruned.update(above[a])
            else:
                pruned.add(a)
        tot += calls
        tot2 += calls * calls
    mean = tot / trials
    return mean, math.sqrt(max(tot2 / trials - mean * mean, 0) / trials)


def random_instance(rng):
    """the subsets of [m] ordered by inclusion, a random up-set Z, V and U in its complement, random q."""
    m = rng.randint(3, 5)
    els = list(range(1, 2 ** m))                           # nonempty subsets as bit masks
    idx = {e: i for i, e in enumerate(els)}
    n = len(els)
    below = {idx[e]: [idx[f] for f in els if f & e == f] for e in els}
    gens = rng.sample(els, rng.randint(1, 4))
    Z = {idx[e] for e in els if any(g & e == g for g in gens)}
    rest = [i for i in range(n) if i not in Z]
    if not rest:
        return random_instance(rng)
    V = set(rng.sample(rest, rng.randint(1, max(1, len(rest) // 3))))
    q = [rng.random() ** 2 for _ in range(n)]
    s = sum(q) / rng.uniform(0.7, 1.0)                     # leave some mass on unparsable outputs
    return [x / s for x in q], V, Z, below


def exact_dp(q: list, V: set, Z: set, below: dict, mode: str = "cones"):
    """E[calls] of the protocol itself, by recursion over the set of pruned elements, in exact rational arithmetic
    (q: Fractions).  Independent of the clock argument: E(P) = 1 + sum_{a not in P, a not in V} q(a|not P) E(P + C(a)),
    where C(a) is the up-cone of a for a in Z (mode 'cones') and {a} otherwise."""
    from fractions import Fraction
    from functools import lru_cache
    n = len(q)
    above = {a: frozenset(c for c in range(n) if a in below[c]) for a in range(n)}

    @lru_cache(maxsize=None)
    def E(pruned: frozenset):
        live = [a for a in range(n) if a not in pruned]
        tot = sum(q[a] for a in live)
        if tot == 0:
            raise ZeroDivisionError
        e = Fraction(1)
        for a in live:
            if a in V or q[a] == 0:
                continue
            cone = above[a] if (mode == "cones" and a in Z) else frozenset([a])
            e += q[a] / tot * E(pruned | cone)
        return e
    return E(frozenset())


def cmd_check(a):
    """(1) exact: the closed forms equal the recursion of the protocol, as rational numbers, on random instances with
    3 or 4 atoms; (2) Monte Carlo on a few instances with 5 atoms (31 menu elements)."""
    from fractions import Fraction
    rng = random.Random(a.seed)
    n_exact = bad = 0
    gain = []
    while n_exact < a.instances:
        q, V, Z, below = random_instance(rng)
        if len(q) > 15:
            continue
        qf = [Fraction(rng.randint(1, 40)) for _ in q]
        s = sum(qf) + rng.randint(0, 20)                    # some mass on unparsable outputs
        qf = [x / s for x in qf]
        cf = closed_forms(qf, V, Z, below)
        for mode in ("cones", "points"):
            if exact_dp(qf, V, Z, below, mode) != cf[mode]:
                bad += 1
        n_exact += 1
        gain.append(float(cf["points"] / cf["cones"]))
    print(f"exact check: {n_exact} random instances (7 or 15 menu elements), modes cones and points: "
          f"{2 * n_exact - bad} of {2 * n_exact} closed forms EQUAL the protocol's recursion as rationals; mismatches {bad}")
    print(f"   effort(points)/effort(cones) on these instances: mean {sum(gain) / len(gain):.3f}, max {max(gain):.3f}")
    worst, k = 0.0, 0
    while k < a.mc:
        q, V, Z, below = random_instance(rng)
        if len(q) != 31:
            continue
        k += 1
        cf = closed_forms(q, V, Z, below)
        for mode in ("cones", "points", "none"):
            mean, se = simulate(q, V, Z, below, a.trials, rng, mode)
            worst = max(worst, abs(mean - cf[mode]) / max(se, 1e-12))
    print(f"Monte Carlo: {a.mc} instances with 31 menu elements, {a.trials} searches per mode: largest |z| = {worst:.2f}")
    return 0


def stored_menus(set_name: str = ""):
    """[(law id, [candidate texts], V, Z, below)] for the stored one-step episodes with at least one certified one."""
    from protected.phase5.terms5 import parse_law
    from p8 import cone9, gen8
    out = []
    for r in gen8.records(set_name):
        cs = r["cands"]
        if not any(c["status"] == "saturates" for c in cs):
            continue
        laws = [parse_law(c["G"]) for c in cs]
        n = len(cs)
        below = {i: [j for j in range(n) if j == i or cone9.more_general(laws[i], laws[j])] for i in range(n)}
        V = {i for i, c in enumerate(cs) if c["status"] == "saturates"}
        Z = {i for i, c in enumerate(cs) if c["status"] == "collapses"}
        out.append((r["id"], [c["G"] for c in cs], V, Z, below))
    return out


def cmd_stored(a):
    ms = stored_menus()
    tot = {"cones": 0.0, "points": 0.0, "none": 0.0}
    logs = {"cones": 0.0, "points": 0.0, "none": 0.0}
    for _, cands, V, Z, below in ms:
        q = [1 / len(cands)] * len(cands)
        cf = closed_forms(q, V, Z, below)
        for k in tot:
            tot[k] += cf[k]
            logs[k] += math.log(cf[k])
    n = len(ms)
    print(f"stored one-step menus with a certified element: {n} laws; uniform proposer over the menu")
    print("   mean expected checker calls: " + ", ".join(f"{k} {tot[k] / n:.3f}" for k in tot))
    print("   mean log effort (nats):      " + ", ".join(f"{k} {logs[k] / n:.3f}" for k in logs))
    return 0


# ------------------------------------------------------------------ E6: bisection on a monotone chain
def chain_queries(pi: list, K: int) -> int:
    """checker calls of the alphabetic (Gilbert-Moore) search for the cut point K of a chain c_1 < ... < c_n
    (c_k certified iff k <= K, collapsed iff k > K), driven by the predicted law pi over K in {0..n}.
    One call asks 'is c_k certified?', that is 'K >= k?'.  Outcome j is found after at most
    ceil(log2(1/pi_j)) + 1 calls."""
    n1 = len(pi)
    mid, acc = [], 0.0
    for p in pi:
        mid.append(acc + p / 2)
        acc += p
    a, b = 0, n1 - 1                      # candidate outcomes a..b
    lo, hi = 0.0, 1.0
    calls = 0
    while a < b:
        m = (lo + hi) / 2
        k = next((j for j in range(a, b + 1) if mid[j] >= m), None)
        if k is None:                     # every candidate midpoint is in the lower half
            hi = m
        elif k == a:                      # every candidate midpoint is in the upper half
            lo = m
        else:
            calls += 1                    # the call 'K >= k?'
            if K >= k:
                a, lo = k, m
            else:
                b, hi = k - 1, m
    return calls


def cmd_chain(a):
    """E6: E_P[calls of the alphabetic search driven by pi] <= cross-entropy(P, pi) in bits + 2, against the linear
    ascent (K + 1 calls) and the enumeration in decreasing pi with one confirming call."""
    rng = random.Random(a.seed)
    worst_slack, rows = math.inf, []
    for _ in range(a.instances):
        n = rng.randint(4, 60)
        P = [rng.random() ** rng.choice([1, 3, 6]) for _ in range(n + 1)]
        s = sum(P)
        P = [x / s for x in P]
        mix = rng.choice([0.0, 0.2, 0.5])                       # pi: the truth mixed with noise (a mismatched predictor)
        R = [rng.random() for _ in range(n + 1)]
        sr = sum(R)
        pi = [(1 - mix) * p + mix * r / sr for p, r in zip(P, R)]
        ce = -sum(p * math.log2(q) for p, q in zip(P, pi) if p > 0)
        e_bis = sum(p * chain_queries(pi, K) for K, p in enumerate(P))
        e_asc = sum(p * (K + 1 if K < n else n) for K, p in enumerate(P))
        order = sorted(range(n + 1), key=lambda j: -pi[j])
        rank = {j: r + 1 for r, j in enumerate(order)}
        e_enum = sum(p * rank[K] for K, p in enumerate(P))      # guesses of the cut point, most likely first
        worst_slack = min(worst_slack, ce + 2 - e_bis)
        rows.append((n, ce, e_bis, e_asc, e_enum))
    m = len(rows)
    print(f"E6 on {m} random chains (4 to 60 elements, mismatched predictors): bound E[calls] <= CE_bits + 2 "
          f"holds in all cases: {worst_slack >= -1e-9} (smallest slack {worst_slack:.3f} calls)")
    print(f"   mean cross-entropy {sum(r[1] for r in rows) / m:.2f} bits; mean expected calls: alphabetic search "
          f"{sum(r[2] for r in rows) / m:.2f}, linear ascent {sum(r[3] for r in rows) / m:.2f}, "
          f"guessing the cut point in decreasing pi {sum(r[4] for r in rows) / m:.2f}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["check", "stored", "chain"])
    ap.add_argument("--instances", type=int, default=200)
    ap.add_argument("--mc", type=int, default=4)
    ap.add_argument("--trials", type=int, default=4000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
