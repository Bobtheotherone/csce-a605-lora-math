"""danglecheck.py: limit-validity filter for forbidden patterns (agent-derived tool, 2026-12-02 ~16:05).

Root cause it addresses (16:00): the core K12 = T0K14 had 0 hits on thousands of sampled GA states, yet one legal GA
step falsifies it (state 3000022, pair (477,118) undefined; step -> 835 fresh; K12 occurs).  Sampled states are
finite snapshots; a product whose pair is still pending is simply absent, so 'never occurs in snapshots' does not
mean 'never occurs in the limit'.

Criterion (sound for falsification): a forbidden pattern p (time-free, or pending with pairs U undefined) is FALSE
in the order-agnostic construction if it has a DANGLING atom x*y=z (z occurs nowhere else in p, nor in U) such that
p minus that atom has a match in a reachable state with U undefined and (x,y) not mapped onto a pair of U.
Processing (x,y) next is a legal step (any undefined pair may be processed); if (x,y) is already defined p occurs
already.  The step defines x*y (z is free) and products of the new element only, so U stays undefined.
  python3 danglecheck.py G28D SPECS NSTATES SEED [NAME_REGEX]
Prints 'FAKE name: dropped atom; state; mapping' and a summary.  Human-written (rule A1): Claude, lab agent."""
import re
import sys
import time

import pre
import classify2 as C2


import mincore as MC


def dangling(atoms, und):
    """atoms removed by the limit reduction (R1 dangling result; R2 free right operand, time-free only)"""
    return MC.reduce(atoms, und)[1]


def falsify(atoms, und, states, budget=200000):
    """v2 (16:20): test the full limit reduction (MC.reduce, rules R1+R2) instead of single dangling atoms.
    Returns ((dropped atoms, state label, mapping) or None, #timeouts)"""
    tos = 0
    r, dropped = MC.reduce(atoms, und)
    if not dropped:
        return None, 0
    rv = {v for a in r for v in a}
    if not r or any(v not in rv for p in und for v in p):
        return (dropped, "any", {}), 0
    acc = MC.lim_accept(dropped, und)
    for S in states:
        try:
            m = pre.match(S, r, budget=budget, und=und, accept=acc)
        except TimeoutError:
            tos += 1
            continue
        if m is not None:
            return (dropped, S.label, m), tos
    return None, tos


def main():
    g28d, specs, nst, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    rx = sys.argv[5] if len(sys.argv) > 5 else "."
    F = pre.Fresh()
    K = C2.known(g28d, specs, F)
    t0 = time.time()
    states = pre.ga_sample(10 ** 6, seed, nst)
    n = nd = nf = ntot = 0
    for name, (atoms, ax, und) in K.items():
        if not re.search(rx, name):
            continue
        n += 1
        und = [tuple(q) for q in und]
        if not dangling(atoms, und):
            continue
        nd += 1
        r, tos = falsify(list(atoms), und, states)
        ntot += tos
        if r:
            nf += 1
            dr, lab, m = r
            print(f"FAKE {name} [{ax}]: drop {', '.join(f'{x}*{y}={z}' for x, y, z in dr)}; state {lab}; "
                  f"{', '.join(f'{k}={v}' for k, v in sorted(m.items()))}", flush=True)
    print(f"# {n} patterns, {nd} with dangling atoms, {nf} FAKE (limit-falsified); {ntot} matcher timeouts; "
          f"{len(states)} states ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
