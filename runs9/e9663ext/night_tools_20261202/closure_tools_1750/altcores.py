"""altcores.py: does the CHOICE of minimal core matter for convergence? (agent-derived experiment, 2026-12-02 ~17:35)

Hypothesis (NOTEBOOK 17:35): the closure keeps the FIRST valid minimal core of a target (greedy order 0, then random
orders). Different greedy orders give different minimal cores; if some of them have far fewer OPEN positions against the
current pool (round-2 measure: pre-images not covered by base, families, Lq or a pool core), an IC3-style choice
("inductive generalisation": prefer the candidate whose own pre-images are already covered) could make the closure
converge, where the first-found choice leaves about 4.1 open positions per core (round 2 at 17:05).

For each target (closure target lines 'name<TAB>size<TAB>spec[<TAB>extra pairs]'):
  the mode as in closure2 v8 (time-free unless the limit form occurs on the working subset, then pending);
  NORD greedy orders (order 0 = distance order, then random orders), each minimised (mincore.minimize, all of G),
  checked on Q (0 real hits), vetted (bank + one-step check for time-free cores, closure2.vet logic);
  every distinct valid candidate is classified like round2.py: per position V (V newest) the pre-images by the step
  model, injectivity normalisation, coverage by the pool (KNOWN_SPECS, families, Lq, base).
Output: one line per candidate: target, order, mode, size, positions, age, excluded, OPEN positions, open pre-images.
  python3 altcores.py G28D KNOWN_SPECS TARGETS NTARGETS NORD NG NQ SEED OUT
Memory: G and Q in memory (about 1.3 MB per state); run under ulimit -v 3500000.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import os
import random
import sys
import time

import pre
import mincore as MC
import onestep as O
import classify2 as C2
import injnorm as IN
from closure2 import parse_spec, parse_flag, PEND


def classify(P, und, K, order, F):
    """round-2 numbers of one core (internal names, $a/$b renamed to fresh names first)"""
    rm = O.safe_ren({v for a in P for v in a} | {v for q in und for v in q})
    P = pre.normalize([tuple(rm.get(v, v) for v in a) for a in P])
    und = [tuple(rm.get(v, v) for v in q) for q in und]
    if P is None:
        return None
    me = (P, "cand", und)                      # the candidate itself counts (simultaneous induction, as in round2)
    r = {"pos": 0, "age": 0, "excl": 0, "open": 0, "open_pre": 0, "open_vars": []}
    for V in sorted({v for a in P for v in a}):
        r["pos"] += 1
        if pre.age_pruned(P, {V}):
            r["age"] += 1
            continue
        nopen = 0
        for D, Dp in C2.preimages_pend(P, V, und, F):
            if Dp == {(pre.PA, pre.PB)}:
                E = IN.inj_normalize(D)
                if E is None:
                    continue
                D = E
            if not C2.covers(me, D, Dp) and not any(C2.covers(K[k], D, Dp) for k in order):
                nopen += 1
        r["open_pre"] += nopen
        if nopen:
            r["open"] += 1
            roles = "".join(sorted({"L" if a[0] == V else "" for a in P} | {"r" if a[1] == V else "" for a in P}
                                   | {"R" if a[2] == V else "" for a in P}))
            r["open_vars"].append(f"{V}:{roles}:{nopen}")
        else:
            r["excl"] += 1
    return r


def main():
    g28d, specs, tfile, ntg, nord, ng, nq, seed, outp = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), \
        int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]), sys.argv[9]
    out = open(outp, "w")

    def say(s):
        out.write(s + "\n")
        out.flush()

    t0 = time.time()
    F = pre.Fresh()
    K = C2.known(g28d, specs, F)
    order = sorted(K, key=lambda n: len(K[n][0]))
    targets = []
    for line in open(tfile):
        parts = line.rstrip("\n").split("\t")
        extra = parse_flag("P:" + parts[3]) if len(parts) > 3 and parts[3] else []
        targets.append((parts[0], parse_spec(parts[2]), [q for q in extra if q != PEND[0]]))
    targets = targets[:ntg]
    G = pre.ga_sample(10 ** 6, seed, ng)
    GS = G[:150]
    Q = pre.ga_sample(10 ** 6, seed + 700000, nq)
    BANK = [pre.ga_sample(10 ** 6, int(s), 1)[0] for s in open("hard_states.txt").read().split()]
    say(f"# {len(targets)} targets, {nord} orders; pool {len(K)} patterns; G={len(G)} Q={len(Q)} bank={len(BANK)} "
        f"({time.time()-t0:.0f}s)")
    say("target\torder\tmode\tsize\tpos\tage\texcl\tOPEN\topen_pre\topen_vars\tcore")
    rnd = random.Random(seed)

    def vet(c, u):
        for S in BANK:
            try:
                if pre.match(S, list(c), budget=300000, und=u) is not None:
                    return f"bank {S.label}"
            except TimeoutError:
                pass
        if not u:
            rm = O.safe_ren({v for a in c for v in a})
            V, Dd, n = O.onestep([tuple(rm.get(v, v) for v in a) for a in c], GS[:40], F)
            if V is not None:
                return f"one-step {V}"
        return None

    for nm, D, extra in targets:
        Dn = pre.normalize(D)
        if Dn is None:
            continue
        dv = {v for a in D for v in a}
        TPEND = [q for q in PEND + extra if q[0] in dv and q[1] in dv]
        if "$a" in dv and "$b" not in dv:
            TPEND = [("$a", "$a")] + TPEND
        MC.TIMEOUTS[0] = 0
        tf = MC.occurs_lim(GS, D, [], timeout_as=False) or MC.TIMEOUTS[0] > 0
        if tf and not TPEND:
            say(f"{nm}\t-\tOCCURS\t\t\t\t\t\t\t\t")
            continue
        und = TPEND if tf else []
        seen = set()
        anchor = ({"$a", "$b"} & dv) | {v for q in TPEND for v in q}
        for k in range(nord):
            ta = time.time()
            c = MC.minimize(G, D, und, MC.dist_order(D, anchor, rnd if k else None), anchor)
            if c is None:
                say(f"{nm}\t{k}\tnone ({'P' if und else 'T'})\t\t\t\t\t\t\t\t")
                continue
            key = pre.normalize(c)
            if key in seen:
                continue
            seen.add(key)
            MC.TIMEOUTS[0] = 0
            if MC.occurs(Q, c, und, timeout_as=False) or MC.TIMEOUTS[0] > 0.03 * len(Q):
                say(f"{nm}\t{k}\tQ-fail\t{len(c)}\t\t\t\t\t\t\t{pre.show(c) if hasattr(pre, 'show') else c}")
                continue
            why = vet(c, und)
            if why:
                say(f"{nm}\t{k}\tvetoed {why}\t{len(c)}\t\t\t\t\t\t\t")
                continue
            r = classify(c, und, K, order, F)
            if r is None:
                continue
            say(f"{nm}\t{k}\t{'P' if und else 'T'}\t{len(c)}\t{r['pos']}\t{r['age']}\t{r['excl']}\t{r['open']}\t"
                f"{r['open_pre']}\t{' '.join(r['open_vars'])}\t"
                + ", ".join(f"{x}*{y}={z}" for x, y, z in c) + f"\t({time.time()-ta:.0f}s)")
    say(f"# done ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
