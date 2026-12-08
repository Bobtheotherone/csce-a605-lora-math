"""onestep.py: one-step falsification check for time-free cores (agent-derived tool, 2026-12-02 ~16:20).
A time-free core c is false if, for some variable V, a pre-image D of c at V (the state just before V is born as
$a*$b, with the pair ($a,$b) undefined) occurs in a reachable state: processing ($a,$b) then completes c.  Occurrence
uses the limit reading of D (MC.occurs_lim, rule R1; dropped pairs may not land on ($a,$b)), so a D that occurs only
after further steps also counts.  Pre-images come from pre.preimage (the step model l2_sr_p2g), the same as the
classifier's; the core's own Aa/Bb are renamed first (the pre-image's pending pair is $a,$b).
  python3 onestep.py SPEC_FILE NSTATES SEED [NAME_REGEX]  ->  'FAIL name at V: pre-image' lines and a summary.
Human-written (rule A1): Claude, lab agent."""
import re
import sys
import time

import pre
import mincore as MC


def safe_ren(names):
    """v3 (~16:58; root cause of the C5K34 hit): rename Aa/$a and Bb/$b to FRESH names. The fixed names Aa0/Bb0 collide
    with cores that already contain Aa0/Bb0 (cores of round-2 targets), which silently merged two variables."""
    names = set(names)
    out = {}
    for src, base in ((("Aa", "$a"), "Aa"), (("Bb", "$b"), "Bb")):
        i = 0
        while f"{base}{i}" in names:
            i += 1
        for s in src:
            out[s] = f"{base}{i}"
        names.add(f"{base}{i}")
    return out


def parse_line(line):
    """(name, atoms, und) with Aa/Bb renamed to fresh names; und uses the same renaming"""
    n, body = line.split(":", 1)
    m = re.fullmatch(r"\s*(\w+)\s*(?:\[([^\]]*)\])?\s*", n)
    und = [tuple(v.strip() for v in q.split(".")) for q in (m.group(2) or "").split(",") if q.strip()]
    raw = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        raw.append(tuple(v.strip() for v in (x, y, z)))
    ren = safe_ren({v for a in raw for v in a} | {v for q in und for v in q})
    atoms = [tuple(ren.get(v, v) for v in a) for a in raw]
    und = [tuple(ren.get(v, v) for v in q) for q in und]
    return m.group(1), atoms, und


def onestep(core, states, F, budget=100000):
    """(V, pre-image, #pre-images tested) for the first pre-image that occurs, else (None, None, #tested)"""
    N = pre.normalize(list(core))
    if N is None:
        return None, None, 0
    n = 0
    for V in sorted({v for a in N for v in a}):
        if pre.age_pruned(N, {V}):
            continue
        for D in pre.preimage(N, {V}, F):
            n += 1
            w = witness(states, D, budget)
            if w:
                return V, (D, w), n
    return None, None, n


def pend_of(D):
    """the pending pair of a normalized pre-image: ($a,$b), or ($a,$a) when normalize merged $b into $a"""
    vs = {v for a in D for v in a}
    if pre.PB in vs:
        return [(pre.PA, pre.PB)]
    return [(pre.PA, pre.PA)] if pre.PA in vs else []


def witness(states, D, budget):
    """(state, mapping, dropped atoms) for an occurrence of the limit reading of D with ($a,$b) undefined"""
    und = pend_of(D)
    r, dropped = MC.reduce(D, und)
    rv = {v for a in r for v in a}
    if not r or any(v not in rv for p in und for v in p):
        return None                    # not usable as a witness (would need the empty/partial reading)
    acc = MC.lim_accept(dropped, und)
    for S in states:
        try:
            m = pre.match(S, r, budget=budget, und=und, accept=acc)
        except TimeoutError:
            MC.TIMEOUTS[0] += 1
            continue
        if m is not None:
            return S, m, dropped
    return None


def verify(core, S, m, dropped):
    """ground truth: rebuild the GA run of state S, process the dropped pairs (reverse drop order) and then ($a,$b)
    with GA's own step(), and match the core on the result. Returns a short verdict string."""
    import os
    import random
    LAB = os.environ.get("GALAB") or pre.LAB
    sys.path[:0] = [LAB, os.path.join(LAB, "runs9", "e9663ext")]
    import pateval as PE
    from p9 import greedy9663 as G
    sv = list(sys.argv)
    sys.argv = [sys.argv[0], LAB]
    import tf_fast as TF
    sys.argv = sv
    rnd = random.Random(int(S.label))
    g = G.GA(rnd.choice([2, 2, 3, 4]))
    PE.DEADLINE[0] = time.time() + 600
    if rnd.random() < 0.5:
        TF.advdrive(g, rnd, rnd.choice([800, 1500]), rnd.choice([6, 10, 14, 24]), rnd.choice([0, 10, 25]),
                    rnd.choice([0.3, 0.6, 0.9]), rnd.choice([0.1, 0.3, 0.5]))
    else:
        PE.drive(g, rnd, rnd.choice([300, 800, 1500]), rnd.choice([4, 6, 8, 10, 14, 20, 30]),
                 rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0]))
    if dict(g.T) != S.T:
        return "rebuild mismatch"
    e = dict(m)
    steps = []
    try:
        for (x, y, z) in reversed(dropped):
            p = (e[x], e[y])
            if p not in g.T:
                g.step(*p)
                steps.append(p)
            e[z] = g.T[p]
        p = (e[pre.PA], e.get(pre.PB, e[pre.PA]))
        if p in g.T:
            return f"pending pair {p} got defined by the earlier steps"
        g.step(*p)
        steps.append(p)
    except G.Conflict as ex:
        return f"GA CONFLICT: {str(ex)[:120]}"
    S2 = pre.Struct(dict(g.T))
    mm = pre.match(S2, list(core), budget=5000000)
    return (f"CONFIRMED by GA step(s) {steps}: core occurs" if mm is not None
            else f"NOT confirmed: steps {steps}, core absent")


def main():
    spec, nst, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rx = sys.argv[4] if len(sys.argv) > 4 else "."
    F = pre.Fresh()
    t0 = time.time()
    states = pre.ga_sample(10 ** 6, seed, nst)
    nc = nf = npend = 0
    for line in open(spec):
        if ":" not in line:
            continue
        name, atoms, und = parse_line(line)
        if not re.search(rx, name):
            continue
        if und:
            npend += 1
            continue
        nc += 1
        t = time.time()
        MC.TIMEOUTS[0] = 0
        V, D, n = onestep(atoms, states, F)
        if V is not None:
            nf += 1
            Dp, (S, m, dropped) = D
            print(f"FAIL {name} at {V} ({n} pre-images tested, {time.time()-t:.0f}s): {pre.show(Dp)}; state "
                  f"{S.label}; {verify(atoms, S, m, dropped)}", flush=True)
        else:
            print(f"ok   {name}: {n} pre-images, none occurs; {MC.TIMEOUTS[0]} timeouts ({time.time()-t:.0f}s)",
                  flush=True)
    print(f"# {nc} time-free cores ({npend} pending skipped): {nf} one-step falsified; {len(states)} states "
          f"({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
