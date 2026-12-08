"""grow.py: automatic strengthening of time-free GA invariants (agent-derived tool, 2026-12-02 ~12:25).

Loop: for every pattern in the queue and every set W of at most MAXW variables equal to w (not excluded by the
creation-time invariants), compute the pre-image conjuncts (pre.preimage: the step model of l2_sr_p2g).  A conjunct is
closed when a known pattern subsumes it.  Otherwise:
  - it occurs on the sample with $a*$b undefined  -> VIOLATION (the pattern would be reachable: it is false);
  - it occurs only with $a*$b defined             -> NEEDS-PENDING (logged, not pursued);
  - it never occurs -> greedy generalization (drop atoms while it still never occurs; a matching timeout counts as
    'may occur') -> candidate core -> validated on a FRESH sample (occurrence and one-step test) -> added to the
    known patterns and queued (depth + 1).
Writes grow_state.json (known patterns with origin and status) and a log.
  python3 grow.py OUTPREFIX MAXW DEPTH NSTATES SEED TLIMIT PATTERN...      (PATTERN as 'NAME=x*y=z,...')
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import json
import os
import sys
import time

import pre


def parse(spec):
    name, body = spec.split("=", 1)
    atoms = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        atoms.append((x.strip(), y.strip(), z.strip()))
    return name, pre.normalize(atoms)


def wmatch(W, S):
    """position filter: token Q matches variable Q or Q_<n> (fresh names depend on generation order)"""
    if len(W) != len(S):
        return False
    return all(any(v == tok or v.startswith(tok + "_") for v in W) for tok in S)


def occurs_safe(orc, atoms):
    tos = orc.timeouts
    if orc.occurs(atoms) is not None:
        return True
    return orc.timeouts > tos


def generalize(D, orc):
    cur = list(D)
    for at in sorted(D, key=lambda a: (pre.PA in a or pre.PB in a, a)):
        trial = [a for a in cur if a != at]
        if not trial:
            continue
        for c in sorted(pre.components(trial), key=len):
            if not occurs_safe(orc, list(c)):
                cur = list(c)
                break
    return tuple(sorted(cur))


def onestep_false(core, orc2, F):
    # (validation scans the whole large sample; a pre-image that occurs with $a*$b undefined = one step away)
    """the core is one step away from occurring on the validation sample (a W<=1 pre-image occurs, $a*$b undefined)"""
    for W in pre.wsets(core, 1):
        if pre.age_pruned(core, W):
            continue
        for D in pre.preimage(core, W, F):
            if orc2.occurs(D, pending=True) is not None:
                return True
    return False


def main():
    out, maxw, depth, nst, seed, tlimit = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
    t0 = time.time()
    F = pre.Fresh()
    known = {k: (v, "base") for k, v in pre.known_patterns(F).items()}
    log = open(out + ".log", "a")

    def say(s):
        log.write(s + "\n")
        log.flush()

    nval = int(os.environ.get("NVAL", "4000"))
    states = pre.ga_sample(1800, seed, nst)
    vstates = pre.ga_sample(1800, seed + 500000, nval)       # validation: large and independent (G109 lesson)
    say(f"# sample {len(states)} + validation {len(vstates)} states ({time.time()-t0:.0f}s)")
    orc, orc2 = pre.Oracle(states, budget=250000), pre.Oracle(vstates, budget=250000)
    queue = []
    only = {}
    for spec in sys.argv[7:]:
        if "@" in spec:                       # restrict the depth-0 position sets: NAME=...@A/Q/R1+Q
            spec, pos = spec.split("@")
            only[spec.split("=")[0] if "=" in spec else spec[4:]] = [frozenset(x.split("+")) for x in pos.split("/")]
        if spec.startswith("FAM:"):
            fam, ci = spec[4:].split(".")
            nm, pat = spec[4:], pre.normalize(pre.family(fam, F)[int(ci)])
        else:
            nm, pat = parse(spec)
        known[nm] = (pat, "target")
        queue.append((nm, 0))
    status = {}
    while queue and time.time() - t0 < tlimit:
        nm, d = queue.pop(0)
        K = known[nm][0]
        nopen = 0
        for W in pre.wsets(K, maxw):
            if time.time() - t0 > tlimit:
                break
            if d == 0 and nm in only and not any(wmatch(W, S) for S in only[nm]):
                continue
            if pre.age_pruned(K, W):
                continue
            for D in pre.preimage(K, W, F):
                if any(pre.subsumes(C, D) for C, _ in known.values()):
                    continue
                if orc.occurs(D) is not None:
                    kind = "VIOLATION" if orc.occurs(D, pending=True) is not None else "NEEDS-PENDING"
                    say(f"!! {kind} {nm} W={sorted(W)}: {pre.show(D)}")
                    nopen += 1
                    continue
                core = generalize(D, orc)
                if occurs_safe(orc2, list(core)) or onestep_false(core, orc2, F):
                    say(f"?? {nm} W={sorted(W)}: core failed validation: {pre.show(core)}  (pre-image kept open: {pre.show(D)})")
                    nopen += 1
                    continue
                cn = f"G{len(known)}"
                known[cn] = (core, f"{nm} W={sorted(W)}")
                say(f"+ {cn} ({len(core)} atoms, depth {d+1}) from {nm} W={sorted(W)}: {pre.show(core)}")
                if d + 1 <= depth:
                    queue.append((cn, d + 1))
        status[nm] = "closed" if nopen == 0 else f"{nopen} open"
        say(f"# {nm}: {status[nm]} ({time.time()-t0:.0f}s; known {len(known)}; queue {len(queue)})")
        json.dump({k: {"atoms": v[0], "origin": v[1], "status": status.get(k)} for k, v in known.items()
                   if v[1] != "base"}, open(out + "_state.json", "w"), indent=0)
    say(f"# end: queue {len(queue)} left; {time.time()-t0:.0f}s")


if __name__ == "__main__":
    main()
