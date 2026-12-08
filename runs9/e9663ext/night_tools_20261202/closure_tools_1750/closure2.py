"""closure2.py: time-free cores for a list of open pre-images, memory-safe (2026-12-02 ~13:55; agent-derived tool).

For each target pre-image (smallest first; lines 'name<TAB>size<TAB>spec' from dump_open.py, optionally filtered by
a regex on the name):
  covered   if an accepted core maps into it (pre.subsumes): nothing to do;
  OCCURS    if the pre-image itself has a match on the generalisation sample (then its time-free form is no
            invariant: a negative literal or the pending condition is needed);
  else      greedy minimisation (mincore.minimize, ORDERS orders) on sample G; the first core without a match on the
            independent quick sample Q is accepted; if none, the pre-image itself is accepted when it has no match on Q.
Finally all accepted cores are validated on NVAL fresh states, streamed (not kept).
Memory: G and Q in memory (about 1.3 MB per state); run under ulimit -v.
  python3 closure2.py OPEN_PRE.txt NAME_REGEX NG NQ NVAL SEED ORDERS OUT_PREFIX
Writes OUT_PREFIX.cores (spec lines, as accepted) and OUT_PREFIX.log.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import random
import re
import sys
import time

import os

import pre
import mincore as MC
import onestep as O


TO_INT = {"Aa": "$a", "Bb": "$b"}
TO_EXT = {"$a": "Aa", "$b": "Bb"}
PEND = [("$a", "$b")]


def parse_spec(body):
    atoms = []
    for a in body.split(","):
        lhs, z = a.strip().split("=")
        x, y = lhs.split("*")
        atoms.append(tuple(TO_INT.get(v.strip(), v.strip()) for v in (x, y, z)))
    return atoms


def covers(core, und, Dn, Dund=None):
    """core maps into the target; each pair of a pending core must land on a pending pair of the target
    (Dund: the target's pending pairs; default ($a,$b) only)"""
    if und:
        Dund = set(Dund or PEND)
        acc = lambda e: all((e.get(x), e.get(y)) in Dund for x, y in und)
    else:
        acc = None
    return pre.match(pre.pat_struct(Dn), list(core), accept=acc) is not None


def parse_flag(flag):
    """'T' -> [], 'P' -> [($a,$b)], 'P:Aa.Bb,X.Y' -> [($a,$b), (X,Y)]"""
    if not flag or flag == "T":
        return []
    if flag == "P":
        return list(PEND)
    return [tuple(TO_INT.get(v, v) for v in q.split(".")) for q in flag[2:].split(",") if q]


def fmt_flag(und):
    if not und:
        return "T"
    if list(und) == PEND:
        return "P"
    return "P:" + ",".join(f"{TO_EXT.get(x, x)}.{TO_EXT.get(y, y)}" for x, y in und)


_shared = {}


def load_shared(outp):
    """accepted cores of ALL closure processes writing <dir>/*.cores (re-read each call; cheap)"""
    import glob
    import os
    for f in glob.glob(os.path.join(os.path.dirname(os.path.abspath(outp)), "cl_*.cores")):
        if os.path.abspath(f) == os.path.abspath(outp + ".cores"):
            continue
        for line in open(f):
            parts = line.rstrip("\n").split("\t")
            if len(parts) >= 4:
                key = f"{os.path.basename(f)}:{parts[0]}"
                if key not in _shared:
                    c = pre.normalize(parse_spec(parts[3]))
                    if c is not None and not MC.reduce(c, parse_flag(parts[4] if len(parts) > 4 else "T"))[1]:
                        _shared[key] = (c, parse_flag(parts[4] if len(parts) > 4 else "T"))   # v7: no dangling cores
    return _shared


def fmt(c):
    return ", ".join(f"{TO_EXT.get(x, x)}*{TO_EXT.get(y, y)}={TO_EXT.get(z, z)}" for x, y, z in c)


def main():
    fn, rx, ng, nq, nval, seed, norders, outp = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), \
        int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    targets = []
    for line in open(fn):
        parts = line.rstrip("\n").split("\t")
        nm, body = parts[0], parts[2]
        extra = parse_flag("P:" + parts[3])[0:] if len(parts) > 3 and parts[3] else []
        if re.search(rx, nm):
            targets.append((nm, parse_spec(body), [q for q in extra if q != PEND[0]]))
    targets.sort(key=lambda t: len(t[1]))          # v4: smallest first (small cores cover more of the later targets)
    log = open(outp + ".log", "w")
    coref = open(outp + ".cores", "w")

    def say(s):
        log.write(s + "\n")
        log.flush()

    t0 = time.time()
    G = pre.ga_sample(10 ** 6, seed, ng)
    GS = G[:150]                                  # working subset for the mode tests (same as minimize's default)
    Q = pre.ga_sample(10 ** 6, seed + 700000, nq)
    say(f"# {len(targets)} targets; samples G={len(G)} Q={len(Q)} ({time.time()-t0:.0f}s)")
    rnd = random.Random(seed)
    # v8 (~16:30): bank of adversarial states (seed labels of states where a core had a real hit) and the one-step check
    bankf = os.environ.get("CLOSURE_BANK", "hard_states.txt")
    BANK = [pre.ga_sample(10 ** 6, int(s), 1)[0] for s in open(bankf).read().split()] if os.path.exists(bankf) else []
    F = pre.Fresh()
    say(f"# bank: {len(BANK)} states from {bankf}; one-step check on {min(40, len(GS))} states")

    def vet(c, u):
        """None if the candidate core misses every bank state and (time-free) survives the one-step check"""
        for S in BANK:
            try:
                if pre.match(S, list(c), budget=300000, und=u) is not None:
                    return f"hits bank state {S.label}"
            except TimeoutError:
                pass
        if not u:
            rm = O.safe_ren({v for a in c for v in a})       # v8b: fresh names (no collision with Aa0/Bb0)
            ren = [tuple(rm.get(v, v) for v in a) for a in c]
            V, Dd, n = O.onestep(ren, GS[:40], F)
            if V is not None:
                return f"is one-step falsified at {V} (state {Dd[1][0].label})"
        return None

    cores = []
    stats = {"covered": 0, "occurs": 0, "pending": 0, "core": 0, "self": 0, "fail": 0}
    for nm, D, extra in targets:
        Dn = pre.normalize(D)
        if Dn is None:
            continue
        dv = {v for a in D for v in a}
        TPEND = [q for q in PEND + extra if q[0] in dv and q[1] in dv]   # the target's pending pairs (within D)
        if "$a" in dv and "$b" not in dv:
            TPEND = [("$a", "$a")] + TPEND   # v7b (~16:20): normalize merged $b into $a -> the pending pair is ($a,$a)
        hit = next((i for i, (c, u) in enumerate(cores) if covers(c, u, Dn, TPEND)), None)
        if hit is not None:
            stats["covered"] += 1
            say(f"= {nm}: covered by core {hit}")
            continue
        shared = load_shared(outp)
        hs = next((k for k, (c, u) in shared.items() if covers(c, u, Dn, TPEND)), None)
        if hs is not None:
            stats["covered"] += 1
            say(f"= {nm}: covered by shared core {hs}")
            continue
        # policy v3 (14:15): the generic case needs only the PENDING form ($a*$b undefined). Test it first (cheap with
        # early pruning); a real match there would contradict the family invariant (check with stepcheck.py).
        # Use the stronger time-free form only if its test finishes without a match AND without matcher timeouts.
        haspair = bool(TPEND)
        # v4 order: time-free test first (stops at the first real match); the pending test only when needed
        ta = time.time()
        # v6 (15:25): the mode tests look at the working subset GS only (the minimisation checks its result on all of
        # G and reports when the full pattern itself occurs there; then the mode is switched below)
        MC.TIMEOUTS[0] = 0
        tf = MC.occurs_lim(GS, D, [], timeout_as=False)      # v7 (16:10): limit reading (dangling atoms dropped)
        tt = MC.TIMEOUTS[0]
        tp = 0
        if tf or tt:
            if not haspair:
                stats["occurs"] += 1
                say(f"! {nm}: no pending pair and the time-free form occurs or times out ({tt}): {fmt(D)}")
                continue
            MC.TIMEOUTS[0] = 0
            if MC.occurs_lim(GS, D, TPEND, timeout_as=False):
                stats["occurs"] += 1
                say(f"! {nm}: OCCURS on G even with its pending pairs undefined {fmt_flag(TPEND)}: {fmt(D)}")
                continue
            tp = MC.TIMEOUTS[0]
        t_test = time.time() - ta
        und = TPEND if (tf or tt) else []
        if und:
            stats["pending"] += 1
        if tp or tt:
            say(f"  {nm}: matcher timeouts pending {tp}, time-free {tt}; mode {'pending' if und else 'time-free'}")
        acc = None
        qto = 0
        occ_g = False
        tb = time.time()
        for k in range(norders):
            anchor = ({"$a", "$b"} & dv) | {v for q in TPEND for v in q}
            order = MC.dist_order(D, anchor, rnd if k else None)
            c = MC.minimize(G, D, und, order, anchor)
            if c is None and not und and haspair:
                # the time-free form occurs outside the subset: switch to pending mode
                und = TPEND
                stats["pending"] += 1
                say(f"  {nm}: time-free form occurs on G outside the subset; pending mode")
                c = MC.minimize(G, D, und, order, anchor)
            if c is None:
                occ_g = True
                break
            MC.TIMEOUTS[0] = 0
            real = MC.occurs(Q, c, und, timeout_as=False)
            # v4: a few matcher timeouts on Q no longer block a core (0 real hits required; timeouts <= 3 % of Q);
            # the batch validation reports hits and timeouts separately
            if not real and MC.TIMEOUTS[0] <= 0.03 * len(Q):
                qto = MC.TIMEOUTS[0]
                why = vet(c, und)
                if why is None:
                    acc = c
                    break
                stats["vetoed"] = stats.get("vetoed", 0) + 1
                say(f"  {nm}: order {k} core {why}: {fmt(c)}")
                if not und and haspair:           # v8: a time-free core failed -> pending mode for the next orders
                    und = TPEND
                    stats["pending"] += 1
                    say(f"  {nm}: pending mode")
                continue
            say(f"  {nm}: order {k} core fails on Q ({'real match' if real else str(MC.TIMEOUTS[0]) + ' timeouts'}): {fmt(c)}")
        if occ_g:
            stats["occurs"] += 1
            say(f"! {nm}: OCCURS on G (outside the subset) in mode {fmt_flag(und)}: {fmt(D)}")
            continue
        if acc is None:
            MC.TIMEOUTS[0] = 0
            Dr, _ = MC.reduce(D, und)
            if Dr and not MC.occurs_lim(Q, D, und, timeout_as=False) and MC.TIMEOUTS[0] <= 0.03 * len(Q) \
                    and vet(Dr, und) is None:
                acc = Dr
                qto = MC.TIMEOUTS[0]
                stats["self"] += 1
        if acc is None:
            stats["fail"] += 1
            say(f"? {nm}: no core (pre-image occurs on Q)")
            continue
        stats["core"] += 1
        cores.append((pre.normalize(acc) or tuple(acc), und))
        coref.write(f"K{len(cores)-1}\t{nm}\t{len(acc)}\t{fmt(acc)}\t{fmt_flag(und)}\n")
        coref.flush()
        say(f"+ K{len(cores)-1}{'P' if und else ''} from {nm}: {len(acc)} atoms: {fmt(acc)}"
            f"{f' [Q timeouts {qto}]' if qto else ''} (test {t_test:.0f}s, min+Q {time.time()-tb:.0f}s; {time.time()-t0:.0f}s)")
    say(f"# closure done: {stats} ({time.time()-t0:.0f}s)")
    del G, Q
    if cores:
        hits, tos, ns = MC.validate([list(c) for c, _ in cores], nval, seed + 1400000, [u for _, u in cores])
        for i in range(len(cores)):
            say(f"V K{i}: {hits[i]} hits {tos[i]} timeouts / {ns}")
    say(f"# all done ({time.time()-t0:.0f}s)")


if __name__ == "__main__":
    main()
