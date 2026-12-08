"""catalog.py: the catalogue of small never-occurring patterns of GA, and its closure under the step
(agent-derived tool, 2026-12-02, clock ~11:20).
  python3 catalog.py enum K                      count canonical connected patterns with <= K atoms
  python3 catalog.py mine K NSTATES SEED OUT.json [SECS]
        test all canonical connected patterns with <= K atoms on a GA sample; keep those that never occur and are
        minimal (no smaller never-occurring pattern maps into them); write them to OUT.json
  python3 catalog.py close CAT.json MAXW NSTATES SEED [TARGET...]
        pre-images (pre.py, step model SR_P2G) of every catalogue pattern (and of the targets K2, K3, M3G...) for every
        independent set W of size <= MAXW; report the pre-image conjuncts that no catalogue pattern subsumes, each with
        its occurrence status on the sample (never / with $a*$b defined only / with $a*$b undefined = violation) and,
        if never, its smallest never-occurring connected sub-pattern (bottom-up)
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import itertools
import json
import sys
import time

import pre


def canon(atoms):
    best = None
    for perm in itertools.permutations(atoms):
        names = {}
        out = []
        for a in perm:
            t = []
            for v in a:
                if v not in names:
                    names[v] = len(names)
                t.append(names[v])
            out.append(tuple(t))
        key = tuple(out)
        if best is None or key < best:
            best = key
    return best


def functional(atoms):
    seen = {}
    for (x, y, z) in atoms:
        if (x, y) in seen and seen[(x, y)] != z:
            return False
        seen[(x, y)] = z
    return len(set(atoms)) == len(atoms)


def enum(K):
    level = {canon([t]) for t in [(0, 1, 2), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 0, 0)]}
    allp = [sorted(level)]
    for k in range(2, K + 1):
        nxt = set()
        for P in level:
            n = 1 + max(v for a in P for v in a)
            for t in itertools.product(range(n + 3), repeat=3):
                # new variables must be introduced in order n, n+1, n+2
                newv = sorted({v for v in t if v >= n})
                if newv and newv != list(range(n, n + len(newv))):
                    continue
                if not any(v < n for v in t):
                    continue
                Q = list(P) + [t]
                if not functional(Q):
                    continue
                nxt.add(canon(Q))
        level = nxt
        allp.append(sorted(level))
    return allp


def names(P):
    return [tuple(f"V{v}" for v in a) for a in P]


def mine(K, nstates, seed, out, secs=120):
    t0 = time.time()
    states = pre.ga_sample(secs, seed, nstates)
    print(f"# sample {len(states)} states, {sum(len(S.T) for S in states)} products, {time.time()-t0:.0f}s", flush=True)
    orc = pre.Oracle(states, budget=300000)
    cat = []
    for k, level in enumerate(enum(K), 1):
        nn = 0
        for P in level:
            A = names(P)
            if any(pre.subsumes(C, A) for C in cat):
                continue
            if orc.occurs(A) is None:
                cat.append(tuple(A))
                nn += 1
                print(f"+ k={k}: {pre.show(A)}", flush=True)
        print(f"# k={k}: {len(level)} canonical patterns, {nn} new minimal never-occurring; timeouts {orc.timeouts}; "
              f"{time.time()-t0:.0f}s", flush=True)
    json.dump([list(map(list, c)) for c in cat], open(out, "w"))
    print(f"# catalogue: {len(cat)} patterns -> {out}")


def smallest_core(D, orc, kmax=4):
    """smallest connected sub-pattern of D (by atom count) that never occurs on the sample (bottom-up)"""
    D = list(D)
    seen = set()
    level = [(i,) for i in range(len(D))]
    for k in range(1, min(kmax, len(D)) + 1):
        for idx in level:
            sub = [D[i] for i in idx]
            if orc.occurs(sub) is None:
                return tuple(sorted(sub))
        nxt = set()
        for idx in level:
            vs = {v for i in idx for v in D[i]}
            for j in range(len(D)):
                if j not in idx and vs & set(D[j]):
                    t = tuple(sorted(idx + (j,)))
                    if t not in seen:
                        seen.add(t)
                        nxt.add(t)
        level = sorted(nxt)
    return None


def close(catf, maxw, nstates, seed, targets, secs=120, tlimit=1500, targets_only=False):
    t0 = time.time()
    cat = [tuple(map(tuple, c)) for c in json.load(open(catf))]
    states = pre.ga_sample(secs, seed, nstates)
    print(f"# catalogue {len(cat)}; sample {len(states)} states; {time.time()-t0:.0f}s", flush=True)
    orc = pre.Oracle(states, budget=300000)
    F = pre.Fresh()
    work = [] if targets_only else [(f"C{i}", c) for i, c in enumerate(cat)]
    for nm in targets:
        for i, c in enumerate(pre.target(nm, F)):
            work.append((f"{nm}.{i}", pre.normalize(c)))
    stats = collections.Counter()
    newcores = {}
    for kn, K in work:
        if time.time() - t0 > tlimit:
            print("# time limit", flush=True)
            break
        bad = 0
        for W in pre.wsets(K, maxw):
            for D in pre.preimage(K, W, F):
                stats["pre"] += 1
                if any(pre.subsumes(C, D) for C in cat) or pre.subsumes(K, D):
                    stats["subsumed"] += 1
                    continue
                if any(pre.subsumes(C, D) for C in newcores):
                    stats["subsumed-new"] += 1
                    continue
                bad += 1
                occ = orc.occurs(D)
                if occ is not None:
                    occp = orc.occurs(D, pending=True)
                    kind = "VIOLATION" if occp is not None else "needs-pending"
                    stats[kind] += 1
                    print(f"!! {kind} {kn} W={sorted(W)}: {pre.show(D)}  e.g. state {(occp or occ)[0]}", flush=True)
                    continue
                core = smallest_core(D, orc)
                stats["new-core" if core else "no-small-core"] += 1
                if core:
                    newcores[core] = (kn, sorted(W))
                print(f"-- {kn} W={sorted(W)}: {pre.show(D)}\n   core: {pre.show(core) if core else None}", flush=True)
        print(f"# {kn}: {pre.show(K)}  -> {bad} unsubsumed ({time.time()-t0:.0f}s)", flush=True)
    print(f"# stats {dict(stats)}; new cores {len(newcores)}; oracle timeouts {orc.timeouts}")
    for c, o in newcores.items():
        print(f"NEWCORE {o}: {pre.show(c)}")


def validate(catf, secs, seed, out):
    """each catalogue pattern: does it occur, or is it one step away (a single-position pre-image conjunct occurs with
    $a*$b undefined)?  Writes the false ones (index, reason, state) to OUT as they are found."""
    t0 = time.time()
    cat = [tuple(map(tuple, c)) for c in json.load(open(catf))]
    F = pre.Fresh()
    pres = []
    for c in cat:
        pc = []
        for W in pre.wsets(c, 2):
            pc.extend(pre.preimage(c, W, F))
        pres.append(pc)
    live = set(range(len(cat)))
    ns = 0
    fo = open(out, "a")
    while time.time() - t0 < secs and live:
        st = pre.ga_sample(20, seed, 25)
        seed = int(st[-1].label) + 1 if st else seed + 25
        for S in st:
            ns += 1
            for i in sorted(live):
                try:
                    hit = pre.match(S, list(cat[i]), budget=300000)
                except TimeoutError:
                    hit = None
                why = "occurs" if hit is not None else None
                if why is None:
                    for D in pres[i]:
                        try:
                            m = pre.match(S, list(D), budget=300000,
                                          accept=lambda e: e.get(pre.PA) is None or e.get(pre.PB) is None
                                          or (e[pre.PA], e[pre.PB]) not in S.T)
                        except TimeoutError:
                            m = None
                        if m is not None:
                            why = "one-step"
                            break
                if why:
                    live.discard(i)
                    fo.write(f"{i}\t{why}\t{S.label}\t{pre.show(cat[i])}\n")
                    fo.flush()
    fo.write(f"# states {ns}; live {len(live)} of {len(cat)}; {time.time()-t0:.0f}s\n")
    fo.close()


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "enum":
        for k, lv in enumerate(enum(int(sys.argv[2])), 1):
            print(k, len(lv))
    elif cmd == "mine":
        mine(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5],
             float(sys.argv[6]) if len(sys.argv) > 6 else 120)
    elif cmd == "close":
        close(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6:])
    elif cmd == "tclose":   # targets only; catalogue used for subsumption
        close(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6:], tlimit=3000,
              targets_only=True)
    elif cmd == "validate":
        validate(sys.argv[2], float(sys.argv[3]), int(sys.argv[4]), sys.argv[5])


def tclose2(targets, maxw, nstates, seed, extra_json=None, secs=120, tlimit=3000, core_k=4):
    """v2: known = base patterns + families (+ validated catalogue); W pruned by the creation-time invariants;
    targets: family names or PAT:... ; reports unsubsumed pre-image conjuncts per (target conjunct, W)"""
    t0 = time.time()
    F = pre.Fresh()
    known = pre.known_patterns(F, extra_json)
    states = pre.ga_sample(secs, seed, nstates)
    print(f"# known {len(known)}; sample {len(states)} states; {time.time()-t0:.0f}s", flush=True)
    orc = pre.Oracle(states, budget=300000)
    stats = collections.Counter()
    for tn in targets:
        conjs = pre.family(tn, F) if tn in pre.FAMS2 else pre.target(tn, F)
        for ci, c in enumerate(conjs):
            K = pre.normalize(c)
            for W in pre.wsets(K, maxw):
                if time.time() - t0 > tlimit:
                    print("# time limit", flush=True)
                    print(f"# stats {dict(stats)}")
                    return
                why = pre.age_pruned(K, W)
                if why:
                    stats["W pruned " + why] += 1
                    continue
                for D in pre.preimage(K, W, F):
                    stats["pre"] += 1
                    sub = next((n for n, C in known.items() if pre.subsumes(C, D)), None)
                    if sub:
                        stats["subsumed"] += 1
                        continue
                    occ = orc.occurs(D)
                    if occ is not None:
                        occp = orc.occurs(D, pending=True)
                        kind = "VIOLATION" if occp is not None else "needs-pending"
                        stats[kind] += 1
                        print(f"!! {kind} {tn}.{ci} W={sorted(W)}: {pre.show(D)}", flush=True)
                        continue
                    core = smallest_core(D, orc, kmax=core_k)
                    stats["open+core" if core else "open-nocore"] += 1
                    print(f"-- {tn}.{ci} W={sorted(W)} ({len(D)} atoms) core: {pre.show(core) if core else None}", flush=True)
            print(f"# {tn}.{ci} done ({time.time()-t0:.0f}s) {dict(stats)}", flush=True)
    print(f"# stats {dict(stats)}; oracle timeouts {orc.timeouts}")


if __name__ == "__main__" and sys.argv[1] == "tclose2":
    tclose2(sys.argv[5:], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
