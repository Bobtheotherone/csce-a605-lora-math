"""advmem2 + a second adverse mode (lx_rt type): when a pending (A0,B0) has Y1, Y2 in Y(A0,B0) with x1 != x2, process
(Y2,x2) if undefined, then (x1, Y2*x2) if undefined, then (A0,B0).  Both adverse modes are tried after every chunk.
  python advmem3.py FORMS SECONDS SEED0 SEEDSTEP PADV
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
from pathlib import Path
import pateval as PE
from p9 import greedy9663 as G
from l2check import find_cfgs
dd = collections.defaultdict


def find_rt2(g):
    T = g.T; up = dd(set)
    for (c, x), q in T.items():
        s = T.get((x, q))
        if s is not None: up[s].add(c)
    finv = dd(list)
    for (x, s), p in T.items():
        f = T.get((x, p))
        if f is not None: finv[f].append((s, x))
    out = []
    for B0, lst in finv.items():
        if len({x for s, x in lst}) < 2: continue
        for (Y1, X1) in lst:
            for (Y2, X2) in lst:
                if X1 == X2: continue
                for A0 in (set(g.right[Y1].values()) | up.get(Y1, set())) & (set(g.right[Y2].values()) | up.get(Y2, set())):
                    if (A0, B0) not in T: out.append((A0, B0, Y1, X1, Y2, X2))
    return out


def main():
    path, secs, seed, sstep, padv = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
    forms, skipped = {}, []
    for line in Path(path).read_text().splitlines():
        if not line.strip() or line.startswith("#"): continue
        nm, f = line.split("\t", 1)
        try: forms[nm] = PE.parse(f)
        except Exception: skipped.append(nm)
    stats = collections.Counter(); seeds = dd(list); t0 = time.time(); s0 = seed; PE.DEADLINE[0] = t0 + secs; nseeds = 0
    try:
        while time.time() - t0 < secs:
            before = {nm: stats[nm] for nm in forms}
            rnd = random.Random(seed); g = PE.H(rnd.choice([2, 2, 3, 4]), forms, stats)
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                if rnd.random() < padv:
                    PE.drive(g, rnd, rnd.choice([300, 800, 1500, 3000]), ps, rc, pd)
                    for r in range(rnd.choice([4, 8, 16])):
                        cf = find_rt2(g)
                        if cf:
                            A0, B0, Y1, X1, Y2, X2 = rnd.choice(cf)
                            g.step(Y2, X2); F = g.T[(Y2, X2)]; g.step(X1, F); g.step(A0, B0); stats["rt-adverse triples"] += 1
                        cf = find_cfgs(g)
                        if cf:
                            C, A0, B0, X2, Y2, F = rnd.choice(cf)
                            g.step(C, F); g.step(A0, B0); stats["up-adverse pairs"] += 1
                        PE.drive(g, rnd, rnd.choice([10, 30, 60, 100]), ps, rc, pd)
                else:
                    PE.drive(g, rnd, rnd.choice([500, 1500, 3000, 6000]), ps, rc, pd)
            except G.Conflict as e:
                stats["CONFLICT"] += 1; seeds["CONFLICT"].append(seed)
            for nm in forms:
                if stats[nm] > before[nm] and len(seeds[nm]) < 5: seeds[nm].append(seed)
            seed += sstep; nseeds += 1
    except PE.Deadline:
        pass
    print(f"seeds {s0}..{seed} step {sstep} ({nseeds}), fresh steps {stats['steps']}, adverse pairs {stats['up-adverse pairs']}, rt-adverse {stats['rt-adverse triples']}, conflicts {stats['CONFLICT']}, skipped {skipped}")
    for nm in forms:
        if stats[nm]: print(f"VIOL {stats[nm]:8d}  {nm}  ex {stats.get('ex_' + nm, '')}  seeds {seeds[nm]}")
    print("members with 0 violations:", sum(1 for nm in forms if not stats[nm]), "of", len(forms))


if __name__ == "__main__":
    main()
