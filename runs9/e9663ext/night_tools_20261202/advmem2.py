"""Member validation at scale (for the VMs): every member evaluated at every fresh step; drives with widely varied
parameters, with lx_up-type adverse pairs inserted (probability PADV per seed).  Records the first seeds per member.
  python advmem2.py FORMS SECONDS SEED0 SEEDSTEP PADV
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
from pathlib import Path
import pateval as PE
from p9 import greedy9663 as G
from l2check import find_cfgs


def main():
    path, secs, seed, sstep, padv = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
    forms, skipped = {}, []
    for line in Path(path).read_text().splitlines():
        if not line.strip() or line.startswith("#"): continue
        nm, f = line.split("\t", 1)
        try: forms[nm] = PE.parse(f)
        except Exception: skipped.append(nm)
    stats = collections.Counter(); seeds = collections.defaultdict(list); t0 = time.time(); s0 = seed; PE.DEADLINE[0] = t0 + secs
    nseeds = 0
    try:
        while time.time() - t0 < secs:
            before = {nm: stats[nm] for nm in forms}
            rnd = random.Random(seed); g = PE.H(rnd.choice([2, 2, 3, 4]), forms, stats)
            ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
            try:
                if rnd.random() < padv:
                    PE.drive(g, rnd, rnd.choice([300, 800, 1500, 3000]), ps, rc, pd)
                    for r in range(rnd.choice([4, 8, 16])):
                        cf = find_cfgs(g)
                        if not cf: break
                        C, A0, B0, X2, Y2, F = rnd.choice(cf)
                        g.step(C, F); g.step(A0, B0); stats["adverse pairs"] += 1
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
    print(f"seeds {s0}..{seed} step {sstep} ({nseeds}), fresh steps {stats['steps']}, adverse pairs {stats['adverse pairs']}, conflicts {stats['CONFLICT']}, skipped {skipped}")
    for nm in forms:
        if stats[nm]: print(f"VIOL {stats[nm]:8d}  {nm}  ex {stats.get('ex_' + nm, '')}  seeds {seeds[nm]}")
    print("members with 0 violations:", sum(1 for nm in forms if not stats[nm]), "of", len(forms))


if __name__ == "__main__":
    main()
