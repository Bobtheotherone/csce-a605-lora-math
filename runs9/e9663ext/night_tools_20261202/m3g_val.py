"""Validation of st_M3G (and st_K2) at scale with three drive styles (agent-derived tool, 2026-12-02, clock ~10:33):
  drive : pateval.drive (pool drive with law-instance completion), 300-3000 steps
  adv   : advval's perturbed order (with probability PADV the next pair is a random walk from the pool), 1500-4000
  fuzz  : fuzz_ga2-style pools (8-40 elements, recent 0-40), 2000-4000 steps
GA products are never redefined, so scanning the FINAL state finds every configuration that ever existed.
  python3 m3g_val.py LABDIR SECONDS SEED0
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import os
import random
import sys
import time

LAB = sys.argv[1]
sys.path.insert(0, LAB)
sys.path.insert(0, os.path.join(LAB, "runs9", "e9663ext"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pateval as PE  # noqa: E402
from p9 import greedy9663 as G  # noqa: E402
import m3g_fast as M  # noqa: E402


def walk(g, rnd, pool):
    x = rnd.choice(pool)
    for _ in range(rnd.choice([0, 1, 1, 2, 2, 3])):
        y = rnd.choice(pool)
        v = g.T.get((x, y)) if rnd.random() < 0.5 else g.T.get((y, x))
        if v is not None:
            x = v
    return x


def advdrive(g, rnd, steps, pool_small, recent, pdrive, padv):
    for _ in range(steps):
        n = g.n
        pool = list(range(min(n, pool_small))) + (list(range(max(0, n - recent), n)) if recent else [])
        r = rnd.random()
        if r < padv:
            g.step(walk(g, rnd, pool), walk(g, rnd, pool))
        elif r < padv + (1 - padv) * pdrive:
            x, y, z = rnd.choice(pool), rnd.choice(pool), rnd.choice(pool)
            g.step(z, y); p1 = g.T[(z, y)]; g.step(x, y); p2 = g.T[(x, y)]
            g.step(x, p2); p3 = g.T[(x, p2)]; g.step(p1, p3); p4 = g.T[(p1, p3)]; g.step(y, p4)
        else:
            g.step(rnd.choice(pool), rnd.choice(pool))


def k2(g):
    T = g.T
    for (Y, C), Q in list(T.items()):
        U = T.get((C, Q))
        if U is None:
            continue
        S = T.get((U, Y))
        if S is None:
            continue
        for Z, P in list(g.right[S].items()):
            if T.get((Z, P)) == U:
                return True
    return False


def main():
    secs, seed = float(sys.argv[2]), int(sys.argv[3])
    s0 = seed
    hits = collections.Counter()
    ex = {}
    kinds = collections.Counter()
    t0 = time.time()
    PE.DEADLINE[0] = t0 + secs
    steps_total = 0
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed)
            kind = rnd.choice(["drive", "adv", "adv", "fuzz"])
            g = G.GA(rnd.choice([2, 2, 3, 4]))
            try:
                if kind == "drive":
                    st = rnd.choice([300, 800, 1500, 3000])
                    PE.drive(g, rnd, st, rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]),
                             rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0]))
                elif kind == "adv":
                    st = rnd.choice([1500, 4000])
                    advdrive(g, rnd, st, rnd.choice([6, 10, 14]), rnd.choice([0, 10, 25]), rnd.choice([0.3, 0.6, 0.9]),
                             rnd.choice([0.1, 0.3, 0.5]))
                else:
                    st = rnd.choice([2000, 4000])
                    advdrive(g, rnd, st, rnd.choice([8, 14, 24, 40]), rnd.choice([0, 10, 40]), rnd.choice([0.2, 0.5, 0.8]), 0.0)
            except G.Conflict:
                seed += 1
                kinds["conflict"] += 1
                continue
            kinds[kind] += 1
            steps_total += st
            f = M.scan(g)
            if k2(g):
                f.add("K2")
            for k in f:
                hits[k] += 1
                ex.setdefault(k, (seed, kind))
            seed += 1
    except PE.Deadline:
        pass
    print(f"seeds {s0}..{seed}; states {dict(kinds)}; drive steps {steps_total}", flush=True)
    for k in ("G3", "G3v", "G3x", "G3vx", "K2", "CTL"):
        print(f"{hits[k]:7d}  {k}   first {ex.get(k)}", flush=True)


if __name__ == "__main__":
    main()
