"""The B = w case of st_M3T as a pre-step lemma about a pending pair (a, b) (agent-derived tool, 2026-12-02, ~10:55):
  lm_M3Bw(a, b): there are no Y, Y2 with a*Y = b = a*Y2, a common A in Rt+(Y) and Rt+(Y2), U = a*(Y*a), S = U*Y,
                 U2 = a*(Y2*a), U2 = Z*(Z*S)
(after the step w = a*b, this would be an st_M3T configuration with B = w, XY = XY2 = CU = CU2 = a).
Also K3 = the same without the A-link (C*Y = C*Y2 for any C; Y2 = Y gives K2).
Counts on GA final states: pairs (a, b) with a configuration, split by whether a*b is defined (then st_M3T would
already be violated) or still undefined (a pending pair: the lemma would be false for it).
  python3 m3bw.py LABDIR SECONDS SEED0
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import collections
import os
import random
import sys
import time

LAB = sys.argv[1]
sys.path.insert(0, LAB)
sys.path.insert(0, os.path.join(LAB, "runs9", "e9663ext"))
import pateval as PE  # noqa: E402
from p9 import greedy9663 as G  # noqa: E402


def scan(g):
    T = g.T
    rtp = collections.defaultdict(set)
    for (x, s), v in list(T.items()):
        rtp[s].add(v)
    for (y, x), q in list(T.items()):
        s = T.get((x, q))
        if s is not None:
            rtp[s].add(y)
    res = collections.Counter()
    for a in range(g.n):
        groups = collections.defaultdict(list)          # b -> [Y] with a*Y = b
        for y, b in list(g.left[a].items()):
            groups[b].append(y)
        for b, ys in groups.items():
            info = []
            for y in ys:
                q = T.get((y, a))
                u = T.get((a, q)) if q is not None else None
                s = T.get((u, y)) if u is not None else None
                info.append((y, u, s))
            hit = False
            for (y, u, s) in info:
                if s is None:
                    continue
                zz = {T.get((z, p)) for z, p in list(g.right[s].items())}       # Z*(Z*S)
                for (y2, u2, _) in info:
                    if u2 is not None and u2 in zz:
                        res["K3 (no A-link)"] += 1
                        if y2 == y:
                            res["K3 with Y2 = Y (K2)"] += 1
                        if rtp[y] & rtp[y2]:
                            hit = True
                            break
                if hit:
                    break
            if hit:
                res["a*b defined" if T.get((a, b)) is not None else "a*b UNDEFINED"] += 1
    return res


def main():
    secs, seed = float(sys.argv[2]), int(sys.argv[3])
    s0 = seed
    tot = collections.Counter()
    states = collections.Counter()
    t0 = time.time()
    PE.DEADLINE[0] = t0 + secs
    ns = 0
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed)
            g = G.GA(rnd.choice([2, 2, 3, 4]))
            try:
                PE.drive(g, rnd, rnd.choice([300, 800, 1500, 3000]), rnd.choice([4, 6, 8, 10, 14, 20, 30]),
                         rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0]))
            except G.Conflict:
                seed += 1
                continue
            ns += 1
            r = scan(g)
            for k, v in r.items():
                tot[k] += v
                states[k] += 1
            seed += 1
    except PE.Deadline:
        pass
    print(f"states {ns}; seeds {s0}..{seed}")
    for k in ("a*b defined", "a*b UNDEFINED", "K3 (no A-link)", "K3 with Y2 = Y (K2)"):
        print(f"{tot[k]:7d} pairs in {states[k]:5d} states: {k}")


if __name__ == "__main__":
    main()
