"""Witness depth of Col elements in large greedy states: d = t^-1 f(t); depth 0 if t is free; if t is forced by
(d', x) then depth(d) = 1 + depth(d') (minimum over recorded witnesses).  Also: how many Col elements are OLD
relative to their witness (contain no letter newer than ... ) - measured as rank(d) < rank(t).
  python ti9663_depth.py MODE SEED MAXPOINTS"""
import sys, random, json, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = T.TI9663()
elems = [()]
while not M.conflicts and len(M.F) <= maxp:
    if mode == "level":
        cur = list(elems)
        for x in cur:
            for z in cur:
                drive(M, x, z)
                if M.conflicts or len(M.F) > maxp: break
            if M.conflicts or len(M.F) > maxp: break
        s = set(elems)
        for p in list(M.F) + list(M.F.values()):
            if p not in s: s.add(p); elems.append(p)
    else:
        pool = list(set(list(M.F) + list(M.F.values()) + [()]))
        for _ in range(300):
            drive(M, rng.choice(pool), rng.choice(pool))
            if M.conflicts or len(M.F) > maxp: break
memo = {}


def depth(d, guard=0):
    if d in memo: return memo[d]
    t = M.Col[d]
    w = M.why[t]
    if w[0] == "fresh" or guard > 50:
        r = 0
    else:
        dp = w[1]
        r = 1 + depth(dp, guard + 1) if dp in M.Col else 99
    memo[d] = r
    return r


rank = lambda u: max((abs(a) for a in u), default=0)
dist = collections.Counter()
gap = collections.Counter()
for d in M.Col:
    k = depth(d)
    dist[k] += 1
    t = M.Col[d]
    gap[min(rank(t) - rank(d), 5) if rank(t) > rank(d) else 0] += 1
print(json.dumps({"mode": mode, "seed": seed, "points": len(M.F), "Col": len(M.Col),
                  "depth_dist": {str(k): v for k, v in sorted(dist.items())},
                  "rank(t)-rank(d) (0 = d at least as new as its witness)": {str(k): v for k, v in sorted(gap.items())}}))
