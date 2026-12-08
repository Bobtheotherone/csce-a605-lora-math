"""BALL test of the cascade lemma (exhaustive small configurations, the E23357 lesson): each round FIRST defines f on
every reduced word of length <= L over the K earliest letters (hostile early queries), THEN drives N random pairs and
all pairs among words of length <= 1.  Any later forcing of an already defined OLD word shows up as a conflict.
  python ti9663_ball.py SEED ROUNDS K L N MAXPOINTS"""
import sys, random, json, time, itertools, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

seed, rounds, K, L, N, maxp = [int(a) for a in sys.argv[1:7]]
rng = random.Random(seed)
M = T.TI9663()
t0 = time.time()
M.val(())


def words(k, L):
    syms = [g for a in range(1, k + 1) for g in (a, -a)]
    out = [()]
    frontier = [()]
    for _ in range(L):
        nxt = []
        for w in frontier:
            for s in syms:
                if w and w[-1] == -s:
                    continue
                nxt.append(w + (s,))
        out += nxt
        frontier = nxt
    return out


for r in range(rounds):
    k = min(M.ngen, K)
    ball = words(k, L)
    for w in ball:
        M.val(w)
        if M.conflicts or len(M.F) > maxp: break
    if M.conflicts or len(M.F) > maxp: break
    short = [w for w in ball if len(w) <= 1]
    pool = list(set(list(M.F) + list(M.F.values())))
    for x in short:
        for z in short:
            drive(M, x, z)
    for _ in range(N):
        drive(M, rng.choice(pool), rng.choice(pool))
        if M.conflicts or len(M.F) > maxp: break
    print(json.dumps({"round": r + 1, "k": k, "ball": len(ball), "points": len(M.F), "letters": M.ngen,
                      "forced": M.nforced, "conflicts": len(M.conflicts), "secs": round(time.time() - t0, 1)}),
          flush=True)
    if M.conflicts or len(M.F) > maxp: break
for c in M.conflicts[:3]:
    print(json.dumps(c, default=str)[:1200])
