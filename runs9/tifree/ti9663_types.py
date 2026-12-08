"""Classify the forcings of a driven random-schedule ti9663 run: for each forced point P = d f(q) (value x), the
kinds (FREE = fresh value, FORCED) of t (d = t^-1 f(t)), x^-1, a = f(x^-1), q; plus cancellation lengths.
  python ti9663_types.py SEED MAXPOINTS NTRIP"""
import json, random, sys, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_check import law_check
from ti9663_drive import drive

seed, maxp, ntrip = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = T.TI9663()
rec = []
orig_force = M.force


def force(d, x, q):
    rec.append((d, x, q))
    orig_force(d, x, q)


M.force = force
while len(M.F) <= maxp and not M.conflicts:
    pool = list(set(list(M.F) + list(M.F.values()) + [()]))
    for _ in range(500):
        drive(M, rng.choice(pool), rng.choice(pool))
        if M.conflicts or len(M.F) > maxp:
            break


def kind(p):
    w = M.why.get(p)
    if w is None:
        return "U"
    return "f" if w[0] == "fresh" else "F"


types = collections.Counter()
canc = collections.Counter()
for d, x, q in rec:
    t = M.Col[d]
    a = M.F.get(inv(x))
    key = "t%s x%s a%s q%s" % (kind(t), kind(inv(x)), kind(a) if a is not None else "U", kind(q))
    types[key] += 1
    P = mul(d, M.F[q])
    canc[(len(d) + len(M.F[q]) - len(P)) // 2] += 1
full, bad = law_check(M, set(M.F) | set(M.F.values()), ntrip, rng)
print(json.dumps({"seed": seed, "points": len(M.F), "forced": M.nforced, "conflicts": len(M.conflicts),
                  "law_full": full, "law_bad": bad}))
print("types (t, x^-1, a=f(x^-1), q: f=fresh F=forced):")
for k, v in types.most_common():
    print("  %-22s %d" % (k, v))
print("cancellation in P = d f(q) (letters cancelled):", dict(sorted(canc.items())))
for c in M.conflicts[:2]:
    print(json.dumps(c, default=str)[:900])
