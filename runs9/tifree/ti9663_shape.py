"""How does a forced value f(P) relate to P?  For each forced point: k = letters of P not in the common prefix with
f(P), j = letters of f(P) after the common prefix: f(P) = P[:-k] . (j letters).  Distribution per forcing type, and
the k=1 'last letter' relation.  python ti9663_shape.py SEED MAXPOINTS"""
import json, random, sys, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

seed, maxp = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
M = T.TI9663()
rec = {}
orig_force = M.force


def force(d, x, q):
    P = mul(d, M.F[q])
    rec.setdefault(P, (d, x, q))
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
    return "U" if w is None else ("f" if w[0] == "fresh" else "F")


def cp(a, b):
    i = 0
    while i < len(a) and i < len(b) and a[i] == b[i]:
        i += 1
    return i


dist = collections.Counter()
ex = collections.defaultdict(list)
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"
for P, v in M.F.items():
    if M.why[P][0] == "fresh":
        continue
    c = cp(P, v)
    k, j = len(P) - c, len(v) - c
    if P in rec:
        d, x, q = rec[P]
        a = M.F.get(inv(x))
        typ = "t%s x%s a%s" % (kind(M.Col[d]), kind(inv(x)), kind(a) if a is not None else "U")
    else:
        typ = "drive"
    dist[(typ, k, j)] += 1
    if len(ex[(typ, k, j)]) < 2:
        ex[(typ, k, j)].append("P=%s -> %s" % (w(P), w(v)))
print(json.dumps({"points": len(M.F), "forced": M.nforced, "conflicts": len(M.conflicts)}))
for key, n in dist.most_common(40):
    print("%-14s k=%d j=%d  %5d   %s" % (key[0], key[1], key[2], n, " | ".join(ex[key])))
