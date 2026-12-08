"""ti9663_types2: driven random-schedule run of ti9663; then
 (1) DIRECT law check at y = e (TI reduces every instance to y = e) on all driven pairs and on random pairs of the
     touched set (only fully defined instances count);
 (2) forcing types (t, x^-1, a, q kinds), and a dump of the cancellation cases.
  python ti9663_types2.py SEED MAXPOINTS NRANDOM"""
import json, random, sys, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

seed, maxp, nrand = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = T.TI9663()
rec = []
orig_force = M.force


def force(d, x, q):
    rec.append((d, x, q))
    orig_force(d, x, q)


M.force = force
driven = []
while len(M.F) <= maxp and not M.conflicts:
    pool = list(set(list(M.F) + list(M.F.values()) + [()]))
    for _ in range(500):
        x, z = rng.choice(pool), rng.choice(pool)
        drive(M, x, z)
        driven.append((x, z))
        if M.conflicts or len(M.F) > maxp:
            break


def pr(a, b):
    v = M.F.get(mul(inv(a), b))
    return None if v is None else mul(a, v)


def law_e(x, z):
    """x = e*((z*e)*(x*(x*e)))"""
    xe = pr(x, ())
    if xe is None: return None
    xxe = pr(x, xe)
    ze = pr(z, ())
    if xxe is None or ze is None: return None
    w = pr(ze, xxe)
    if w is None: return None
    r = pr((), w)
    if r is None: return None
    return r == x


def kind(p):
    w = M.why.get(p)
    return "U" if w is None else ("f" if w[0] == "fresh" else "F")


res = collections.Counter()
for x, z in driven:
    res[("driven", law_e(x, z))] += 1
touched = list(set(M.F) | set(M.F.values()))
for _ in range(nrand):
    res[("random", law_e(rng.choice(touched), rng.choice(touched)))] += 1
print(json.dumps({"seed": seed, "points": len(M.F), "forced": M.nforced, "conflicts": len(M.conflicts),
                  "law": {"%s:%s" % k: v for k, v in res.items()}}))
types = collections.Counter()
cases = []
for d, x, q in rec:
    t = M.Col[d]
    a = M.F.get(inv(x))
    types["t%s x%s a%s q%s" % (kind(t), kind(inv(x)), kind(a) if a is not None else "U", kind(q))] += 1
    P = mul(d, M.F[q])
    if len(P) < len(d) + len(M.F[q]):
        cases.append((d, x, q, P, t))
print("types:", dict(types.most_common()))
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"
for d, x, q, P, t in cases[:6]:
    print("CANCEL P=%s  d=%s (t=%s %s)  q=%s (%s) f(q)=%s  x=%s (x^-1 %s)" % (
        w(P), w(d), w(t), kind(t), w(q), kind(q), w(M.F[q]), w(x), kind(inv(x))))
for c in M.conflicts[:2]:
    print(json.dumps(c, default=str)[:900])
