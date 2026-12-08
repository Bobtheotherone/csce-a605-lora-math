"""Cascade analysis for the lazy TI greedy of E23357 on a free group (tigreedy.TI): per fresh letter l, every forced
point - does it contain l, was it defined before?  Schedules: random driven instances (y, z) (x = e by TI).
Also a direct law check at x = e on driven pairs.   python ti23357_stress.py MODE SEED MAXPOINTS"""
import sys, random, json, collections
import tigreedy as TG
from tigreedy import mul, inv

mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = TG.TI()
st = {"l": None, "n": 0}
cnt = collections.Counter()
csize = collections.Counter()
ex = []
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"
orig_define = M.define


def define(t, v, why):
    l = st["l"]
    if why[0] != "fresh" and l is not None:
        has = any(abs(a) == l for a in t)
        k = ("new" if has else "OLD") + ("/defined" if t in M.F else "/undef")
        cnt[k] += 1
        st["n"] += 1
        if not has and len(ex) < 6:
            ex.append("l=g%d forced %s -> %s %s" % (l, w(t)[:70], w(v)[:50], k))
    elif why[0] != "fresh":
        cnt["outside"] += 1
    orig_define(t, v, why)


M.define = define


def val(t):
    if t not in M.F:
        st["l"] = M.ngen + 1
        st["n"] = 0
        M.define(t, M.fresh(), ("fresh",))
        M.propagate()
        csize[st["n"]] += 1
        st["l"] = None
    return M.F[t]


def drive(y, z):
    ye = mul(y, val(inv(y)))
    P = mul(ye, val(mul(inv(ye), y)))
    yz = mul(y, val(mul(inv(y), z)))
    Q = val(yz)
    r = mul(inv(P), Q)
    if r in M.F:
        if M.F[r] != inv(P):
            M.conflicts.append({"drive": r, "old": M.F[r], "new": inv(P)})
    else:
        st["l"] = None
        M.define(r, inv(P), ("drive",))
        M.propagate()


driven = []
while not M.conflicts and len(M.F) <= maxp:
    pool = list(set(list(M.F) + list(M.F.values()) + [()]))
    for _ in range(300):
        y, z = rng.choice(pool), rng.choice(pool)
        drive(y, z); driven.append((y, z))
        if M.conflicts or len(M.F) > maxp: break


def pr(a, b):
    v = M.F.get(mul(inv(a), b))
    return None if v is None else mul(a, v)


def law_e(y, z):  # e = ((y*e)*y)*(e*(y*z))
    ye = pr(y, ()); P = pr(ye, y) if ye is not None else None
    yz = pr(y, z); Q = pr((), yz) if yz is not None else None
    if P is None or Q is None: return None
    r = pr(P, Q)
    return None if r is None else r == ()


lc = collections.Counter(law_e(y, z) for y, z in rng.sample(driven, min(20000, len(driven))))
print(json.dumps({"mode": mode, "seed": seed, "points": len(M.F), "letters": M.ngen, "forced": M.nforced,
                  "conflicts": len(M.conflicts), "cascade_sizes": {str(k): v for k, v in sorted(csize.items())},
                  "forcings": dict(cnt), "law": {str(k): v for k, v in lc.items()}}))
for e in ex: print("  ", e)
for c in M.conflicts[:2]: print(json.dumps(c, default=str)[:600])
