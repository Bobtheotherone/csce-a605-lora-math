"""runs9/tifree/ti9663_stress.py (2026-12-03 14:1x): stress test of the CASCADE LEMMA for the lazy TI greedy of E9663
on a free group, under several schedules.  Agent-derived, exploratory (evidence, not proof).
Cascade = the propagate() after one fresh definition f(p) = l (new letter l).  Per forcing: roles of the new data
(t = z^-1, x, a = f(x^-1), q), whether W contains l, whether W was defined before.  Conflicts are fatal.
Modes:  random  pool = points and values;  deep  pool also gets random group words (products of 2-3 pool elements);
        adv     before each drive, query f at words that look like future forced points (d*v for d in Col and a value
                v, inverse letters, x^-1 W for forced W -> x);  level  all pairs of the current set per round.
  python ti9663_stress.py MODE SEED MAXPOINTS OUT.json"""
import json, random, sys, time, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

mode, seed, maxp, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
rng = random.Random(seed)
M = T.TI9663()
st = {"letter": None, "n": 0}
csize = collections.Counter()
roles = collections.Counter()
contains = collections.Counter()
ex = {}
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"


def has(p, l):
    return any(abs(a) == l for a in p)


orig_force = M.force


def force(d, x, q):
    l = st["letter"]
    P = mul(d, M.F[q])
    if l is not None:
        t = M.Col[d]
        a = M.F.get(inv(x))
        tags = []
        if has(t, l) or has(M.F[t], l): tags.append("t")
        if has(x, l): tags.append("x")
        if a is not None and (has(a, l) or has(M.F.get(a, ()), l)): tags.append("a")
        if has(q, l) or has(M.F[q], l): tags.append("q")
        key = "+".join(tags) or "none"
        roles[key] += 1
        c = ("new" if has(P, l) else "OLD") + ("/defined" if P in M.F else "/undef")
        contains[c] += 1
        if (key, c) not in ex:
            ex[(key, c)] = "W=%s -> %s [l=g%d d=%s q=%s f(q)=%s]" % (w(P)[:80], w(x)[:60], l, w(d)[:60], w(q)[:40],
                                                                     w(M.F[q])[:40])
        st["n"] += 1
    else:
        contains["outside_cascade"] += 1
    orig_force(d, x, q)


M.force = force


def val(t):
    if t not in M.F:
        st["letter"] = M.ngen + 1
        st["n"] = 0
        M.define(t, M.fresh(), ("fresh",))
        M.propagate()
        csize[st["n"]] += 1
        st["letter"] = None
    return M.F[t]


M.val = val
driven = []
forced_pts = []
t0 = time.time()
elems = [()]


def stop():
    return bool(M.conflicts) or len(M.F) > maxp


while not stop():
    if mode == "level":
        cur = list(elems)
        for x in cur:
            for z in cur:
                drive(M, x, z); driven.append((x, z))
                if stop(): break
            if stop(): break
        s = set(elems)
        for p in list(M.F) + list(M.F.values()):
            if p not in s:
                s.add(p); elems.append(p)
        continue
    pool = list(set(list(M.F) + list(M.F.values()) + [()]))
    for _ in range(300):
        if mode == "deep" and rng.random() < 0.5:
            k = rng.randint(2, 3)
            u = ()
            for _ in range(k):
                v = rng.choice(pool)
                u = mul(u, v if rng.random() < 0.5 else inv(v))
            x = u
        else:
            x = rng.choice(pool)
        z = rng.choice(pool)
        if mode == "adv":
            r = rng.random()
            if r < 0.3 and M.Col:
                d = rng.choice(list(M.Col)); v = rng.choice(pool); M.val(mul(d, M.F.get(v, v)))
            elif r < 0.5 and M.ngen:
                M.val((-rng.randint(1, M.ngen),))
            elif r < 0.7:
                fp = [p for p in rng.sample(pool, min(20, len(pool))) if M.why.get(p, ("",))[0] in ("psi", "drive")]
                if fp:
                    p = fp[0]; M.val(mul(inv(M.F[p]), p))
        if mode == "adv2":
            # aim at the hand-derived danger configuration (case 2): c in Col, y = f(c^-1), query y^-1 EARLY,
            # keep values undefined for a while, query (c y) and (c y)^-1, then query old undefined values
            r = rng.random()
            cols = list(M.Col)
            if r < 0.25 and cols:
                c = rng.choice(cols); y = M.F.get(inv(c))
                if y is not None:
                    M.val(inv(y)); M.val(mul(c, y)); M.val(inv(mul(c, y)))
            elif r < 0.5:
                vals = [v for v in rng.sample(pool, min(40, len(pool))) if v not in M.F]
                if vals:
                    M.val(vals[0])
            if stop(): break
        drive(M, x, z); driven.append((x, z))
        if stop(): break


def pr(a, b):
    v = M.F.get(mul(inv(a), b))
    return None if v is None else mul(a, v)


def law_e(x, z):
    xe = pr(x, ()); xxe = pr(x, xe) if xe is not None else None; ze = pr(z, ())
    if xxe is None or ze is None: return None
    ww = pr(ze, xxe)
    if ww is None: return None
    r = pr((), ww)
    return None if r is None else r == x


lc = collections.Counter(law_e(x, z) for x, z in rng.sample(driven, min(20000, len(driven))))
res = {"mode": mode, "seed": seed, "points": len(M.F), "letters": M.ngen, "forced": M.nforced,
       "conflicts": len(M.conflicts), "cascade_sizes": {str(k): v for k, v in sorted(csize.items())},
       "roles": dict(roles), "contains": dict(contains), "law_check": {str(k): v for k, v in lc.items()},
       "secs": round(time.time() - t0, 1), "examples": {"%s|%s" % k: v for k, v in ex.items()},
       "conflict_list": [json.loads(json.dumps(c, default=str)) for c in M.conflicts[:3]]}
json.dump(res, open(out, "w"), indent=1)
print(json.dumps({k: res[k] for k in ("mode", "seed", "points", "forced", "conflicts", "cascade_sizes", "contains",
                                      "law_check", "secs")}))
