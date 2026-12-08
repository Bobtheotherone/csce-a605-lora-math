"""Cascade shapes for the lazy TI greedy of E9663: per cascade (fresh letter l), the number of forcings, and per
forcing: which datum carries l (t = z^-1, x^-1, a = f(x^-1), q) and the shape of W relative to l (positions of l^+-1
in W).  python ti9663_cshape.py SEED MAXPOINTS"""
import json, random, sys, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

seed, maxp = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
M = T.TI9663()
state = {"letter": None, "n": 0}
csize = collections.Counter()
shapes = collections.Counter()
ex = {}
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"


def has(p, l):
    return any(abs(a) == l for a in p)


def lshape(p, l):
    return "".join("L" if a == l else ("l" if a == -l else ".") for a in p)


orig_force = M.force


def force(d, x, q):
    l = state["letter"]
    if l is not None:
        t = M.Col[d]
        a = M.F.get(inv(x))
        tags = []
        if has(t, l) or has(M.F[t], l): tags.append("t")
        if has(x, l): tags.append("x")
        if a is not None and (has(a, l) or has(M.F.get(a, ()), l)): tags.append("a")
        if has(q, l) or has(M.F[q], l): tags.append("q")
        P = mul(d, M.F[q])
        sh = lshape(P, l)
        # compress the shape: keep only L/l marks and the count of other letters between them
        comp = []
        run = 0
        for ch in sh:
            if ch == ".":
                run += 1
            else:
                if run: comp.append(str(min(run, 3)) if run < 3 else "*")
                run = 0
                comp.append(ch)
        if run: comp.append(str(run) if run < 3 else "*")
        key = ("+".join(tags) or "none", "".join(comp))
        shapes[key] += 1
        if key not in ex:
            ex[key] = "W=%s -> %s  [l=g%d, d=%s, q=%s f(q)=%s]" % (w(P), w(x), l, w(d), w(q), w(M.F[q]))
        state["n"] += 1
    orig_force(d, x, q)


M.force = force


def val(t):
    if t not in M.F:
        state["letter"] = M.ngen + 1
        state["n"] = 0
        M.define(t, M.fresh(), ("fresh",))
        M.propagate()
        csize[state["n"]] += 1
        state["letter"] = None
    return M.F[t]


M.val = val
while len(M.F) <= maxp and not M.conflicts:
    pool = list(set(list(M.F) + list(M.F.values()) + [()]))
    for _ in range(500):
        drive(M, rng.choice(pool), rng.choice(pool))
        if M.conflicts or len(M.F) > maxp:
            break
print(json.dumps({"seed": seed, "points": len(M.F), "forced": M.nforced, "conflicts": len(M.conflicts),
                  "cascade_sizes": dict(sorted(csize.items()))}))
for k, n in shapes.most_common(30):
    print("%-8s %-14s %5d  %s" % (k[0], k[1], n, ex[k]))
