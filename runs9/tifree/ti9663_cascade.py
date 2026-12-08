"""Cascade lemma test for the lazy TI greedy of E9663.  Every fresh definition f(p) = l (new letter l) starts a
cascade (one propagate() call).  For every point W forced in that cascade: does W contain the new letter l (as l or
l^-1)?  If not, W is an OLD word: was it already defined (then it must agree, else conflict) or undefined?
  python ti9663_cascade.py SEED MAXPOINTS"""
import json, random, sys, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

seed, maxp = int(sys.argv[1]), int(sys.argv[2])
rng = random.Random(seed)
M = T.TI9663()
state = {"letter": None, "cascade": 0}
stats = collections.Counter()
examples = []
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"

orig_define = M.define


def define(t, v, why):
    if why[0] in ("psi", "drive") and state["letter"] is not None:
        l = state["letter"]
        has = any(abs(a) == l for a in t)
        old_def = t in M.F
        key = ("contains_new" if has else "old_word") + ("/defined" if old_def else "/undefined")
        stats[key] += 1
        if not has and len(examples) < 8:
            examples.append("letter g%d: forced %s -> %s (%s)" % (l, w(t), w(v), "already defined" if old_def else "undefined"))
    orig_define(t, v, why)


M.define = define
orig_val = M.val


def val(t):
    if t not in M.F:
        l = M.ngen + 1
        state["letter"] = l
        M.define(t, M.fresh(), ("fresh",))
        M.propagate()
        state["letter"] = None
    return M.F[t]


M.val = val
while len(M.F) <= maxp and not M.conflicts:
    pool = list(set(list(M.F) + list(M.F.values()) + [()]))
    for _ in range(500):
        state["letter"] = None
        drive(M, rng.choice(pool), rng.choice(pool))
        if M.conflicts or len(M.F) > maxp:
            break
print(json.dumps({"seed": seed, "points": len(M.F), "forced": M.nforced, "conflicts": len(M.conflicts),
                  "cascade_forcings": dict(stats)}))
for e in examples:
    print(" ", e)
