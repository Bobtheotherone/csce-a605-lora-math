"""When a cascade (new letter l) adds a Col element d = t^-1 f(t): does d contain l?  If not (an OLD word), was it
already in Col?  If it is new to Col, how many old m_x give q = d^-1 m_x in D (each would force an OLD point)?
  python ti9663_colold.py MODE SEED MAXPOINTS"""
import sys, random, json, collections
import ti9663 as T
from ti9663 import mul, inv
from ti9663_drive import drive

mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = T.TI9663()
st = {"l": None}
cnt = collections.Counter()
ex = []
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"
orig_define = M.define


def define(t, v, why):
    l = st["l"]
    if l is not None and t not in M.F:
        d = mul(inv(t), v)
        hasl = any(abs(a) == l for a in d)
        kind = "fresh" if why[0] == "fresh" else "forced"
        if hasl:
            cnt[(kind, "col_has_l")] += 1
        else:
            if d in M.Col:
                cnt[(kind, "col_old_word_already_in_Col")] += 1
            else:
                comp = sum(1 for m in M.M if mul(inv(d), m) in M.F)
                cnt[(kind, "col_old_word_NEW_to_Col")] += 1
                cnt[(kind, "completions_with_old_q")] += comp
                if len(ex) < 6:
                    ex.append("l=g%d point %s -> %s : d=%s (completions %d)" % (l, w(t)[:60], w(v)[:50], w(d)[:60], comp))
    orig_define(t, v, why)


M.define = define


def val(t):
    if t not in M.F:
        st["l"] = M.ngen + 1
        M.define(t, M.fresh(), ("fresh",))
        M.propagate()
        st["l"] = None
    return M.F[t]


M.val = val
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
print(json.dumps({"mode": mode, "seed": seed, "points": len(M.F), "conflicts": len(M.conflicts),
                  "counts": {"%s:%s" % k: v for k, v in cnt.items()}}))
for e in ex: print("  ", e)
