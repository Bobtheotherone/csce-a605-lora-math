"""Cascade-lemma (L1) instrumentation for the lazy and eager closures of the E9663 TI greedy.
Per fresh letter l (one cascade):  (a) forced points that do NOT contain l ("OLD point"), split defined/undefined;
(b) column elements (real or virtual) added in the cascade that do NOT contain l, split already-in-Col / new, with
the number of completions (q = d^-1 m in dom f) at the moment of addition.
  python ti9663_l1.py lazy|eager level|random|fuzz SEED MAXPOINTS"""
import sys, random, json, collections
import ti9663 as T
import ti9663_eager as TE
from ti9663 import mul, inv
from ti9663_drive import drive
import ti9663_fuzz as Z

kind, mode, seed, maxp = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
M = T.TI9663() if kind == "lazy" else TE.Eager()
st = {"l": None}
cnt = collections.Counter()
ex = collections.defaultdict(list)
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"
hasl = lambda t, l: any(abs(a) == l for a in t)
o_define, o_val = M.define, M.val


def define(t, v, why):
    l = st["l"]
    if l is not None and why[0] != "fresh":
        k = ("new" if hasl(t, l) else "OLD") + ("/defined" if t in M.F else "/undef")
        cnt["point " + k] += 1
        if k.startswith("OLD") and len(ex["point"]) < 5:
            ex["point"].append("l=g%d %s -> %s why=%s" % (l, w(t)[:60], w(v)[:40], str(why)[:80]))
    o_define(t, v, why)


M.define = define
if kind == "eager":
    o_add_col = M.add_col

    def add_col(d, tag):
        l = st["l"]
        if l is not None and not hasl(d, l):
            virt = isinstance(tag, tuple) and len(tag) == 2 and tag[0] == "virt"
            k = "col OLD %s %s" % ("virt" if virt else "real", "already" if d in M.Col else "NEW")
            cnt[k] += 1
            if d not in M.Col:
                comp = sum(1 for m in M.M if mul(inv(d), m) in M.F)
                cnt[k + " completions"] += comp
                if comp and len(ex["col"]) < 5:
                    ex["col"].append("l=g%d d=%s tag=%s completions=%d" % (l, w(d)[:60], str(tag)[:60], comp))
        o_add_col(d, tag)

    M.add_col = add_col
else:
    o_prop = M.propagate


def val(t):
    if t not in M.F:
        st["l"] = M.ngen + 1
        o_define(t, M.fresh(), ("fresh",))
        M.propagate()
        st["l"] = None
    return M.F[t]


M.val = val
elems = [()]
nops = 0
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
    elif mode == "random":
        pool = list(set(list(M.F) + list(M.F.values()) + [()]))
        for _ in range(300):
            drive(M, rng.choice(pool), rng.choice(pool))
            if M.conflicts or len(M.F) > maxp: break
    else:
        for _ in range(100):
            op = Z.hostile_op(rng, M)
            Z.apply(M, op)
            nops += 1
            if M.conflicts or len(M.F) > maxp: break
print(json.dumps({"kind": kind, "mode": mode, "seed": seed, "points": len(M.F), "letters": M.ngen,
                  "conflicts": len(M.conflicts), "nvirt": getattr(M, "nvirt", None), "counts": dict(cnt)}))
for k, v in ex.items():
    for e in v: print("  ", k, e)
for c in M.conflicts[:1]: print("  CONFLICT", json.dumps(c, default=list)[:400])
