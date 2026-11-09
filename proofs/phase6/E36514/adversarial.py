"""Adversarial / structured tests of E36514 in the trace-tree magma.
Triples are built from one another so that the inner products y*x and x*z are exceptional,
at several nesting levels, plus deliberate near-miss attacks on the two 'must be free' steps."""
import sys, time, random
from collections import Counter
import model as M

L, R, prod, op, mk, NONE, show = M.L, M.R, M.prod, M.op, M.mk, M.NONE, M.show
a, b, c = M.atom(0), M.atom(1), M.atom(2)
ATOMS = [a, b, c]


def T(x, y, z):
    """t = ((y.x).y).(x.z); the model is designed so that t.y = x."""
    return op(op(op(y, x), y), op(x, z))


LEVEL = {}


def level(p, q):
    """0 if p.q is free; else 1 + max level of the exceptional premises used."""
    key = (p, q)
    if key in LEVEL:
        return LEVEL[key]
    o = prod(p, q)
    if o == NONE:
        LEVEL[key] = 0
        return 0
    w, y, u = L[L[p]], R[L[p]], R[p]
    l1 = 0 if (L[w] == y and R[w] == o) else level(y, o)
    l2 = 0 if L[u] == o else level(o, R[L[o]])
    LEVEL[key] = 1 + max(l1, l2)
    return LEVEL[key]


CNT = Counter()
FAM = {}
LV = Counter()
FAILS = []
NEAR = Counter()
INTEREST = []


def check(x, y, z, tag, naive=False):
    pw = prod(y, x); e1 = pw != NONE; w = pw if e1 else mk(y, x)
    pv = prod(w, y); e3 = pv != NONE; v = pv if e3 else mk(w, y)
    pu = prod(x, z); e2 = pu != NONE; u = pu if e2 else mk(x, z)
    pt = prod(v, u); e4 = pt != NONE; t = pt if e4 else mk(v, u)
    pr = prod(t, y); e5 = pr != NONE; r = pr if e5 else mk(t, y)
    f = FAM.setdefault(tag, Counter())
    for C_ in (CNT, f):
        C_["total"] += 1
        C_["e_yx"] += e1; C_["e_xz"] += e2; C_["e_both"] += (e1 and e2)
        C_["e_wy"] += e3; C_["e_vu"] += e4; C_["e_ty"] += e5
        C_["fail"] += (r != x)
    if e1:
        LV["y.x level %d" % level(y, x)] += 1
    if e2:
        LV["x.z level %d" % level(x, z)] += 1
    LV["t.y level %d" % level(t, y)] += 1
    if (e1 or e2) and len(INTEREST) < 4000 and M.SZ[t] <= 400:
        INTEREST.append(t)
    if L[w] >= 0 and L[L[w]] >= 0 and R[L[w]] == y:
        NEAR["w=<<_,y>,_> (shape needed for w.y exceptional)"] += 1
    if L[w] >= 0 and R[w] == u:
        NEAR["w=<_,u> (shape needed for v.u exceptional)"] += 1
    if r != x and len(FAILS) < 5:
        FAILS.append((tag, show(x), show(y), show(z), show(r)))
    if naive and max(M.SZ[x], M.SZ[y], M.SZ[z]) <= 60:
        w2 = M.op_naive(y, x); v2 = M.op_naive(w2, y); u2 = M.op_naive(x, z)
        t2 = M.op_naive(v2, u2); r2 = M.op_naive(t2, y)
        CNT["naive_checked"] += 1
        if (w2, v2, u2, t2, r2) != (w, v, u, t, r):
            CNT["naive_mismatch"] += 1
        if r2 != x:
            CNT["naive_fail"] += 1


rnd = random.Random(20261109)


def rtree(d):
    """Random element mixing free pairs, products, and exception makers T(.,.,.)."""
    if d <= 0 or rnd.random() < 0.3:
        return rnd.choice(ATOMS)
    k = rnd.random()
    if k < 0.3:
        return mk(rtree(d - 1), rtree(d - 1))
    if k < 0.55:
        return op(rtree(d - 1), rtree(d - 1))
    return T(rtree(d - 1), rtree(d - 1), rtree(d - 1))


t0 = time.time()
# ---- family A: pool of structured elements, all triples
pool = list(ATOMS)
lvl1 = [T(x, y, z) for x in ATOMS[:2] for y in ATOMS[:2] for z in ATOMS[:2]]
pool += lvl1
pool += [T(x, y, z) for x in ATOMS[:2] for y in lvl1[:4] for z in ATOMS[:1]]      # nested in y
pool += [T(x, y, z) for x in lvl1[:4] for y in ATOMS[:2] for z in ATOMS[:1]]      # nested in x
pool += [T(T(x, y, z), y, x) for x in ATOMS[:2] for y in ATOMS[:2] for z in ATOMS[:1]]
pool += [op(p, q) for p in lvl1[:4] for q in ATOMS[:2]]
pool += [mk(p, q) for p in ATOMS[:2] for q in ATOMS[:2]]
pool = list(dict.fromkeys(pool))
print("family A pool size", len(pool), flush=True)
for x in pool:
    for y in pool:
        for z in pool:
            check(x, y, z, "A_pool_all_triples")
print("A done %.0fs" % (time.time() - t0), flush=True)

# ---- family B: random structured triples, inner exceptions forced
for i in range(60000):
    d = rnd.randint(1, 3)
    k = i % 6
    if k == 0:                       # y.x exceptional: y = T(x0, x, z0)
        x = rtree(d); y = T(rtree(d), x, rtree(d)); z = rtree(d)
    elif k == 1:                     # x.z exceptional: x = T(x1, z, z1)
        z = rtree(d); x = T(rtree(d), z, rtree(d)); y = rtree(d)
    elif k == 2:                     # both
        z = rtree(d); x = T(rtree(d), z, rtree(d)); y = T(rtree(d), x, rtree(d))
    elif k == 3:                     # built from one another
        x = rtree(d); z = T(x, x, rtree(d)); y = T(z, x, x)
    elif k == 4:
        y0 = rtree(d); z = rtree(d); x = T(y0, z, y0); y = T(z, x, x)
    else:
        x = rtree(d); y = rtree(d); z = rtree(d)
    check(x, y, z, "B_random_structured", naive=(i < 4000))
print("B done %.0fs" % (time.time() - t0), flush=True)

# ---- family C: near-miss attacks on the two 'must be free' steps
for i in range(30000):
    d = rnd.randint(0, 2)
    x = rtree(d); z = rtree(d)
    u = op(x, z)
    o = rtree(d)
    W = rnd.choice([mk(u, o), op(u, o), rtree(d), T(o, u, rtree(d))])
    y = T(mk(W, u), x, rtree(d))          # then w = y.x = <W,u>, the shape C(v,u,.) needs
    check(x, y, z, "C_attack_vu")
    yp = rtree(d)
    y2 = T(mk(mk(rtree(d), yp), rtree(d)), x, rtree(d))   # w = <<_,yp>,_>
    check(x, y2, z, "C_attack_wy")
print("C done %.0fs" % (time.time() - t0), flush=True)

# ---- family D: deep chains: exceptions whose premises are themselves exceptional
for i in range(8000):
    x = rnd.choice(ATOMS)
    for _ in range(rnd.randint(1, 3)):
        zz = rtree(1)
        x = T(x, zz, T(zz, x, rnd.choice(ATOMS)))
    z = rtree(1)
    y = T(T(x, z, x), x, z)
    check(x, y, z, "D_deep_chain")
    check(z, x, y, "D_deep_chain_perm")
    check(y, z, x, "D_deep_chain_perm")
print("D done %.0fs" % (time.time() - t0), flush=True)

print("TOTAL counts:", dict(CNT))
for k, v in FAM.items():
    print("  ", k, dict(v))
print("exception nesting levels:", dict(sorted(LV.items())))
print("near-miss shapes:", dict(NEAR))
print("failures:", FAILS)
print("mixed free/exc candidates:", M.STATS["mixed_candidates"])
sys.stdout.flush()

# ---- LFP cross-check on the subtree closure of interesting final trees t
U = set()
for t in INTEREST:
    M.subtrees(t, U)
Cf, rounds = M.lfp(sorted(U))
by = {}
for (p, q, o) in Cf:
    by.setdefault((p, q), set()).add(o)
bad = sum(1 for k, v in by.items() if len(v) > 1)
mism = 0
for p in U:
    if L[p] >= 0 and L[L[p]] >= 0:
        q = R[L[p]]
        s = by.get((p, q), set())
        f = prod(p, q)
        if (f == NONE and s) or (f != NONE and s != {f}):
            mism += 1
maxlev = max([level(p, q) for (p, q) in by] or [0])
print(f"LFP on closure |U|={len(U)}: C-facts={len(Cf)} rounds={rounds} "
      f"nonfunctional={bad} mismatches-vs-prod={mism} max-nesting-level={maxlev}")
print("time %.0fs" % (time.time() - t0))
