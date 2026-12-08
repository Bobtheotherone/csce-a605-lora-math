"""bprime.py (2026-12-03 ~01:20): a CANDIDATE explicit model of E23357  x = ((y*x)*y)*(x*(y*z))  defined by structural
recursion on terms (no greedy schedule, no unbounded search).  Elements: generators and formal products [a,b] of
non-redex pairs.  Rules:
  A : [u,y] * [x,c] = x      if  y*x = u  and  img(y, c)          (c in the image of L_y)
  B': [[y,v],y] * q = v      if  v = [u2,y2] (formal) and y2*q = u2   (v is a P-shape (y2*q)*y2 with key q)
  else [a,b] (formal).
img(y, c) <=> c = [y,_] formal; or y = [u,y2], y2*c = u (A-key; a witness c' is searched); or
              y = [[y3,c],y3] with c = [u4,y4] formal and img(y4,u4) (B'-key).
B' drops the "Meet" condition of the free model's rule B (adds identities; any nontrivial model settles E23357's
infinite side).  This script only TESTS the law on many triples.  Evidence only (rule A1), not a proof."""
import sys, random, json, time, collections
sys.setrecursionlimit(1000000)
G = int(sys.argv[1]); NPOOL = int(sys.argv[2]); NTRIP = int(sys.argv[3]); seed = int(sys.argv[4])
L, R = [], []                     # L[t] = -1 for generators
ID = {}
def gen(k):
    L.append(-1); R.append(-1); return len(L) - 1
def intern(a, b):
    k = (a, b)
    t = ID.get(k)
    if t is None:
        L.append(a); R.append(b); t = len(L) - 1; ID[k] = t
    return t
gens = [gen(k) for k in range(G)]
size = lambda t: 1 if L[t] < 0 else size(L[t]) + size(R[t])
MUL, IMG = {}, {}
stats = collections.Counter()
class Conflict(Exception): pass
def formal(t): return L[t] >= 0
def mul(a, b):
    k = (a, b)
    r = MUL.get(k)
    if r is not None: return r
    rA = rB = None
    if formal(a) and formal(b):
        u, y = L[a], R[a]; x, c = L[b], R[b]
        if mul(y, x) == u and img(y, c):
            rA = x
    if formal(a) and formal(L[a]) and L[L[a]] == R[a]:
        v = R[L[a]]
        if formal(v) and mul(R[v], b) == L[v]:
            rB = v
    if rA is not None and rB is not None and rA != rB:
        raise Conflict(f"A gives {rA}, B' gives {rB} for {a}*{b}")
    r = rA if rA is not None else rB
    if r is None:
        r = intern(a, b); stats["formal"] += 1
    else:
        stats["A" if rA is not None else "B'"] += 1
    MUL[k] = r
    return r
def witness_cprime(y2, c):
    """some c' in Im(L_y2) with (c, c') non-redex: try c' = y2*w for small w"""
    cands = list(gens) + [mul(gens[0], gens[0])]
    for w in cands:
        cp = mul(y2, w)
        if not (formal(cp) and L[cp] == y2):
            continue
        p = mul(c, cp)
        if formal(p) and L[p] == c and R[p] == cp:
            return True
    stats["no c' witness found among small w"] += 1
    return True                   # assumed (flagged in stats)
def img(y, c):
    k = (y, c)
    r = IMG.get(k)
    if r is not None: return r
    r = False
    if formal(c) and L[c] == y:
        r = True
    elif formal(y) and mul(R[y], c) == L[y]:
        r = witness_cprime(R[y], c)
    elif formal(y) and formal(L[y]) and L[L[y]] == R[y] and R[L[y]] == c and formal(c) and img(R[c], L[c]):
        r = True
    IMG[k] = r
    return r
def law(x, y, z):
    a = mul(y, x); p = mul(a, y); c = mul(y, z); d = mul(x, c)
    return mul(p, d), a, p, c, d
rnd = random.Random(seed)
pool = list(gens)
t0 = time.time()
status = "ok"
try:
    while len(pool) < NPOOL:
        r = rnd.random()
        if r < 0.5:
            a, b = rnd.choice(pool), rnd.choice(pool)
            pool.append(mul(a, b))
        else:                       # law sub-products (shapes that trigger the rules)
            x, y, z = rnd.choice(pool), rnd.choice(pool), rnd.choice(pool)
            _, a, p, c, d = law(x, y, z)
            pool.extend([a, p, c, d])
    pool = list(dict.fromkeys(pool))
    bad = 0; L1bad = 0; L2bad = 0; n = 0
    for _ in range(NTRIP):
        x, y, z = rnd.choice(pool), rnd.choice(pool), rnd.choice(pool)
        v, a, p, c, d = law(x, y, z)
        n += 1
        if not (formal(p) and L[p] == a and R[p] == y): L1bad += 1
        if not (formal(d) and L[d] == x and R[d] == c):
            if not (formal(a) and L[a] == y and R[a] == x): L2bad += 1
        if v != x:
            bad += 1
            if bad <= 3:
                print("LAW FAILS", dict(x=x, y=y, z=z, a=a, p=p, c=c, d=d, val=v, sizes=[size(t) for t in (x, y, z)]))
except Conflict as e:
    status = "CONFLICT " + str(e)
print(json.dumps({"G": G, "seed": seed, "status": status, "pool": len(pool), "terms": len(L), "triples": n,
                  "law_fail": bad, "L1_fail": L1bad, "L2_fail": L2bad, "secs": round(time.time() - t0, 1),
                  "stats": dict(stats)}))
