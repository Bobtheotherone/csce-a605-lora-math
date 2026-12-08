"""bmodel3.py (2026-12-03 ~02:15): THIRD candidate (bmodel2 + a Meet predicate on rule P);
bmodel2 was a second candidate explicit model of E23357, unified relaxed rule.
  a*b = x  iff  a = [u,y] formal, y*x = u, and
          (A)  b = [x,c] formal and img(y,c)            or
          (P)  x = [ux,yx] formal and yx*b = ux          (x is a P-shape (yx*b)*yx with key b; 'Meet' dropped)
  img(y,c) := c = [y,_] formal, or y = [u,y''] formal and y''*c = u.
  Key candidates: A: L[b];  P: R[u] when u = [y,_] (y*x formal);  P: [u, L[u]] when u = [t,b] (t*b formal, x = u*t);
  FALLBACK (diagnostic, flag): x = (t*b)*t for every subterm t of a and b; a key found ONLY by the fallback is logged.
Evidence tool only (rule A1)."""
import sys, random, json, time, collections, os
sys.setrecursionlimit(1000000)
L, R, ID = [], [], {}
def gen():
    L.append(-1); R.append(-1); return len(L) - 1
def intern(a, b):
    k = (a, b); t = ID.get(k)
    if t is None:
        L.append(a); R.append(b); t = len(L) - 1; ID[k] = t
    return t
def formal(t): return L[t] >= 0
MUL, IMG = {}, {}
INPROG = set()
stats = collections.Counter()
FALLBACK = os.environ.get("FALLBACK", "0") == "1"
class Conflict(Exception): pass
def subterms(t, out, lim=60):
    st = [t]
    while st and len(out) < lim:
        s = st.pop()
        if s in out: continue
        out.add(s)
        if formal(s): st.append(L[s]); st.append(R[s])
def mul(a, b):
    k = (a, b)
    r = MUL.get(k)
    if r is not None: return r
    if k in INPROG:
        stats["cycle guard"] += 1
        return -1                          # treated as 'unknown' by the caller (never equals an element)
    INPROG.add(k)
    keys = {}
    if formal(a):
        u, y = L[a], R[a]
        if formal(b):
            x, c = L[b], R[b]
            if mul(y, x) == u and img(y, c):
                keys.setdefault(x, "A")
        cands = []
        if formal(u) and L[u] == y: cands.append((R[u], "P1"))
        if formal(u) and R[u] == b:
            xx = mul(u, L[u])
            if xx >= 0 and formal(xx) and L[xx] == u and R[xx] == L[u]: cands.append((xx, "P2"))
        for x, tag in cands:
            if x not in keys and formal(x) and mul(R[x], b) == L[x] and mul(y, x) == u and meet(y, b, R[x]):
                keys[x] = tag
        if FALLBACK:
            sub = set(); subterms(a, sub); subterms(b, sub)
            for t in sub:
                tb = mul(t, b)
                if tb < 0: continue
                x = mul(tb, t)
                if x < 0 or x in keys: continue
                if formal(x) and L[x] == tb and R[x] == t and mul(y, x) == u:
                    keys[x] = "FALLBACK"; stats["key found ONLY by fallback"] += 1
    INPROG.discard(k)
    if len(keys) > 1:
        raise Conflict(f"{a}*{b} has keys {keys}")
    if keys:
        (x, tag), = keys.items(); stats[tag] += 1; r = x
    else:
        r = intern(a, b); stats["formal"] += 1
    MUL[k] = r
    return r
MEET = {}
def meet(y, q, y2):
    """Meet(y; q, y2): Im(L_y) meets q*Im(L_y2).  Syntactic cases (a) y = q; (b) y = P(y'', [q,c]) with c in Im(L_y2),
    y''*[q,c] formal; (c) y = [q, v] with v = P(y2, q) = [y2*q, y2]."""
    k = (y, q, y2); r = MEET.get(k)
    if r is not None: return r
    r = False
    if y == q:
        r = True; stats["meet a"] += 1
    elif formal(y):
        u, ypp = L[y], R[y]
        if formal(u) and L[u] == ypp and formal(R[u]) and L[R[u]] == q and img(y2, R[R[u]]):
            r = True; stats["meet b"] += 1
        elif u == q and formal(ypp) and R[ypp] == y2 and mul(y2, q) == L[ypp]:
            r = True; stats["meet c"] += 1
    MEET[k] = r
    return r
def img(y, c):
    k = (y, c); r = IMG.get(k)
    if r is not None: return r
    r = (formal(c) and L[c] == y) or (formal(y) and mul(R[y], c) == L[y])
    IMG[k] = r
    return r
def law(x, y, z):
    a = mul(y, x); p = mul(a, y); c = mul(y, z); d = mul(x, c)
    return mul(p, d), a, p, c, d
if __name__ == "__main__":
    seed, NT, MAXSZ = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    gens = [gen(), gen()]
    rnd = random.Random(seed); pool = list(gens); SZ = {}
    def tsize(t):
        r = SZ.get(t)
        if r is None:
            r = 1 if L[t] < 0 else tsize(L[t]) + tsize(R[t]); SZ[t] = r
        return r
    def grow(t):
        if t < 0 or tsize(t) > MAXSZ: return
        pool.append(t)
        if len(pool) > 4000: pool.pop(rnd.randrange(len(pool) // 2))
    def pick(): return rnd.choice(pool)
    def P(y, x): return mul(mul(y, x), y)
    def Q(x, y, z): return mul(x, mul(y, z))
    bad = 0; n = 0; status = "ok"; t0 = time.time(); fails = collections.Counter()
    try:
        for i in range(NT):
            m = rnd.randrange(7)
            if m == 0:   y2, q, w = pick(), pick(), pick(); x = P(y2, q); y = q; z = mul(y2, w)
            elif m == 1: y2, q, w, y3, w2 = pick(), pick(), pick(), pick(), pick(); x3 = Q(q, y2, w); y = P(y3, x3); x = P(y2, q); z = Q(x3, y3, w2)
            elif m == 2: y, w, z = pick(), pick(), pick(); x = P(w, y)
            elif m == 3: x, w, z = pick(), pick(), pick(); y = P(w, x)
            elif m == 4: x, y, w = pick(), pick(), pick(); z = P(w, y)
            elif m == 5:                      # C-configuration family: s, y''=(s*s)*s, Y=s*y'', x=(s*Y)*s
                s = pick(); ypp = P(s, s); y = mul(s, ypp); x = P(s, y); z = mul(s, pick())
            else:        x, y, z = pick(), pick(), pick()
            v, a, p, c, d = law(x, y, z)
            n += 1
            for t in (x, y, z, a, p, c, d): grow(t)
            if v != x:
                bad += 1; fails[m] += 1
                if bad <= 2: print("LAW FAILS seed", seed, "mode", m, dict(x=x, y=y, z=z, a=a, p=p, c=c, d=d, val=v))
    except Conflict as e:
        status = "CONFLICT " + str(e)
    print(json.dumps({"seed": seed, "fallback": FALLBACK, "status": status, "triples": n, "law_fail": bad,
                      "fail_modes": dict(fails), "terms": len(L), "secs": round(time.time() - t0, 1), "stats": dict(stats)}))
