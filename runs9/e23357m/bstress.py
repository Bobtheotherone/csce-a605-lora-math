"""bstress.py: targeted stress of the B' candidate model (bprime.py rules) for E23357.  Triples are built to hit the
nested shapes: x a P-shape (B' trigger), y = q or a P-shape whose key lies in q*(y2*N), z chosen so that y*z
reduces, plus a pool enriched with reduced values.  Evidence only (rule A1)."""
import sys, random, json, time, collections
sys.argv = [sys.argv[0], "2", "0", "0", sys.argv[1], sys.argv[2], sys.argv[3]]
exec(open("bprime.py").read().split("rnd = random.Random(seed)")[0])
seed, NT, IMGMODE = int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
MAXSZ = int(__import__('os').environ.get('MAXSZ', '30'))
if IMGMODE == "always":                  # variant: img(y,c) = True for all c (rule A')
    def img(y, c): return True
rnd = random.Random(seed)
pool = list(gens)
def P(y, x): return mul(mul(y, x), y)
def Q(x, y, z): return mul(x, mul(y, z))
def pick(): return rnd.choice(pool)
SZ = {}
def tsize(t):
    r = SZ.get(t)
    if r is None:
        r = 1 if L[t] < 0 else tsize(L[t]) + tsize(R[t]); SZ[t] = r
    return r
def grow(t):
    if tsize(t) > MAXSZ: return
    pool.append(t)
    if len(pool) > 4000: pool.pop(rnd.randrange(len(pool) // 2))
bad = 0; n = 0; kinds = collections.Counter(); status = "ok"; t0 = time.time()
try:
    for i in range(NT):
        m = rnd.randrange(6)
        if m == 0:                          # T1: x = P(y2,q), y = q, z = y2*w
            y2, q, w = pick(), pick(), pick(); x = P(y2, q); y = q; z = mul(y2, w)
        elif m == 1:                        # T2: y a P-shape whose key is in q*(y2*N); z reduces y*z
            y2, q, w, y3, w2 = pick(), pick(), pick(), pick(), pick()
            x3 = Q(q, y2, w); y = P(y3, x3); x = P(y2, q); z = Q(x3, y3, w2)
        elif m == 2:                        # T3: x = P(w, y) (x*(y*z) may reduce), random z
            y, w, z = pick(), pick(), pick(); x = P(w, y)
        elif m == 3:                        # T4: y = P(w, x)
            x, w, z = pick(), pick(), pick(); y = P(w, x)
        elif m == 4:                        # T5: z = P(..) and y = Q-shape
            x, y, w = pick(), pick(), pick(); z = P(w, y)
        else:                               # T6: uniform
            x, y, z = pick(), pick(), pick()
        v, a, p, c, d = law(x, y, z)
        n += 1; kinds[m] += 1
        for t in (x, y, z, a, p, c, d): grow(t)
        if v != x:
            bad += 1
            if bad <= 3:
                print("LAW FAILS seed", seed, IMGMODE, "mode", m, dict(x=x, y=y, z=z, a=a, p=p, c=c, d=d, val=v))
except Conflict as e:
    status = "CONFLICT " + str(e)
except RecursionError as e:
    status = "RECURSION"
print(json.dumps({"seed": seed, "img": IMGMODE, "status": status, "triples": n, "law_fail": bad, "terms": len(L),
                  "secs": round(time.time() - t0, 1), "stats": dict(stats)}))
