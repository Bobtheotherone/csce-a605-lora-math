# Lazy backtracking search (small, node-capped) for a translation-invariant model on Z:
#   x*y = x + phi(y-x),  phi(n) = (num*n + off)/den on each residue class n mod m  ("Collatz-like", slopes 1,2,-1,1/2).
# With y=0 the law E9663 reads  phi(c + phi(g(u) - c)) = u,  c = v + phi(-v),  g(u) = u + phi(phi(-u)),  all u,v in Z.
import sys, time
m = int(sys.argv[1]); B = int(sys.argv[2]); K = int(sys.argv[3]); CAP = int(sys.argv[4])
TYPES = [(1,1),(2,1),(-1,1),(1,2)] + ([(3,1),(-2,1),(1,3),(-1,2)] if len(sys.argv)>5 else [])
cls = {}
nodes = 0
t0 = time.time()
inst = sorted(((u,v) for u in range(-K,K+1) for v in range(-K,K+1)), key=lambda p:(max(abs(p[0]),abs(p[1])),p))
class Need(Exception):
    def __init__(s,r): s.r=r
def phi(n):
    r = (n >= 0, n % m)
    d = cls.get(r)
    if d is None: raise Need(r)
    num,den,off = d
    t = num*n+off
    if t % den: return None
    return t//den
def check(u,v):
    a = phi(-v)
    if a is None: return False
    c = v+a
    b1 = phi(-u)
    if b1 is None: return False
    b2 = phi(b1)
    if b2 is None: return False
    g = u+b2
    d = phi(g-c)
    if d is None: return False
    r = phi(c+d)
    return r == u
sols = []
def options(r):
    for num,den in TYPES:
        for off in range(-B,B+1):
            if den>1:
                # integrality on the whole class r mod m
                if m % den or (num*r[1]+off) % den: continue
            yield (num,den,off)
def rec(i):
    global nodes
    while i < len(inst):
        u,v = inst[i]
        try:
            ok = check(u,v)
        except Need as e:
            r = e.r
            for o in options(r):
                nodes += 1
                if nodes > CAP or time.time()-t0 > 100: return
                cls[r] = o
                rec(i)
                if len(sols) >= 5: return
            del cls[r]
            return
        if not ok: return
        i += 1
    sols.append(dict(cls))
    print("SOLUTION", m, sorted(cls.items()), flush=True)
rec(0)
print("m",m,"B",B,"K",K,"nodes",nodes,"sols",len(sols),"secs",round(time.time()-t0,1))
