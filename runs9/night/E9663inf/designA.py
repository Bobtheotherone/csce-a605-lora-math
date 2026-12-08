# Exploration (light): a "selector" design on finite binary trees, option A: generic  x*(x*y) = x.
# Elements: nested tuples (p,q) over generators 'g','h'.  op(y,w) by ordered rules; brute-force test of the law on small normal terms.
import sys, itertools
sys.setrecursionlimit(10000)
RULES = sys.argv[1] if len(sys.argv)>1 else "D1,D3,D2"
MAXN = int(sys.argv[2]) if len(sys.argv)>2 else 5
memo = {}
busy = set()
def size(t): return 1 if isinstance(t,str) else 1+size(t[0])+size(t[1])
def subs(t, acc=None):
    acc = set() if acc is None else acc
    acc.add(t)
    if not isinstance(t,str):
        subs(t[0],acc); subs(t[1],acc)
    return acc
def f(y,x):
    return op(x, op(x,y))
def inimg(c,y):
    if not isinstance(c,str) and c[1]==y and op(c[0],y)==c: return True
    for z in subs(y)|subs(c):
        if (z,y) in busy: continue
        if op(z,y)==c: return True
    return False
def op(y,w):
    k=(y,w)
    if k in memo: return memo[k]
    if k in busy: return ("?",)   # cycle guard
    busy.add(k)
    r=None
    for R in RULES.split(","):
        if R=="D1" and not isinstance(w,str) and w[0]==y and w[1]!=y:
            r=y
        elif R=="D3" and not isinstance(y,str) and op(y[0],w)==y[1]:
            r=y[1]
        elif R=="D2" and not isinstance(w,str):
            c,X=w
            if inimg(c,y):
                for x in sorted(subs(X), key=size):
                    if f(y,x)==X:
                        r=x; break
        if r is not None: break
    if r is None: r=(y,w)
    busy.discard(k)
    memo[k]=r
    return r
def normal(t):
    if isinstance(t,str): return True
    return normal(t[0]) and normal(t[1]) and op(t[0],t[1])==t
# universe: all trees with <= MAXN leaves over generators
gens=["g","h"]
U={1:list(gens)}
for n in range(2,MAXN+1):
    U[n]=[(a,b) for i in range(1,n) for a in U[i] for b in U[n-i]]
allt=[t for n in U for t in U[n]]
N=[t for t in allt if normal(t)]
print("rules",RULES,"universe",len(allt),"normal",len(N))
def show(t): return t if isinstance(t,str) else "("+show(t[0])+show(t[1])+")"
bad=0; tot=0
small=[t for t in N if size(t)<=2*int(sys.argv[3] if len(sys.argv)>3 else 3)-1]
for x in small:
    for y in small:
        for z in small[:6]:
            tot+=1
            a=op(x,y); b=op(x,a); c=op(z,y); d=op(c,b); r=op(y,d)
            if r!=x:
                bad+=1
                if bad<=12: print("FAIL x=%s y=%s z=%s | a=%s b=%s c=%s d=%s y*d=%s"%tuple(map(show,(x,y,z,a,b,c,d,r))))
print("tested",tot,"bad",bad)
