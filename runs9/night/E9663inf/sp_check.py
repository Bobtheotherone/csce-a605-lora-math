# Evidence for the "subterm property" (SP) of the completion of the bare law: every rule l -> r found has
# l = y*w with r a PROPER subterm of w; also (T1-b): w = c*b with b = normal form of r*(r*y).  Light, local.
import sys
from p9 import satmod as S
x,y,z=0,1,2
M=lambda a,b:("*",a,b)
law=(M(y,M(M(z,y),M(x,M(x,y)))), x)
kb=S.KB([law], secs=float(sys.argv[1]), max_size=int(sys.argv[2]), max_rules=int(sys.argv[3]))
st=kb.run()
def subs(t,acc):
    acc.add(t)
    if not isinstance(t,int):
        for a in t[1:]: subs(a,acc)
    return acc
n=0; bad_sp=0; bad_b=0; top_var=0
for l,r in kb.rules:
    n+=1
    yy,w=l[1],l[2]
    if isinstance(w,int): top_var+=1; continue
    proper=set(); subs(w[1],proper); subs(w[2],proper)
    if r not in proper:
        bad_sp+=1; print("SP FAILS:", S.show(l),"->",S.show(r))
    try:
        b=kb.nf(M(r,M(r,yy)))
    except Exception as e:
        b=None
    if b!=w[2]:
        bad_b+=1
        if bad_b<=5: print("b mismatch:", S.show(l),"->",S.show(r)," nf(r*(r*y))=",S.show(b) if b is not None else None)
print("status",st,"rules",n,"SP violations",bad_sp,"b mismatches",bad_b,"right arg a variable",top_var,"max lhs size",max(S.size(l) for l,_ in kb.rules))
