# Local, light Knuth-Bendix test (lab engine p9.satmod.KB): does  law + extra ground equations  collapse (derive x = y)?
# EVIDENCE ONLY (no proof object).  usage: kb_local.py SECS MAXSIZE "lhs = rhs" ...   constants a..e, product *
import sys, re
from p9 import satmod as S
x,y,z=0,1,2
M=lambda a,b:("*",a,b)
law=(M(y,M(M(z,y),M(x,M(x,y)))), x)
CONST={c:("h%d"%(101+i),) for i,c in enumerate("abcdeuvw")}
def parse(s):
    s=s.replace(" ","")
    pos=0
    def atom():
        nonlocal pos
        if s[pos]=="(":
            pos+=1; t=expr(); assert s[pos]==")"; pos+=1; return t
        ch=s[pos]; pos+=1
        if ch in CONST: return CONST[ch]
        return {"X":0,"Y":1,"Z":2,"W":3}[ch]
    def expr():
        nonlocal pos
        t=atom()
        while pos<len(s) and s[pos]=="*":
            pos+=1; r=atom(); t=M(t,r)
        return t
    t=expr(); assert pos==len(s), s
    return t
eqs=[law]
for e in sys.argv[3:]:
    l,r=e.split("=")
    eqs.append((parse(l),parse(r)))
kb=S.KB(eqs, secs=float(sys.argv[1]), max_size=int(sys.argv[2]), max_rules=400, newsym=False)
st=kb.run()
print(sys.argv[3:], "->", st, len(kb.rules), "rules, discarded", kb.discarded)
if st!="COLLAPSE" and False:
    for l,r in sorted(kb.rules, key=lambda rl:S.size(rl[0]))[:12]:
        print("   ", S.show(l), "->", S.show(r))
