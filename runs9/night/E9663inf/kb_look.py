# print the first rules Knuth-Bendix completion makes from the bare law (exploration only)
import sys
from p9 import satmod as S
x,y,z=0,1,2
M=lambda a,b:("*",a,b)
law=(M(y,M(M(z,y),M(x,M(x,y)))), x)
kb=S.KB([law], secs=float(sys.argv[1]), max_size=int(sys.argv[2]), max_rules=int(sys.argv[3]))
st=kb.run()
print(st, len(kb.rules), "rules; discarded", kb.discarded, "newsyms", kb.nsym)
for l,r in sorted(kb.rules, key=lambda rl:S.size(rl[0])):
    print(S.size(l), " ", S.show(l), " -> ", S.show(r))
