# trace the order in which the lab's KB engine adds rules (to reconstruct a hand proof); evidence only
import sys
from p9 import satmod as S
sys.argv=[sys.argv[0],"0","0"]+sys.argv[1:]
src=open(__file__.replace("kb_trace.py","kb_local.py")).read().split("kb=S.KB")[0]
exec(src)
log=[]
orig=S.KB.add_rule
def add(self,l,r):
    log.append((l,r)); return orig(self,l,r)
S.KB.add_rule=add
kb=S.KB(eqs, secs=20, max_size=60, max_rules=400, newsym=False)
st=kb.run(); print(st)
for l,r in log: print("  ", S.show(l), "->", S.show(r))
