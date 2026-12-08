"""runs9/e23357x/kbrules.py (2026-12-03): run plain KBO completion (p9.satmod.KB) on E23357 alone with large limits
and dump the oriented rules, to study the structure of the (presumably infinite) complete system.  Evidence only."""
import collections, json, sys, time
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.setrecursionlimit(100000)
from p9 import satmod as S

law = sys.argv[1]; secs = float(sys.argv[2]); maxr = int(sys.argv[3]); maxs = int(sys.argv[4]); out = sys.argv[5]
x, y, z = 0, 1, 2
M = lambda a, b: ("*", a, b)
LAWS = {"E23357": (M(M(M(y, x), y), M(x, M(y, z))), x),
        "E23653": (M(M(M(z, y), x), M(y, M(x, y))), x)}
l, r = LAWS[law]
class KB2(S.KB):
    def push(self, a, b):
        if S.size(a) + S.size(b) > self.max_size:
            self.discarded += 1
            return
        S.KB.push(self, a, b)
kb = KB2([(l, r)], secs=secs, max_size=maxs, max_rules=maxr, newsym=False)
t0 = time.time()
st = kb.run()
rules = sorted(kb.rules, key=lambda rl: (S.size(rl[0]), S.show(rl[0])))
with open(out, "w") as f:
    for a, b in rules:
        a2, b2 = S.canon(a, b)
        f.write(json.dumps({"size": S.size(a2), "nvars": len(S.tvars(a2)), "rhs_var": isinstance(b2, int),
                            "lhs": S.show(a2), "rhs": S.show(b2)}) + "\n")
hist = collections.Counter(S.size(a) for a, _ in rules)
print(json.dumps({"law": law, "status": st, "rules": len(rules), "queue": len(kb.queue), "discarded": kb.discarded,
                  "secs": round(time.time() - t0, 1), "by_size": dict(sorted(hist.items())),
                  "rhs_nonvar": sum(1 for a, b in rules if not isinstance(b, int))}))
