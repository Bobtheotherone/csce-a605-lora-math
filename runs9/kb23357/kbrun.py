"""runs9/kb23357/kbrun.py (2026-12-03 03:4x): Knuth-Bendix completion of E23357 ALONE (no new symbols), to look for a
regular pattern in the generated rules (a route to describing the free E23357-magma).  Prints rules by size.
  python runs9/kbrun.py LAW SECS MAX_RULES MAX_SIZE OUT"""
import json, sys, time
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.setrecursionlimit(4000)
from p9 import satmod as S
from protected.phase5.terms5 import parse_law

law_text, secs, mr, ms, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
x, t = parse_law(law_text)


def rsize(t, s, memo, cap):
    """size of resolve(t, s) without building it; stops counting past cap (unifiers can be exponential as trees)"""
    t = S.walk(t, s)
    if isinstance(t, int):
        return 1
    k = id(t)
    if k in memo:
        return memo[k]
    n = 1
    for a in t[1:]:
        n += rsize(a, s, memo, cap)
        if n > cap:
            break
    memo[k] = n
    return n


class KB2(S.KB):
    """the same completion; critical pairs whose resolved sides exceed max_size are counted and skipped BEFORE they are
    built (the parent builds them and only then discards them: exponential trees caused a MemoryError at 03:5x)"""
    def cps(self, r1, r2):
        l1, rr1 = r1
        off = max(S.tvars(l1), default=-1) + 1
        ren = {v: v + off for v in S.tvars(r2[0])}
        l2, rr2 = S.subst(r2[0], ren), S.subst(r2[1], ren)
        for p, u in S.positions(l1):
            if isinstance(u, int) or (not p and r1 is r2):
                continue
            s = {}
            if S.unify(u, l2, s):
                if rsize(l1, s, {}, 4 * self.max_size) > 4 * self.max_size:
                    self.discarded += 1
                    continue
                yield S.resolve(rr1, s), S.put(S.resolve(l1, s), p, S.resolve(rr2, s))


kb = KB2([(S.from_magma(t), x)], secs=secs, max_size=ms, max_rules=mr, newsym=False)
t0 = time.time()
st = kb.run()
V = "xyzuvwabcdefghijklmnopqrst"
def show(t):
    if isinstance(t, int):
        return V[t] if t < len(V) else f"v{t}"
    return "(" + show(t[1]) + "." + show(t[2]) + ")"
rules = sorted(kb.rules, key=lambda r: (S.size(r[0]), show(r[0])))
with open(out, "w") as fo:
    for l, r in rules:
        c = S.canon(l, r)
        fo.write(json.dumps({"lhs": show(c[0]), "rhs": show(c[1]), "size": S.size(l)}) + "\n")
print(json.dumps({"status": st, "rules": len(kb.rules), "discarded": kb.discarded, "queue": len(kb.queue),
                  "secs": round(time.time() - t0, 1)}))
