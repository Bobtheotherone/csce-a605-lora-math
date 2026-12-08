"""Shape grammar of cascade facts in the EAGER closure.  Each new fact (point -> value, column element, m) of the
cascade of fresh letter l is abstracted to a pattern over {a = maximal old segment, L = l, l = l^-1}; points also
carry the value pattern and the rule (psi: which premises were new).  python ti9663_grammar.py MODE SEED MAXPOINTS"""
import sys, random, json, collections
import ti9663_eager as TE
from ti9663 import mul, inv
from ti9663_drive import drive
import ti9663_fuzz as Z


def pat(t, l):
    s, old = [], False
    for a in t:
        if a == l:
            s.append("L"); old = False
        elif a == -l:
            s.append("l"); old = False
        else:
            if not old:
                s.append("a"); old = True
    return "".join(s) or "e"


class G(TE.Eager):
    def __init__(self):
        super().__init__(("R2",))
        self.cur = None
        self.cnt = collections.Counter()
        self.newpts = set()

    def force(self, d, x, q):
        l = self.cur
        if l is not None:
            W = mul(d, self.F[q])
            if W not in self.F:
                role = "".join(k for k, u in (("d", d), ("q", q), ("x", x)) if any(abs(c) == l for c in u))
                dk = "virt" if isinstance(self.Col.get(d), tuple) and len(self.Col[d]) == 2 and \
                    self.Col[d][0] == "virt" else "real"
                self.cnt[("point", role or "-", dk, pat(W, l), pat(x, l))] += 1
        super().force(d, x, q)

    def add_col(self, d, tag):
        l = self.cur
        if l is not None and d not in self.Col:
            virt = isinstance(tag, tuple) and len(tag) == 2 and tag[0] == "virt"
            self.cnt[("col", "virt" if virt else "real", pat(d, l))] += 1
        super().add_col(d, tag)

    def add_m(self, x):
        l = self.cur
        a = self.F.get(inv(x))
        if l is not None and a is not None and a in self.F:
            m = mul(x, self.F[a])
            if m not in self.M:
                self.cnt[("m", pat(m, l), pat(x, l))] += 1
        super().add_m(x)

    def val(self, t):
        if t not in self.F:
            self.cur = self.ngen + 1
            TE.Eager.define(self, t, self.fresh(), ("fresh",))
            self.propagate()
            self.cur = None
        return self.F[t]


mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = G()
elems = [()]
while not M.conflicts and len(M.F) <= maxp:
    if mode == "level":
        cur = list(elems)
        for x in cur:
            for z in cur:
                drive(M, x, z)
                if M.conflicts or len(M.F) > maxp: break
            if M.conflicts or len(M.F) > maxp: break
        s = set(elems)
        for p in list(M.F) + list(M.F.values()):
            if p not in s: s.add(p); elems.append(p)
    elif mode == "random":
        pool = list(set(list(M.F) + list(M.F.values()) + [()]))
        for _ in range(300):
            drive(M, rng.choice(pool), rng.choice(pool))
            if M.conflicts or len(M.F) > maxp: break
    else:
        for _ in range(100):
            Z.apply(M, Z.hostile_op(rng, M))
            if M.conflicts or len(M.F) > maxp: break
print(json.dumps({"mode": mode, "seed": seed, "points": len(M.F), "conflicts": len(M.conflicts)}))
for k, v in sorted(M.cnt.items(), key=lambda kv: -kv[1]):
    print("  %6d  %s" % (v, " ".join(k)))
