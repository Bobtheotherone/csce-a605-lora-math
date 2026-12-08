"""Attacks on an eager closure (R2 or R2+R2x), with grammar/L1 violation detection (instrumented subclass).
  xdiag : the targeted cross-diagonal attack (pending p with two b's; define q'' first, then p);
  miss  : LOOKUP-MISS attack: simulate the cascade of a pending completion point p on a copy, record every OLD point
          the cascade looked up and found UNDEFINED; in the real state define one such point fresh, then p.
  python ti9663_attack2.py R2|R2x random|level SEED MAXPOINTS NATT"""
import sys, random, json, collections, copy
from ti9663 import mul, inv
import ti9663_eager2 as E2
import ti9663_fuzz2 as Z
from ti9663_drive import drive

rules = ("R2",) if sys.argv[1] == "R2" else ("R2", "R2x")
mode, seed, maxp, natt = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"


class RecF(dict):
    def __init__(self, *a):
        super().__init__(*a)
        self.miss = set()
        self.rec = False

    def __contains__(self, k):
        r = dict.__contains__(self, k)
        if not r and self.rec: self.miss.add(k)
        return r

    def get(self, k, d=None):
        if self.rec and not dict.__contains__(self, k): self.miss.add(k)
        return dict.get(self, k, d)


class GI(E2.Eager2):
    def __init__(self):
        super().__init__(rules)
        self.F = RecF()
        self.cur = None
        self.viol = []

    def flag(self, kind, obj, info):
        self.viol.append({"kind": kind, "l": self.cur, "obj": list(obj), "info": info})

    def define(self, t, v, why):
        l = self.cur
        if l is not None and why[0] != "fresh" and t not in self.F and Z.pat(t, l) not in Z.OK_SHAPES:
            self.flag("point " + Z.pat(t, l), t, {"why": str(why)[:100]})
        super().define(t, v, why)

    def add_col(self, d, tag):
        l = self.cur
        if l is not None and d not in self.Col and Z.pat(d, l) not in Z.OK_SHAPES:
            self.flag("col " + Z.pat(d, l), d, {"tag": str(tag)[:100]})
        super().add_col(d, tag)

    def val(self, t):
        if t not in self.F:
            self.cur = self.ngen + 1
            E2.Eager2.define(self, t, self.fresh(), ("fresh",))
            self.propagate()
            self.cur = None
        return self.F[t]


def build():
    M = GI()
    r2 = random.Random(seed)
    elems = [()]
    while len(M.F) <= maxp and not M.conflicts:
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
        else:
            pool = list(set(list(M.F) + list(M.F.values()) + [()]))
            for _ in range(300):
                drive(M, r2.choice(pool), r2.choice(pool))
                if M.conflicts or len(M.F) > maxp: break
    return M


M0 = build()
print(json.dumps({"rules": rules, "points": len(M0.F), "build viol": len(M0.viol), "cfg": len(M0.cfg),
                  "R2x virtuals": M0.nx}), flush=True)
rng = random.Random(seed + 1)
pend = [q for q, (bs, xs) in M0.cfg.items() if q not in M0.F]
two_b = [q for q in pend if len(M0.cfg[q][0]) > 1]
res = collections.Counter()
shown = 0
# xdiag attacks
for k, p in enumerate(two_b[:natt]):
    bs, xs = M0.cfg[p]
    xs = list(xs)
    for x2 in xs[:2]:
        b2 = M0.bx(x2)
        b1 = next((b for b in bs if b != b2), None)
        if b1 is None: continue
        M = copy.deepcopy(M0); M.viol = []
        M.val(x2)
        c2 = mul(inv(x2), M.F[x2])
        q2 = mul(mul(b1, inv(b2)), c2)
        pre = q2 in M.F
        M.val(q2); M.val(p)
        key = "xdiag" + (" (q'' pre-defined)" if pre else "") + (" VIOL" if M.viol else " ok") + (" CONFLICT" if M.conflicts else "")
        res[key] += 1
        if M.viol and shown < 3:
            shown += 1; print("   ", key, json.dumps(M.viol[0], default=list)[:250])
# lookup-miss attacks
cands = [q for q in pend if q not in M0.F]
rng.shuffle(cands)
for p in cands[:natt]:
    S = copy.deepcopy(M0)
    S.F.rec = True; S.F.miss = set()
    S.val(p)
    S.F.rec = False
    l = S.ngen
    olds = [q for q in S.F.miss if not any(abs(a) == l for a in q) and q != p and q not in M0.F]
    for q in olds[:3]:
        M = copy.deepcopy(M0); M.viol = []
        M.val(q); M.val(p)
        r3 = random.Random(len(q))
        for _ in range(100):
            K = list(M.F) + list(M.F.values())
            drive(M, r3.choice(K), r3.choice(K))
            if M.conflicts: break
        key = "miss" + (" VIOL" if M.viol else " ok") + (" CONFLICT" if M.conflicts else "")
        res[key] += 1
        if M.viol and shown < 6:
            shown += 1; print("   ", key, "p=%s pre=%s" % (w(p)[:30], w(q)[:30]), json.dumps(M.viol[0], default=list)[:250])
print(json.dumps({"rules": rules, "pending q": len(pend), "pending with 2 b's": len(two_b), "outcomes": dict(res)}), flush=True)
