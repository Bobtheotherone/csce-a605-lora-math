"""Targeted hostile test of the CROSS-diagonal: in a reachable eager state, find a pending p with x1, x2 in X_p and
b_x1 != b_x2; define c_x2 (if needed) and q'' = b_x1 b_x2^-1 c_x2 FIRST, then p.  Report grammar/L1 violations
(ti9663_fuzz2.GF) and conflicts, then continue with 300 random drives.
  python ti9663_xattack.py random|level SEED MAXPOINTS NATTACK"""
import sys, random, json, collections, copy
from ti9663 import mul, inv
import ti9663_fuzz2 as Z
from ti9663_drive import drive

mode, seed, maxp, natt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"


def build():
    M = Z.GF()
    elems = [()]
    r2 = random.Random(seed)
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
F = M0.F
byq = collections.defaultdict(list)
for m, x in M0.M.items():
    b = mul(inv(x), m)
    for d in M0.Col:
        q = mul(inv(d), m)
        if q not in F:
            byq[q].append((x, b))
targets = []
for q, v in byq.items():
    for i in range(len(v)):
        for j in range(len(v)):
            if i != j and v[i][1] != v[j][1]:
                targets.append((q, v[i], v[j]))
print(json.dumps({"points": len(F), "pending q with two b's (ordered pairs)": len(targets)}))
res = collections.Counter()
for k, (p, (x1, b1), (x2, b2)) in enumerate(targets[:natt]):
    M = copy.deepcopy(M0)
    M.viol = []
    ops = []
    if x2 not in M.F:
        ops.append(("val", x2))
        Z.apply(M, ops[-1])
    c2 = mul(inv(x2), M.F[x2])
    if c2 not in M.F:
        ops.append(("val", c2))
        Z.apply(M, ops[-1])
    q2 = mul(mul(b1, inv(b2)), c2)
    pre = q2 in M.F
    if not pre:
        ops.append(("val", q2))
        Z.apply(M, ops[-1])
    ops.append(("val", p))
    Z.apply(M, ops[-1])
    v1 = list(M.viol)
    r3 = random.Random(k)
    for _ in range(300):
        K = list(M.F) + list(M.F.values())
        drive(M, r3.choice(K), r3.choice(K))
        if M.conflicts: break
    key = ("q'' already defined" if pre else "q'' defined first") + (" | VIOL at p" if v1 else "") + \
          (" | later viol" if len(M.viol) > len(v1) else "") + (" | CONFLICT" if M.conflicts else "")
    res[key] += 1
    if (v1 or M.conflicts) and res[key] <= 2:
        print("  attack %d p=%s x1=%s b1=%s x2=%s b2=%s q''=%s" % (k, w(p)[:30], w(x1)[:25], w(b1)[:20], w(x2)[:25],
                                                                 w(b2)[:20], w(q2)[:30]))
        for v in (v1 or M.viol)[:2]: print("     viol", json.dumps(v, default=list)[:300])
        for c in M.conflicts[:1]: print("     conflict", json.dumps(c, default=list)[:300])
print(json.dumps({"attacks": min(natt, len(targets)), "outcomes": dict(res)}))
