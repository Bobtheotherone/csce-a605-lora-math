"""Invariant test 'SAME-b': if two configurations (d, x), (d', x') with d, d' in Col and m_x, m_x' in M share
q = d^-1 m_x = d'^-1 m_x', then b_x = b_x' (b_x = f(f(x^-1))).  Checked on ALL pairs (pending and defined q) of
states of the eager greedy.   python ti9663_sameb.py level|random|fuzz SEED MAXPOINTS"""
import sys, random, json, collections
import ti9663_eager as TE
from ti9663 import mul, inv
from ti9663_drive import drive
import ti9663_fuzz2 as Z

mode, seed, maxp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
M = TE.Eager(("R2",))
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
        L = Z.lists(M)
        for i in range(100):
            if i % 20 == 0: L = Z.lists(M)
            Z.apply(M, Z.hop(rng, M, L))
            if M.conflicts or len(M.F) > maxp: break
F = M.F
byq = collections.defaultdict(set)
for m, x in M.M.items():
    b = mul(inv(x), m)
    for d in M.Col:
        byq[mul(inv(d), m)].add((x, b))
multi = {q: v for q, v in byq.items() if len(v) > 1}
bad = {q: v for q, v in multi.items() if len(set(b for _, b in v)) > 1}
w = lambda t: ".".join(("g%d" % a if a > 0 else "G%d" % -a) for a in t) or "e"
print(json.dumps({"mode": mode, "seed": seed, "points": len(F), "Col": len(M.Col), "M": len(M.M),
                  "q values": len(byq), "q with >=2 configs": len(multi),
                  "of which defined": sum(1 for q in multi if q in F),
                  "SAME-b violations (pending)": sum(1 for q in bad if q not in F),
                  "SAME-b violations (defined)": sum(1 for q in bad if q in F)}))
for q, v in list(bad.items())[:3]:
    print("   q=%s defined=%s configs=%s" % (w(q)[:40], q in F, "; ".join("x=%s b=%s" % (w(x)[:25], w(b)[:20]) for x, b in list(v)[:4])))
