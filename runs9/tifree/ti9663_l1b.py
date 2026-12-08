"""python ti9663_l1b.py eager|lazy level|random|fuzz SEED MAXPOINTS  -> L1-eager violation counts (ti9663_inst)"""
import sys, random, json
import ti9663_inst as I
from ti9663_drive import drive
import ti9663_fuzz as Z

kind, mode, seed, maxp = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
M = I.Inst(("R2",) if kind == "eager" else ())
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
print(json.dumps({"kind": kind, "mode": mode, "seed": seed, "points": len(M.F), "letters": M.ngen,
                  "conflicts": len(M.conflicts), "nvirt": M.nvirt, "violations": dict(M.cnt)}))
for k, v in M.ex.items():
    for e in v: print("  ", k, "|", e)
for c in M.conflicts[:1]: print("  CONFLICT", json.dumps(c, default=list)[:400])
