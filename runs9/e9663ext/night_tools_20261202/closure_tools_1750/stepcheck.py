"""stepcheck.py: is a pending pre-image REAL? Rebuild the GA run of the matching state from its seed, process the
pending pair with GA's own step(), and test the post-state for the family conjunct (agent-derived, 2026-12-02 14:10).
  python3 stepcheck.py G28D_CASE.p SEED0 NSTATES 'PREIMAGE_SPEC'   (spec uses Aa/Bb for the pending pair)"""
import os, random, sys, re
import pre
import classify2 as C2
LAB = pre.LAB if hasattr(pre, "LAB") else os.environ.get("GALAB")
sys.path[:0] = [LAB, os.path.join(LAB, "runs9", "e9663ext")]
import pateval as PE
from p9 import greedy9663 as G
_sv = list(sys.argv); sys.argv = [sys.argv[0], LAB]
import tf_fast as TF
sys.argv = _sv


def rebuild(seed):
    rnd = random.Random(seed)
    g = G.GA(rnd.choice([2, 2, 3, 4]))
    import time
    PE.DEADLINE[0] = time.time() + 600
    if rnd.random() < 0.5:
        TF.advdrive(g, rnd, rnd.choice([800, 1500]), rnd.choice([6, 10, 14, 24]), rnd.choice([0, 10, 25]),
                    rnd.choice([0.3, 0.6, 0.9]), rnd.choice([0.1, 0.3, 0.5]))
    else:
        PE.drive(g, rnd, rnd.choice([300, 800, 1500]), rnd.choice([4, 6, 8, 10, 14, 20, 30]),
                 rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0]))
    return g


case, seed0, nst, spec = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
P, pos, extra = C2.parse_case(open(case).read())
D = []
for a in spec.split(","):
    lhs, z = a.strip().split("=")
    x, y = lhs.split("*")
    D.append(tuple({"Aa": "$a", "Bb": "$b"}.get(v.strip(), v.strip()) for v in (x, y, z)))
states = pre.ga_sample(10 ** 6, seed0, nst)
tos = 0
for S in states:
    try:
        m = pre.match(S, D, und=[("$a", "$b")], budget=3000000)
    except TimeoutError:
        tos += 1
        continue
    if m is None:
        continue
    a, b = m["$a"], m["$b"]
    print(f"state {S.label}: pending pair ({a},{b}); {len(S.T)} products")
    g = rebuild(int(S.label))
    assert dict(g.T) == S.T, "rebuild mismatch"
    n0 = g.n
    try:
        g.step(a, b)
    except G.Conflict as e:
        print("  step CONFLICT:", str(e)[:200]); break
    w = g.T[(a, b)]
    print(f"  step: a*b = {w} ({'fresh' if w >= n0 else 'DECODE to old element'}); {len(g.T) - len(S.T)} new products")
    S2 = pre.Struct(dict(g.T))
    mm = pre.match(S2, P, budget=5000000)
    print(f"  family conjunct {os.path.basename(case)} in the post-state: {'FOUND ' + str(mm) if mm else 'no'}")
    if mm:
        print(f"  conjunct variable {pos} -> {mm.get(pos)}; new element w = {w}")
    break
else:
    print("no pending match in", len(states), "states;", tos, "timeouts (budget 3e6)")
