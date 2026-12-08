"""advmem2.py's seed procedure for single seeds, with witness capture (explain2.EvW) and the adverse-pair count."""
import sys, random, collections
from pathlib import Path
import pateval as PE
from p9 import greedy9663 as G
from l2check import find_cfgs
from explain2 import EvW
OUT = []


class HW(G.GA):
    def __init__(g, k, forms):
        super().__init__(k); g.forms = forms; g.nadv = 0
    def step(g, a, b):
        if (a, b) in g.T: return
        if not g.forced_value(a, b):
            for nm, (atoms, heads) in g.forms.items():
                ev = EvW(g, a, b)
                if ev.sat(atoms, {}, heads): OUT.append((nm, g.nadv, a, b, g.n, ev.wit))
        super().step(a, b)


forms = {l.split("\t")[0]: PE.parse(l.split("\t", 1)[1]) for l in Path(sys.argv[1]).read_text().splitlines() if l.strip()}
padv = 0.5
for seed in map(int, sys.argv[2:]):
    rnd = random.Random(seed); g = HW(rnd.choice([2, 2, 3, 4]), forms)
    ps, rc, pd = rnd.choice([4, 6, 8, 10, 14, 20, 30]), rnd.choice([0, 5, 10, 25, 60]), rnd.choice([0.0, 0.3, 0.6, 0.9, 1.0])
    adv = rnd.random() < padv
    if adv:
        PE.drive(g, rnd, rnd.choice([300, 800, 1500, 3000]), ps, rc, pd)
        for r in range(rnd.choice([4, 8, 16])):
            cf = find_cfgs(g)
            if not cf: break
            C, A0, B0, X2, Y2, F = rnd.choice(cf)
            g.step(C, F); g.nadv += 1; g.step(A0, B0)
            PE.drive(g, rnd, rnd.choice([10, 30, 60, 100]), ps, rc, pd)
    else:
        PE.drive(g, rnd, rnd.choice([500, 1500, 3000, 6000]), ps, rc, pd)
    print("seed", seed, "adverse mode", adv, "pool", ps, rc, pd, "violations:", [o for o in OUT][:2]); OUT.clear()
