"""Re-run advmem.py's seeds for the failing members and print each violation's witness, the seed, how many adverse
pairs had been executed before it, and whether the witness elements touch virtual level-2 products.
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
from pathlib import Path
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
sys.path.insert(0, "/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad/g9663")
import pateval as PE
from p9 import greedy9663 as G
from l2check import find_cfgs
OUT = []


class EvW(PE.Ev):
    def sat(self, atoms, env, heads):
        r = PE.Ev.sat(self, atoms, env, heads)
        if r and not atoms and not hasattr(self, "wit"): self.wit = dict(env)
        return r


class HW(G.GA):
    def __init__(g, k, forms):
        super().__init__(k); g.forms = forms; g.nadv = 0; g.seed = None
    def step(g, a, b):
        if (a, b) in g.T: return
        if not g.forced_value(a, b):
            for nm, (atoms, heads) in g.forms.items():
                ev = EvW(g, a, b)
                if ev.sat(atoms, {}, heads):
                    OUT.append((nm, g.seed, g.nadv, a, b, g.n, ev.wit))
        super().step(a, b)


def main():
    forms = {l.split("\t")[0]: PE.parse(l.split("\t", 1)[1]) for l in Path(sys.argv[1]).read_text().splitlines() if l.strip()}
    s0, s1 = int(sys.argv[2]), int(sys.argv[3])
    for seed in range(s0, s1):
        rnd = random.Random(seed); g = HW(rnd.choice([2, 3]), forms); g.seed = seed
        ps, rc, pd = rnd.choice([6, 10, 14]), rnd.choice([0, 10, 25]), rnd.choice([0.3, 0.6, 0.9])
        PE.drive(g, rnd, rnd.choice([800, 1500, 3000]), ps, rc, pd)
        for r in range(8):
            cf = find_cfgs(g)
            if not cf: break
            C, A0, B0, X2, Y2, F = rnd.choice(cf)
            g.step(C, F); g.nadv += 1; g.step(A0, B0)
            PE.drive(g, rnd, rnd.choice([30, 60, 100]), ps, rc, pd)
        if OUT and OUT[-1][1] == seed and not hasattr(g, "done"):
            for o in [o for o in OUT if o[1] == seed]:
                print(o)
                nm, _, _, a, b, n, wit = o
                T = g.T
                print("   births:", {k: next(((x, y) for (x, y), v in T.items() if v == k and g.how.get((x, y)) == "fresh"), "gen") for k in set(wit.values()) | {a, b}})
                print("   how/when of witness products:", [(k, g.how.get(k), g.when.get(k)) for k in T if k[0] in wit.values() and k[1] in wit.values()][:12])
    print("done", s0, s1, len(OUT))


if __name__ == "__main__":
    main()
