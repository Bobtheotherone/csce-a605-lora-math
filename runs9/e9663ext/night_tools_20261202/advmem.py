"""Every member (step lemma) evaluated at every fresh step of ADVERSE-INTERLEAVED drives: ordinary pool drive in
chunks; after each chunk one lx_up-type adverse configuration is executed ((C,F) then (A0,B0)), so later steps run on
states that contain virtual level-2 products.  python advmem.py FORMS SECONDS SEED
Human-written (rule A1): Claude, lab agent, 2026-12-02."""
import sys, random, time, collections
from pathlib import Path
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/e9663ext")
sys.path.insert(0, "/tmp/claude-1001/-home-<user>-Documents/35cffed7-2294-4883-996c-bef7da20816e/scratchpad/g9663")
import pateval as PE
from p9 import greedy9663 as G
from l2check import find_cfgs


def main():
    path, secs, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
    forms, skipped = {}, []
    for line in Path(path).read_text().splitlines():
        if not line.strip() or line.startswith("#"): continue
        nm, f = line.split("\t", 1)
        try: forms[nm] = PE.parse(f)
        except Exception: skipped.append(nm)
    stats = collections.Counter(); t0 = time.time(); s0 = seed; PE.DEADLINE[0] = t0 + secs
    try:
        while time.time() - t0 < secs:
            rnd = random.Random(seed); g = PE.H(rnd.choice([2, 3]), forms, stats)
            ps, rc, pd = rnd.choice([6, 10, 14]), rnd.choice([0, 10, 25]), rnd.choice([0.3, 0.6, 0.9])
            PE.drive(g, rnd, rnd.choice([800, 1500, 3000]), ps, rc, pd)
            for r in range(8):
                cf = find_cfgs(g)
                if not cf: break
                C, A0, B0, X2, Y2, F = rnd.choice(cf)
                g.step(C, F); g.step(A0, B0); stats["adverse pairs"] += 1
                PE.drive(g, rnd, rnd.choice([30, 60, 100]), ps, rc, pd)
            seed += 1
    except PE.Deadline:
        pass
    except G.Conflict as e:
        print("CONFLICT", seed, str(e)[:200])
    print(f"seeds {s0}..{seed}, fresh steps checked {stats['steps']}, adverse pairs {stats['adverse pairs']}, skipped {skipped}")
    for nm in forms:
        print(f"{stats[nm]:8d}  {nm}  {stats.get('ex_' + nm, '')}")


if __name__ == "__main__":
    main()
